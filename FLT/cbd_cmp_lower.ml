(* ========================================================================= *)
(* Langlands-Tunnell at 3, the comparison of the two trace formulas: THE     *)
(* LOWER COMPANION. For a pure pair (ph over l, f over k) and the element a  *)
(* of an annihilator pair: the companion of ph and its designated partner    *)
(* over k (cbd_lower_companion of FLT/cbd_defs.ml). Their terms are          *)
(* pure test functions, the partner exists and is unique, companion and      *)
(* partner match, and the product with the companion of the level unit       *)
(* matches the product of the partners up to a nonzero constant of the       *)
(* levels.                                                                   *)
(*                                                                           *)
(* GENERAL LEMMAS (the first section):                                       *)
(*   ADELE_GL2_FST_SND, FINITE_ADELE_GL2_COMPONENT                           *)
(*   UNIT_FACTORIZATION_COMPONENTS_EQ, UNIT_FACTORIZATION_UNIQUE_GEN,        *)
(*   UNIT_FACTORIZATION_UNIQUE, UNIT_FACTORIZATION_UNIQUE_LOCAL,             *)
(*   UNIT_FACTORIZATION_SCALED, UNIT_FACTORIZATION_VANISH,                   *)
(*   UNIT_FACTORIZATION_ZERO, LOCAL_AT_GROUP_HOMOMORPHISM:                   *)
(*     a unit factorization reads its components                             *)
(*     on its set only; a function that is 0 off GL2 is determined by its    *)
(*     data, also up to constants; the zero dichotomy                        *)
(*   HECKE_CONVOLUTION_LZERO, HECKE_CONVOLUTION_INDICATOR_EVAL,              *)
(*   HECKE_CONVOLUTION_EQ_ON, HECKE_CONVOLUTION_INDICATOR_LID,               *)
(*   HECKE_CONVOLUTION_INDICATOR_ABSORB                                      *)
(*   PRIME_FIBRE_MEMBER, PRIME_FIBRE_NONEMPTY, PRIME_FIBRE_IMAGE_IN          *)
(*   CBD_FIBRE_TENSOR_EQ, CBD_PRIMES_ABOVE_MEMBER, CBD_PRIMES_ABOVE_MONO,    *)
(*   CBD_PURE_TEST_FN_ZERO_OFF                                               *)
(*   HAAR_INTEGRAL_SUBGROUP_INDICATOR                                        *)
(*   INDICATOR_LOCALLY_CONSTANT_OPEN_COMPACT                                 *)
(*   FINITE_ADELE_GL2_PRESCRIBED                                             *)
(*   IS_ORBITAL_INTEGRAL_ON_CMUL, IS_TWISTED_ORBITAL_INTEGRAL_ON_CMUL,       *)
(*   IS_ORBITAL_INTEGRAL_ON_ZERO_VALUE,                                      *)
(*   IS_TWISTED_ORBITAL_INTEGRAL_ON_ZERO_VALUE                               *)
(*   ARE_MATCHING_ON_CMUL, ARE_MATCHING_ARCH_CMUL                            *)
(*   VSUM_VSUM_NUMSEG_LT_DIVMOD                                              *)
(* COPIES of lemmas:                                                         *)
(* CMPL_ARCH_TEST_FACTOR_CMUL, CMPL_COMPLEX_FUNCTION_SPAN_CMUL,              *)
(* CMPL_ARCH_FACTOR_CUT_SUBMODULE_CMUL, CMPL_ARCH_FACTOR_BI_FINITE_CMUL,     *)
(* CMPL_ARCH_ALGEBRA_CMUL.                                                   *)
(*                                                                           *)
(* THE INTERFACE:                                                            *)
(*   CMP_ANN_PRIMES_ABOVE     the primes of l that contain h a are the       *)
(*                            primes above the primes of k that contain a    *)
(*   CMP_ANN_PRIMES_OUTSIDE   the primes of a are nonzero, outside the bad   *)
(*                            set and unramified; the primes above them      *)
(*                            contain h a and are outside the bad set of l   *)
(*   CMP_LOWER_TERMS          the terms of a lower companion are pure test   *)
(*                            functions with the factorizations of the       *)
(*                            definition (CMPL_UPPER_TERM_PURE,              *)
(*                            CMPL_LOWER_TERM by STF_PURE_REPLACE)           *)
(*   CMP_LOWER_UNIQUE         companion and partner are functions of the     *)
(*                            pair and its data                              *)
(*   CMP_LOWER_EXISTS         the designated partner exists                  *)
(*   CMP_LOWER_MATCHING       companion and partner match termwise           *)
(*                            (CMPL_MATCHING_PURE)                           *)
(*   CMP_LEVEL_SUPERSET       a level is a level for every larger finite     *)
(*                            set of nonzero primes                          *)
(*   CMP_LOWER_PRODUCT        the products with the companions of the level  *)
(*                            units match up to rho = (c_l * vol_l) /        *)
(*                            (c_k * vol_k). The products are the double     *)
(*                            sums of the products of the terms              *)
(*                            (CMPL_CONVOLUTION_DOUBLE_SUM); each product    *)
(*                            is a pure test function with the convolved     *)
(*                            components at the primes of a and the kept     *)
(*                            components elsewhere (CMPL_CONV_TERM:          *)
(*                            STF_PURE_REPLACE, then the scaled uniqueness   *)
(*                            of unit factorizations or the zero             *)
(*                            dichotomy), and the pairs of products match    *)
(*                            (CMPL_PRODUCT_TERM, CMPL_PRODUCT_PARTNER_FIN,  *)
(*                            CMPL_ARCH_CONV_PARTNER). Its hypotheses on     *)
(*                            w0, n and the regular Iwahori functions are    *)
(*                            not used.                                      *)
(*                                                                           *)
(* The file uses CR_ARCH_PARTNER, CR_ARCH_PARTNER_CONV                       *)
(* (FLT/cbd_real_partner.ml); STF_PURE_REPLACE, STF_LEVEL_UNIT_PURE_EXTEND,  *)
(* GPS_LEVEL_LOCAL, STF_PURE_COMPONENTS (FLT/cbd_stf_testfn.ml);             *)
(* STF_CONV_PURE (FLT/cbd_stf_convolution.ml); ANN_COMP_PIECES,              *)
(* ANN_COMP_EXISTS (FLT/cbd_ann_companion.ml); ANN_LOWER_ARCH_ZERO           *)
(* (FLT/cbd_ann_lower_kernel.ml); ANN_ARCH_CONVOLUTION_ACCEPTED              *)
(* (FLT/cbd_ann_complex.ml); ANN_LOWER_PARTNER_FIN                           *)
(* (FLT/cbd_lp_partner.ml); LP_PARTNER_UNIQUE (FLT/cbd_lp_unique.ml);        *)
(* HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN (FLT/cbd_reg_vanish.ml);              *)
(* LS_ABOVE_PURE (FLT/cbd_split_above.ml); LS_K3, LS_K3_CONV                 *)
(* (FLT/cbd_split_k3_join.ml); STF_CONVOLUTION_VSUM                          *)
(* (FLT/cbd_gps_kernel_folded.ml). Numeral priorities are pinned for the     *)
(* text and the interface is restored at the end; type_invention_error is on *)
(* for the text. The bound variables ff, fe and g of the                     *)
(* statements are constants in other files of the tree, so the proofs rename *)
(* them (CMPL_GEN_TAC).                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 80 of the 85 theorems of this file are kept.  *)

let cbd_cmp_lower_saved_tie = !type_invention_error;;
(* The definitions of FLT/cbd_defs.ml. Then FLT/localhaar.ml for             *)
(* LOCAL_HAAR (the Haar measure local_haar k p exists and gives the          *)
(* integral group the measure 1) and COMPACT_OPEN_LOCAL_INTEGRAL_SET of      *)
(* FLT/orbscalar.ml.                                                         *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "FLT/localhaar.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* Convolutions of pure tensors and flats.                                   *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* The designated partner at the place C over R.                             *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* STF_CONVOLUTION_VSUM.                                                     *)
type_invention_error := false;;
needs "FLT/cbd_gps_kernel_folded.ml";;
(* ANN_ARCH_CONVOLUTION_ACCEPTED.                                            *)
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* LS_ABOVE_PURE.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_split_above.ml";;
(* LS_K3, LS_K3_CONV.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
(* LP_PARTNER_UNIQUE.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_lp_unique.ml";;
(* ANN_LOWER_PARTNER_FIN.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_lp_partner.ml";;
(* HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN.                                      *)
type_invention_error := false;;
needs "FLT/cbd_reg_vanish.ml";;
(* ANN_COMP_PIECES, ANN_COMP_EXISTS.                                         *)
type_invention_error := false;;
needs "FLT/cbd_ann_companion.ml";;
(* ANN_LOWER_ARCH_ZERO.                                                      *)
type_invention_error := false;;
needs "FLT/cbd_ann_lower_kernel.ml";;
type_invention_error := true;;

let cbd_cmp_lower_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The conjuncts of a hypothesis as labelled assumptions, in order; a        *)
(* conjunct whose label is "" (or that has no label) is stripped, one whose  *)
(* label is "-" is dropped.                                                  *)

let CMPL_LABELS_TAC (names:string list) : thm_tactic =
  fun th ->
    let rec pad ns ths =
      match ns,ths with
        n::ns',t::ths' -> (n,t)::pad ns' ths'
      | [],t::ths' -> ("",t)::pad [] ths'
      | _,[] -> [] in
    MAP_EVERY (fun (n,t) -> if n = "" then STRIP_ASSUME_TAC t
                            else if n = "-" then ALL_TAC
                            else LABEL_TAC n t)
              (pad names (CONJUNCTS th));;

(* GEN_TAC for the statements: ff, fe and g are constants in other files     *)
(* of the tree, so the proofs work with the variables ffn, fek and gx        *)
(* instead.                                                                  *)

let CMPL_GEN_TAC : tactic =
  fun (asl,w) ->
    let v = try fst(dest_forall w)
            with Failure _ -> failwith "CMPL_GEN_TAC" in
    let n,ty = dest_var v in
    let n' = if n = "ff" then "ffn" else if n = "fe" then "fek"
             else if n = "g" then "gx" else n in
    if n' = n then GEN_TAC (asl,w) else X_GEN_TAC (mk_var(n',ty)) (asl,w);;

(* ========================================================================= *)
(* GENERAL STATEMENTS.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* GL2 of the adeles is the product of GL2 of the infinite and of the finite *)
(* adeles; the component at a nonzero prime of an element of GL2 of the      *)
(* finite adeles lies in GL2 of the completion.                              *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_FST_SND = prove
 (`!(k:A ring)
   (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2).
     gx IN group_carrier(general_linear_group(adele_ring k)) <=>
     ((lambda i j. FST(gx$i$j)):((A->complex)->complex)^2^2) IN
       group_carrier(general_linear_group(infinite_adele_ring k)) /\
     ((lambda i j.
       SND(gx$i$j)):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) IN
         group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
           k)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[adele_ring; GENERAL_LINEAR_GROUP_PROD_RING; ring_matrix_map]);;

let FINITE_ADELE_GL2_COMPONENT = prove
 (`!(k:A ring) p (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     b IN group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
       k)))
     ==> ((lambda i j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
       group_carrier(general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`;
    `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`]
    FINITE_ADELE_GL2_EVAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unit factorizations (FLT/unitfactor.ml). A unit factorization reads       *)
(* its local components at the primes of its set only; a function that is 0  *)
(* off GL2 of the adeles is determined by the set, the archimedean factor on *)
(* GL2 of the infinite adeles and the local components at the components of  *)
(* the elements of GL2 of the finite adeles.                                 *)
(* ------------------------------------------------------------------------- *)

let UNIT_FACTORIZATION_UNIQUE_GEN = prove
 (`!(k:A ring) s f f' fa fa' ffn ffn'
   (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     is_unit_factorization k s f fa ffn fs /\
     is_unit_factorization k s f' fa' ffn' fs' /\
     (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
       fa' x = fa x) /\
     (!p (b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2). p IN s /\ b
       IN group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
         k)))
            ==> fs' p (lambda i j. (b$i$j) p) =
                fs p (lambda i j. (b$i$j) p)) /\
     (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==> f gx
       = Cx(&0)) /\
     (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==> f' gx
       = Cx(&0))
     ==> f' = f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
       (CONJUNCTS_THEN2 (LABEL_TAC "ze") (LABEL_TAC "va"))))))
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr'")
         (CONJUNCTS_THEN2 (LABEL_TAC "ze'") (LABEL_TAC "va'"))))))
     (CONJUNCTS_THEN2 (LABEL_TAC "ea") (CONJUNCTS_THEN2 (LABEL_TAC "es")
       (CONJUNCTS_THEN2 (LABEL_TAC "of") (LABEL_TAC "of'")))))) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
  ASM_CASES_TAC
    `(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))` THENL
   [ALL_TAC; ASM_SIMP_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ADELE_GL2_FST_SND]) THEN
  REMOVE_THEN "va" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN
  REMOVE_THEN "va'" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [USE_THEN "ea" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 = lambda i
    j.
      SND((gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)$i$j)` THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> ((lambda i j.
          ((b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set k p`
  THENL
   [REMOVE_THEN "pr" (MP_TAC o SPEC
     `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    REMOVE_THEN "pr'" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "es" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_IMP; GSYM CONJ_ASSOC] o
      GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REMOVE_THEN "ze" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    REMOVE_THEN "ze'" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let UNIT_FACTORIZATION_UNIQUE = prove
 (`!(k:A ring) s f f' fa fa' ffn ffn'
   (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     is_unit_factorization k s f fa ffn fs /\
     is_unit_factorization k s f' fa' ffn' fs'
     ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
       ==> fa' x = fa x) /\
         (!p. p IN s ==> fs' p = fs p) /\
         (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==> f
           gx = Cx(&0)) /\
         (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==>
           f' gx = Cx(&0))
         ==> f' = f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`;
         `f':(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex`;
    `fa:((A->complex)->complex)^2^2->complex`;
      `fa':((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `ffn':((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
        UNIT_FACTORIZATION_UNIQUE_GEN) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two lemmas: the designated partner at infinity is unique                  *)
(* (CBD_ARCH_PARTNER_UNIQUE) and an element of the archimedean algebra is 0  *)
(* off GL2 of the infinite adeles (CBD_ARCH_ALGEBRA_ZERO_OFF).               *)
(* ------------------------------------------------------------------------- *)

let CBD_ARCH_PARTNER_UNIQUE = prove
 (`!(k:A ring) (l:B ring) h sg chisk pa fa fa'.
     cbd_arch_partner (k,l) h sg chisk pa fa /\
     cbd_arch_partner (k,l) h sg chisk pa fa'
     ==> fa = fa'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_partner] THEN
  ASM_CASES_TAC `real_infinite_places (k:A ring) = {}` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let CBD_ARCH_ALGEBRA_ZERO_OFF = prove
 (`!(k:A ring) chis fa x.
     fa IN cbd_arch_algebra k chis /\
     ~(x IN group_carrier(general_linear_group(infinite_adele_ring k)))
     ==> fa x = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_type_of_char;
              arch_factor_dual_cut_submodule; arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra of a pair (FLT/localgl2.ml): a convolution whose        *)
(* first factor vanishes on the group vanishes.                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONVOLUTION_LZERO =
  let lemma = prove
   (`!s (f:A->complex).
        (!a. a IN s ==> f a = Cx(&0))
        ==> ring_sum complex_ring s f = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS COMPLEX_RING_CLAUSES))] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES]) in
  prove
 (`!(G:A group) u (f1:A->complex) (f2:A->complex).
     u subgroup_of G /\
     (!x. x IN group_carrier G ==> f1 x = Cx(&0))
     ==> !x. hecke_convolution G u complex_ring f1 f2 x = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[hecke_convolution] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC lemma THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y:A`] LEFT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor over the primes above p reads its family on the fibre only.    *)
(* ------------------------------------------------------------------------- *)

let CBD_FIBRE_TENSOR_EQ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p
   (x:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex) y.
     (!Q. Q IN prime_fibre (k,l) h p ==> x Q = y Q)
     ==> cbd_fibre_tensor (k,l) h p x = cbd_fibre_tensor (k,l) h p y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_fibre_tensor; FUN_EQ_THM] THEN
  X_GEN_TAC `z:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Primes above a nonzero prime of a number field (after                     *)
(* NUMBER_FIELD_PRIMES_ABOVE of FLT/adele_basechange.ml and                  *)
(* NUMBER_FIELD_PRIME_IDEALS_ABOVE of ANT/relative_split.ml): a member of    *)
(* the fibre is a nonzero prime that contracts to the prime below, the fibre *)
(* is not empty, and the image of an integer lies in a prime above p iff the *)
(* integer lies in p.                                                        *)
(* ------------------------------------------------------------------------- *)

let PRIME_FIBRE_MEMBER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     Q IN prime_fibre (k,l) h p
     ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
         IMAGE h p SUBSET Q /\
         {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIMES_ABOVE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> ASM_REWRITE_TAC[] THEN ACCEPT_TAC(SYM th))));;

let PRIME_FIBRE_NONEMPTY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ?Q. Q IN prime_fibre (k,l) h p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEMBER_NOT_EMPTY; prime_fibre] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]);;

let PRIME_FIBRE_IMAGE_IN = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p Q a.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     Q IN prime_fibre (k,l) h p /\ a IN ring_carrier(ring_of_integers k)
     ==> (h a IN Q <=> a IN p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q:B->bool`] PRIME_FIBRE_MEMBER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [GSYM(last(CONJUNCTS th))]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The primes above a set of primes (cbd_primes_above of the definitions     *)
(* file): membership, monotonicity.                                          *)
(* ------------------------------------------------------------------------- *)

let CBD_PRIMES_ABOVE_MEMBER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s Q.
     Q IN cbd_primes_above (k,l) h s <=>
     ?p. p IN s /\ Q IN prime_fibre (k,l) h p`,
  REWRITE_TAC[cbd_primes_above; UNIONS_GSPEC; IN_ELIM_THM]);;

let CBD_PRIMES_ABOVE_MONO = prove
 (`!(k:A ring) (l:B ring) h s s1.
     s SUBSET s1 ==> cbd_primes_above (k,l) h s SUBSET cbd_primes_above (k,l) h
       s1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; CBD_PRIMES_ABOVE_MEMBER] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Haar integrals against the indicator of an open compact subgroup (this    *)
(* and the rest of the section are used by CMP_LOWER_PRODUCT only).          *)
(* ------------------------------------------------------------------------- *)

(* The convolution integral of a function that is right invariant under an   *)
(* open compact subgroup u with the indicator of u: the integrand is f x on  *)
(* the coset x u and 0 off it.                                               *)

let HAAR_INTEGRAL_SUBGROUP_INDICATOR = prove
 (`!(G:A group) top m u (f:A->complex) x.
     haar_measure G top m /\ u subgroup_of G /\
     open_in top u /\ compact_in top u /\
     (!y z. y IN group_carrier G /\ z IN u ==> f(group_mul G y z) = f y) /\
     x IN group_carrier G
     ==> measure_integral m
           (\y. f y * (if group_mul G (group_inv G y) x IN u
                       then Cx(&1) else Cx(&0))) =
         Cx(measure_value m u) * f x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["tg"; "-"; "-"; "ra"; "li"; "-"]) THEN
  USE_THEN "li" (LABEL_TAC "ca" o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  USE_THEN "tg" (LABEL_TAC "ts" o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `left_coset G (x:A) u IN measure_finite m` ASSUME_TAC THENL
   [USE_THEN "ra" (MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
      (\y:A. if y IN left_coset G x u then (f:A->complex) x else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x. x IN measure_carrier m ==> (f:A->complex) x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
    USE_THEN "ca" (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IN_LEFT_COSET] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G y) (x:A) =
      group_inv G (group_mul G (group_inv G x) y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_inv G (group_mul G (group_inv G x) (y:A)) IN u <=>
      group_mul G (group_inv G x) y IN u`
    SUBST1_TAC THENL
     [EQ_TAC THEN DISCH_TAC THENL
       [SUBGOAL_THEN
         `group_mul G (group_inv G x) (y:A) =
          group_inv G (group_inv G (group_mul G (group_inv G x) y))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[GROUP_INV_INV; GROUP_MUL; GROUP_INV];
          ASM_MESON_TAC[IN_SUBGROUP_INV]];
        ASM_MESON_TAC[IN_SUBGROUP_INV]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID; COMPLEX_VEC_0] THEN
    SUBGOAL_THEN
     `(y:A) = group_mul G x (group_mul G (group_inv G x) y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_LID];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`m:A measure_space`; `left_coset G (x:A) u`;
                   `(f:A->complex) x`] MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_CMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `u:A->bool`; `x:A`] HAAR_MEASURE_LEFT_COSET) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke algebra of a pair (FLT/localgl2.ml), with the unit written      *)
(* as the indicator of the subgroup and values in the complex numbers. The   *)
(* convolution of the unit with ANY function f is f read at kappa^-1 x for   *)
(* the chosen representative kappa of the coset u (the proof of              *)
(* HECKE_CONVOLUTION_LID with the last step left out); so the unit is a left *)
(* identity on the functions that are left invariant; a convolution reads    *)
(* its second argument on the group only; and when the convolution of the    *)
(* unit with e is a Hecke function, it can be replaced by e as a second      *)
(* argument.                                                                 *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONVOLUTION_INDICATOR_EVAL = prove
 (`!(G:A group) u (f:A->complex) x.
     u subgroup_of G /\ x IN group_carrier G
     ==> hecke_convolution G u complex_ring
           (\y. if y IN u then Cx(&1) else Cx(&0)) f x =
         f(group_mul G (group_inv G (@y. y IN u)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y b:A. y IN group_carrier G /\ b IN u
            ==> (group_mul G y b IN u <=> y IN u)`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `y = group_mul G (group_mul G y b) (group_inv G (b:A))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID];
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hecke_convolution; COMPLEX_RING_CLAUSES] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum complex_ring {u:A->bool}
     (\c. (if (@y:A. y IN c) IN u then Cx(&1) else Cx(&0)) *
          (f:A->complex) (group_mul G (group_inv G (@y. y IN c)) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
      EXISTS_TAC `group_id G:A` THEN ASM_SIMP_TAC[LEFT_COSET_ID; GROUP_ID];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
      THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(@y:A. y IN u) IN u` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let HECKE_CONVOLUTION_EQ_ON = prove
 (`!(G:A group) u (f1:A->complex) (f2:A->complex) f2'.
     u subgroup_of G /\
     (!x. x IN group_carrier G ==> f2' x = f2 x)
     ==> hecke_convolution G u complex_ring f1 f2' =
         hecke_convolution G u complex_ring f1 f2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN left_coset G y u`
  ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN EXISTS_TAC `y:A` THEN
    MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(@z:A. z IN left_coset G y u) IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `y:A`] LEFT_COSET) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

let HECKE_CONVOLUTION_INDICATOR_LID = prove
 (`!(G:A group) u (f:A->complex).
     u subgroup_of G /\ f IN hecke_functions G u complex_ring
     ==> hecke_convolution G u complex_ring
           (\y. if y IN u then Cx(&1) else Cx(&0)) f = f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE
   [hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES]) THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
   [ASM_SIMP_TAC[HECKE_CONVOLUTION_INDICATOR_EVAL] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `(@y:A. y IN u) IN u` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[hecke_convolution; COMPLEX_RING_CLAUSES]]);;

let HECKE_CONVOLUTION_INDICATOR_ABSORB = prove
 (`!(G:A group) u (f1:A->complex) (e:A->complex).
     u subgroup_of G /\
     hecke_convolution G u complex_ring
       (\y. if y IN u then Cx(&1) else Cx(&0)) e IN
     hecke_functions G u complex_ring
     ==> hecke_convolution G u complex_ring f1
           (hecke_convolution G u complex_ring
              (\y. if y IN u then Cx(&1) else Cx(&0)) e) =
         hecke_convolution G u complex_ring f1 e`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_EQ_ON THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(@y:A. y IN u) IN u` ASSUME_TAC THENL
   [CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `kap:A = @y. y IN u` THEN
  SUBGOAL_THEN `(kap:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`kap:A`; `x:A`] o el 2 o CONJUNCTS o
    REWRITE_RULE[hecke_functions; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `e:A->complex`;
                 `group_mul G kap (x:A)`]
    HECKE_CONVOLUTION_INDICATOR_EVAL) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A set whose indicator is locally constant with compact support is open    *)
(* and compact.                                                              *)
(* ------------------------------------------------------------------------- *)

let INDICATOR_LOCALLY_CONSTANT_OPEN_COMPACT = prove
 (`!(top:A topology) v.
     v SUBSET topspace top /\
     (!x. x IN topspace top
          ==> ?w. open_in top w /\ x IN w /\
                  !y. y IN w
                      ==> (if y IN v then Cx(&1) else Cx(&0)) =
                          (if x IN v then Cx(&1) else Cx(&0))) /\
     (?c. compact_in top c /\
          !x. x IN topspace top /\ ~(x IN c)
              ==> (if x IN v then Cx(&1) else Cx(&0)) = Cx(&0))
     ==> open_in top v /\ compact_in top v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vs") (CONJUNCTS_THEN2
   (LABEL_TAC "lc")
   (X_CHOOSE_THEN `c:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cs")))))
  THEN
  USE_THEN "vs" (LABEL_TAC "vi" o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN `open_in top (v:A->bool)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "lc" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL
     [USE_THEN "vi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "wc"))) THEN
    ASM_REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    REMOVE_THEN "wc" (MP_TAC o SPEC `y:A`) THEN
    ASM_CASES_TAC `(y:A) IN v` THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in top (v:A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[closed_in] THEN
    CONJ_TAC THENL [USE_THEN "vs" ACCEPT_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    USE_THEN "lc" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "wc"))) THEN
    ASM_REWRITE_TAC[SUBSET; IN_DIFF] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "wc" (MP_TAC o SPEC `y:A`) THEN
      ASM_CASES_TAC `(y:A) IN v` THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN topspace top` ASSUME_TAC THENL
   [USE_THEN "vi" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "cs" (MP_TAC o SPEC `x:A`) THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The component at a nonzero prime is a group homomorphism from GL2 of the  *)
(* adeles to GL2 of the completion.                                          *)
(* ------------------------------------------------------------------------- *)

let LOCAL_AT_GROUP_HOMOMORPHISM = prove
 (`!(k:A ring) p.
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> group_homomorphism
           (general_linear_group(adele_ring
             k),general_linear_group(fraction_ring(adic_completion_ring
               (ring_of_integers k) p))) (local_at k p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `local_at (k:A ring) p =
    (ring_matrix_map ((\x. x p) o
      SND):(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->((num->A->bool)#(num->A->bool)->bool)^2^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; local_at; ring_matrix_map; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
  REWRITE_TAC[adele_ring] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring(ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SND] THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Unit factorizations, second part. Constants move between the function,    *)
(* the archimedean factor and the local components; a function with a        *)
(* factor or a component that vanishes on the group vanishes on GL2 of the   *)
(* adeles, and conversely (an element of GL2 of the finite adeles with       *)
(* prescribed components at the primes of a finite set and the identity      *)
(* elsewhere: products of local embeddings); a pure test function is 0 off   *)
(* GL2 of the adeles.                                                        *)
(* ------------------------------------------------------------------------- *)

let UNIT_FACTORIZATION_SCALED = prove
 (`!(k:A ring) s f f' fa fa' ffn ffn'
   (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) v c.
     is_unit_factorization k s f fa ffn fs /\
     is_unit_factorization k s f' fa' ffn' fs'
     ==> FINITE s /\
         (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0
           k})) /\
         (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
           ==> fa' x = c * fa x) /\
         (!p x. p IN s /\ x IN
           group_carrier(general_linear_group(fraction_ring(
             adic_completion_ring (ring_of_integers k) p))) ==> fs p x = v p *
               fs' p x) /\
         (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==> f
           gx = Cx(&0)) /\
         (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==>
           f' gx = Cx(&0))
         ==> !gx. cproduct s v * f' gx = c * f gx`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
       (CONJUNCTS_THEN2 (LABEL_TAC "ze") (LABEL_TAC "va"))))))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr'")
       (CONJUNCTS_THEN2 (LABEL_TAC "ze'") (LABEL_TAC "va'"))))))) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["fi"; "pm"; "ea"; "es"; "of"; "of'"]) THEN
  X_GEN_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
  ASM_CASES_TAC
    `(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))` THENL
   [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ADELE_GL2_FST_SND]) THEN
  REMOVE_THEN "va" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN
  REMOVE_THEN "va'" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ea" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
  ABBREV_TAC `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 = lambda i
    j.
      SND((gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)$i$j)` THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> ((lambda i j.
          ((b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set k p`
  THENL
   [REMOVE_THEN "pr" (MP_TAC o SPEC
     `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    REMOVE_THEN "pr'" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `cproduct s (\p.
       (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
         ((lambda i j.
           ((b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)
             p):((num->A->bool)#(num->A->bool)->bool)^2^2)) =
      cproduct s v *
      cproduct s (\p.
        (fs':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
          ((lambda i j. (b$i$j) p):((num->A->bool)#(num->A->bool)->bool)^2^2))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
      X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "es" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC FINITE_ADELE_GL2_COMPONENT THEN ASM_SIMP_TAC[];
      CONV_TAC COMPLEX_RING];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_IMP; GSYM CONJ_ASSOC] o
      GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REMOVE_THEN "ze" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    REMOVE_THEN "ze'" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

let UNIT_FACTORIZATION_VANISH = prove
 (`!(k:A ring) s f fa ffn
   (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     FINITE s /\ is_unit_factorization k s f fa ffn fs /\
     ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
       fa x = Cx(&0)) \/
      (?p. p IN s /\ prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
           !x. x IN
             group_carrier(general_linear_group(fraction_ring(
               adic_completion_ring (ring_of_integers k) p))) ==> fs p x =
                 Cx(&0)))
     ==> !gx. gx IN group_carrier(general_linear_group(adele_ring k)) ==> f gx
       = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_unit_factorization] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
       (CONJUNCTS_THEN2 (LABEL_TAC "ze") (LABEL_TAC "va"))))))
   (LABEL_TAC "zz"))) THEN
  X_GEN_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ADELE_GL2_FST_SND]) THEN
  REMOVE_THEN "va" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "zz" (DISJ_CASES_THEN2 (LABEL_TAC "z1")
   (X_CHOOSE_THEN `p:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "z2")))))) THENL
   [ASM_SIMP_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x * y = Cx(&0)`) THEN
  ABBREV_TAC `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 = lambda i
    j.
      SND((gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)$i$j)` THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
        ~(p = {ring_0(ring_of_integers k)}) /\ ~(p IN s)
        ==> ((lambda i j.
          ((b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)
            p):((num->A->bool)#(num->A->bool)->bool)^2^2) IN
            local_integral_set k p`
  THENL
   [REMOVE_THEN "pr" (MP_TAC o SPEC
     `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
       ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "z2" MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_GL2_COMPONENT THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_IMP; GSYM CONJ_ASSOC] o
      GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REMOVE_THEN "ze" (MP_TAC o SPEC
      `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
        ASM_REWRITE_TAC[]]);;

let CBD_PURE_TEST_FN_ZERO_OFF = prove
 (`!(k:A ring) chis U s f gx.
     cbd_pure_test_fn k chis U s f /\ ~(gx IN
       group_carrier(general_linear_group(adele_ring k))) ==> f gx = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o el 3 o CONJUNCTS) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN ASM SET_TAC[]);;

let FINITE_ADELE_GL2_PRESCRIBED = prove
 (`!(k:A ring) (y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2) s.
     FINITE s
     ==> (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0
       k}) /\ y p IN
         group_carrier(general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k) p))))
         ==> ?b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2.
               b IN
                 group_carrier(general_linear_group(finite_adele_ring(
                   ring_of_integers k))) /\
               !q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k})
                   ==> ((lambda i j. (b$i$j)
                     q):((num->A->bool)#(num->A->bool)->bool)^2^2) =
                       (if q IN s then y q else ring_matrix_1
                         (fraction_ring(adic_completion_ring (ring_of_integers
                           k) q)))`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_MATRIX_MAP_EVAL_LAMBDA] THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN
    EXISTS_TAC
     `ring_matrix_1 (finite_adele_ring(ring_of_integers (k:A
       ring))):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`
    THEN REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)); GROUP_ID]
      THEN
    REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `b0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc"))) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `p:A->bool`]
    (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_LOCAL_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `local_gl_embedding (ring_of_integers (k:A ring)) p
      ((y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2) p) IN
        group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
          k)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group(finite_adele_ring(ring_of_integers k)))
      (b0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
      (local_gl_embedding (ring_of_integers (k:A ring)) p
         ((y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2) p))` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`; `q:A->bool`;
     `b0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `local_gl_embedding (ring_of_integers (k:A ring)) p
       ((y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2) p)`]
   (CONJUNCT1 ADELICGL2_EVAL_MATRIX)) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REMOVE_THEN "bc" (MP_TAC o SPEC `q:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS] THEN
  REWRITE_TAC[IN_INSERT] THEN ASM_CASES_TAC `q:A->bool = p` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[GROUP_ID]]);;

let UNIT_FACTORIZATION_ZERO = prove
 (`!(k:A ring) s f fa ffn
   (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     FINITE s /\ (!p. p IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0 k})) /\
     is_unit_factorization k s f fa ffn fs /\
     (!gx. gx IN group_carrier(general_linear_group(adele_ring k)) ==> f gx =
       Cx(&0))
     ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
       ==> fa x = Cx(&0)) \/
         (?p. p IN s /\ !x. x IN
           group_carrier(general_linear_group(fraction_ring(
             adic_completion_ring (ring_of_integers k) p))) ==> fs p x =
               Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC ["fi"; "pm"; "uf"; "zf"]) THEN
  MATCH_MP_TAC(TAUT `(~b ==> a) ==> a \/ b`) THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP;
              TAUT `~(a /\ b) <=> a ==> ~b`] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2` (LABEL_TAC "yy"))
      THEN
  X_GEN_TAC `x0:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
    `y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2`;
      `s:(A->bool)->bool`]
    FINITE_ADELE_GL2_PRESCRIBED) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc"))) THEN
  ABBREV_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2 = lambda i j.
        ((x0:((A->complex)->complex)^2^2)$i$j,(b:((A->bool)->(num->A->bool)#
          (num->A->bool)->bool)^2^2)$i$j)` THEN
  SUBGOAL_THEN
   `((lambda i j.
     FST((gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2)$i$j)):((A->complex)->complex)^2^2) = x0 /\
    ((lambda i j.
      SND(gx$i$j)):((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2) = b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gx" THEN SIMP_TAC[CART_EQ; LAMBDA_BETA]; ALL_TAC] THEN
  SUBGOAL_THEN
    `(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))`
        ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ADELE_GL2_FST_SND]; ALL_TAC] THEN
  REMOVE_THEN "zf" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "uf" (MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["-"; "-"; "-"; "pr"; "-"; "va"]) THEN
  REMOVE_THEN "va" (MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "pr" (MP_TAC o SPEC
    `b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN X_GEN_TAC `q:A->bool` THEN
    STRIP_TAC THEN REMOVE_THEN "bc" (MP_TAC o SPEC `q:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN
    REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN
  ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
   (X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `((lambda i j.
     ((b:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j)
       p):((num->A->bool)#(num->A->bool)->bool)^2^2) =
         (y:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2) p`
  SUBST_ALL_TAC THENL
   [REMOVE_THEN "bc" (MP_TAC o SPEC `p:A->bool`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "yy" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scalar multiples of orbital integrals and of matching functions (the      *)
(* integral of a multiple: MEASURE_INTEGRAL_COMPLEX_LMUL_GEN of              *)
(* FLT/automorphic.ml).                                                      *)
(* ------------------------------------------------------------------------- *)

let IS_ORBITAL_INTEGRAL_ON_CMUL = prove
 (`!(G:A group) top d m1 m2 (psi:A->complex) a v.
     ~(a = Cx(&0)) /\
     is_orbital_integral_on G top d m1 m2 (\x. a * psi x) v
     ==> is_orbital_integral_on G top d m1 m2 psi (inv a * v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_orbital_integral_on; section_fn_on] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_VEC_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN
  REWRITE_TAC[COMPLEX_RING `(w:complex) * a * z = a * w * z`] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID]);;

let IS_TWISTED_ORBITAL_INTEGRAL_ON_CMUL = prove
 (`!(G:A group) top s d m1 m2 (psi:A->complex) a v.
     ~(a = Cx(&0)) /\
     is_twisted_orbital_integral_on G top s d m1 m2 (\x. a * psi x) v
     ==> is_twisted_orbital_integral_on G top s d m1 m2 psi (inv a * v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_twisted_orbital_integral_on; twisted_section_fn_on] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:A->real` THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_VEC_0] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_CMUL] THEN
  REWRITE_TAC[COMPLEX_RING `(w:complex) * a * z = a * w * z`] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV; COMPLEX_MUL_LID]);;

let IS_ORBITAL_INTEGRAL_ON_ZERO_VALUE = prove
 (`!(G:A group) top d m1 m2 v.
     is_orbital_integral_on G top d m1 m2 (\x. Cx(&0)) v ==> v = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_orbital_integral_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (SUBST1_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let IS_TWISTED_ORBITAL_INTEGRAL_ON_ZERO_VALUE = prove
 (`!(G:A group) top s d m1 m2 v.
     is_twisted_orbital_integral_on G top s d m1 m2 (\x. Cx(&0)) v
     ==> v = Cx(&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_twisted_orbital_integral_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->real` (SUBST1_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0]);;

let ARE_MATCHING_ON_CMUL = prove
 (`!(rk:A ring) topk (rl:B ring) topl j s n mul2 muk2
    (psi:B^2^2->complex) (f:A^2^2->complex) a.
     are_matching_on rk topk rl topl j s n mul2 muk2 psi f
     ==> are_matching_on rk topk rl topl j s n mul2 muk2
           (\x. a * psi x) (\x. a * f x)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `a = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[are_matching_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o
      MATCH_MP IS_ORBITAL_INTEGRAL_ON_ZERO_VALUE)) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o
      MATCH_MP IS_TWISTED_ORBITAL_INTEGRAL_ON_ZERO_VALUE)) THEN
    REFL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[are_matching_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`; `v:complex`; `v':complex`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!a. ~(a = Cx(&0)) /\ inv a * v' = inv a * v ==> v' = v`) THEN
    EXISTS_TAC `a:complex` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "h1" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`d:B^2^2`; `c:A^2^2`; `y:B^2^2`; `nu1:(A^2^2)measure_space`;
      `nu2:(B^2^2)measure_space`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IS_TWISTED_ORBITAL_INTEGRAL_ON_CMUL THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IS_ORBITAL_INTEGRAL_ON_CMUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC
     [`c:A^2^2`; `nu1:(A^2^2)measure_space`; `v:complex`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `!a. ~(a = Cx(&0)) /\ inv a * v = Cx(&0) ==> v = Cx(&0)`) THEN
    EXISTS_TAC `a:complex` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "h2" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`c:A^2^2`; `nu1:(A^2^2)measure_space`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IS_ORBITAL_INTEGRAL_ON_CMUL THEN ASM_REWRITE_TAC[]]);;

let ARE_MATCHING_ARCH_CMUL = prove
 (`!(k:A ring) (l:B ring) h sg pa fa a.
     are_matching_arch (k,l) h sg pa fa
     ==> are_matching_arch (k,l) h sg (\x. a * pa x) (\x. a * fa x)`,
  REWRITE_TAC[are_matching_arch; ARE_MATCHING_ON_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* A double sum over i, j < m as one sum over n < m * m; a finite sum of     *)
(* continuous functions with compact support is continuous with compact      *)
(* support.                                                                  *)
(* ------------------------------------------------------------------------- *)

let VSUM_VSUM_NUMSEG_LT_DIVMOD = prove
 (`!m (f:num->num->real^N).
     vsum {i | i < m} (\i. vsum {j | j < m} (\j. f j i)) =
     vsum {n | n < m * m} (\n. f (n MOD m) (n DIV m))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; CONJUNCT1 LT; EMPTY_GSPEC; VSUM_CLAUSES];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_VSUM_PRODUCT; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `{i,j | i IN {i | i < m} /\ j IN {j | j < m}} =
    IMAGE (\n. (n DIV m,n MOD m)) {n | n < m * m}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_IMAGE;
                IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(i:num) * m + j` THEN
      ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT;
                   ADD_CLAUSES] THEN
      MATCH_MP_TAC(ARITH_RULE
       `(i + 1) * m <= m * m /\ j < m ==> i * m + j < m * m`) THEN
      ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RDIV_LT_EQ; MOD_LT_EQ]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`x:num`; `m:num`] DIVISION) THEN
    MP_TAC(SPECL [`y:num`; `m:num`] DIVISION) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* ========================================================================= *)
(* First: what the bundles of hypotheses give, and the primes of the         *)
(* element of an annihilator.                                                *)
(* ========================================================================= *)

let CMPL_CYCLIC_FIELDS = prove
 (`!(k:A ring) (l:B ring) h sg.
     cbd_cyclic_extension (k,l) h sg
     ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h`,
  SIMP_TAC[cbd_cyclic_extension]);;

let CMPL_LEVELS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul.
     cbd_comparison_levels (k,l) h sg u s Uk Ul
     ==> cbd_level k s Uk /\
         cbd_level l (cbd_primes_above (k,l) h s) Ul /\ u IN s`,
  SIMP_TAC[cbd_comparison_levels]);;

let CMPL_LEVELS_UNRAMIFIED = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul p Q.
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(p IN s) /\ Q IN prime_fibre (k,l) h p
     ==> ramification_index (ring_of_integers k,ring_of_integers l) h Q = 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_comparison_levels] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p:A->bool` THEN
  ASM_REWRITE_TAC[]);;

let CMPL_PAIR_ELEMENT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s Uk Ul M a.
     cbd_annihilator_pair (k,l) h s Uk Ul M a
     ==> a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
         h a IN ring_carrier(ring_of_integers l) /\ ~(h a = ring_0 l) /\
         (?Ml. cbd_annihilator_element l Ul Ml (h a))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_annihilator_pair; cbd_annihilator_element] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `Ml:B->bool` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `Ml:B->bool` THEN ASM_REWRITE_TAC[]);;

let CMPL_PAIR_UNIT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s Uk Ul M a Q.
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     Q IN cbd_primes_above (k,l) h s
     ==> ~(h a IN Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_annihilator_pair] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2 o CONJUNCT2) ASSUME_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The primes of l that contain h a are the primes above the primes of k     *)
(* that contain a (the prime below is the preimage).                         *)

let CMP_ANN_PRIMES_ABOVE = prove
 (`!(k:A ring) (l:B ring) h a.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     a IN ring_carrier(ring_of_integers k)
     ==> cbd_ann_primes l (h a) =
         cbd_primes_above (k,l) h (cbd_ann_primes k a)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; CBD_PRIMES_ABOVE_MEMBER] THEN
  REWRITE_TAC[cbd_ann_primes; prime_fibre; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:B->bool` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `{x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                     (h:A->B) x IN Q}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `ring_of_integers (l:B ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS];
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]]);;

(* The primes of a are nonzero, outside the bad set and unramified, and the  *)
(* primes above them contain h a and are outside the bad set of l.           *)

let CMP_ANN_PRIMES_OUTSIDE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a
     ==> ~(p = {ring_0 k}) /\ ~(p IN s) /\
         (!Q. Q IN prime_fibre (k,l) h p
              ==> ramification_index
                    (ring_of_integers k,ring_of_integers l) h Q = 1 /\
                  h a IN Q /\
                  ~(Q IN cbd_primes_above (k,l) h s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  SUBGOAL_THEN `~(p = {ring_0 (k:A ring)})` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(a:A) IN {ring_0 (k:A ring)}` THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p ==> (h:A->B) a IN Q`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p /\ (p:A->bool) IN s
        ==> F`
  (LABEL_TAC "nos") THENL
   [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(Q:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s`
    ASSUME_TAC THENL
     [REWRITE_TAC[CBD_PRIMES_ABOVE_MEMBER] THEN EXISTS_TAC `p:A->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`; `Q:B->bool`]
     CMPL_PAIR_UNIT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:A->bool) IN s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      PRIME_FIBRE_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `Q:B->bool`) THEN
    REMOVE_THEN "nos" (MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CMPL_LEVELS_UNRAMIFIED THEN
    MAP_EVERY EXISTS_TAC
     [`sg:B->B`; `u:A->bool`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
      `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool))^2^2->bool`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`; `Q:B->bool`]
     CMPL_PAIR_UNIT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The designated partners. At infinity: the partner of an accepted factor   *)
(* exists, is unique (CBD_ARCH_PARTNER_UNIQUE) and lies in the algebra of k  *)
(* (the kind is split here, once: LS_K3 where the places split,              *)
(* CR_ARCH_PARTNER at the real place).                                       *)
(* ------------------------------------------------------------------------- *)

let CMPL_ARCH_PARTNER_EXISTS = prove
 (`!(k:A ring) (l:B ring) h sg pa.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\ pa IN cbd_arch_accepted l
     ==> ?fa. cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
              fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(el 3 (CONJUNCTS th)) THEN MP_TAC th) THEN
  REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1))))) THEN
  REWRITE_TAC[cbd_arch_kind] THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
     `pa:((B->complex)->complex)^2^2->complex`]
      LS_K3) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `cbd_split_arch_partner (k:A ring,l:B ring) h sg pa` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `pa:((B->complex)->complex)^2^2->complex`]
      CR_ARCH_PARTNER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC `cbd_real_arch_partner (k:A ring,l:B ring) h sg pa` THEN
    ASM_REWRITE_TAC[]]);;

let CMPL_ARCH_PARTNER_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) h sg pa fa.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\ pa IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa
     ==> fa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `pa:((B->complex)->complex)^2^2->complex`]
    CMPL_ARCH_PARTNER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fa':((A->complex)->complex)^2^2->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `fa:((A->complex)->complex)^2^2->complex = fa'` (fun th ->
    ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC CBD_ARCH_PARTNER_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `cbd_ktypes (k:A ring)`;
    `pa:((B->complex)->complex)^2^2->complex`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a prime of a. The primes above a prime of a are primes of h a. The     *)
(* partner of the tensor of the components psl Q * cbd_comp_fin l (h a) j Q  *)
(* is a hecke_convolution with the partner of the tensor of the psl Q        *)
(* (ANN_LOWER_PARTNER_FIN) and it is THE partner (LP_PARTNER_UNIQUE), so it  *)
(* vanishes when that partner vanishes on the group.                         *)
(* ------------------------------------------------------------------------- *)

let CMPL_FIBRE_ANN = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p Q.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\ Q IN prime_fibre (k,l) h p
     ==> Q IN cbd_ann_primes l (h a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `(Q:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
  SIMP_TAC[prime_fibre; IN_ELIM_THM]);;

let CMPL_PARTNER_FIN = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p j psl y.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     j < cbd_comp_card l (h a) /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p psl) y
     ==> ?e. cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring (psl
             Q) (cbd_comp_fin l (h a) j Q))) (hecke_convolution
               (general_linear_group(fraction_ring(adic_completion_ring
                 (ring_of_integers k) p))) (local_integral_set k p)
                   complex_ring y e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
        ==> (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
          Q IN cbd_local_spherical l Q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC CMPL_FIBRE_ANN THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `sg:B->B`; `u:A->bool`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
      `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool))^2^2->bool`; `M:A->bool`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(p:A->bool) IN cbd_ann_primes k a` THEN
  REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`; `p:A->bool`;
    `j:num`;
      `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
          ANN_LOWER_PARTNER_FIN) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC (rand(rand(concl th))) THEN ACCEPT_TAC th));;

let CMPL_PARTNER_FIN_ZERO = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p j psl y d.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     j < cbd_comp_card l (h a) /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p psl) y /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring (psl
             Q) (cbd_comp_fin l (h a) j Q))) d /\
     (!x. x IN
       group_carrier(general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p))) ==> y x = Cx(&0))
     ==> !x. d x = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`; `j:num`;
      `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
          CMPL_PARTNER_FIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC
    `e:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d:((num->A->bool)#(num->A->bool)->bool)^2^2->complex =
    hecke_convolution (general_linear_group(fraction_ring(adic_completion_ring
      (ring_of_integers k) p))) (local_integral_set k p) complex_ring y e`
        SUBST1_TAC THENL
   [MATCH_MP_TAC LP_PARTNER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
      `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p (\Q. hecke_convolution
        (general_linear_group(fraction_ring(adic_completion_ring
          (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
            ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
              complex) Q) (cbd_comp_fin l (h a) j Q))`] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(p:A->bool) IN cbd_ann_primes k a` THEN
    SIMP_TAC[cbd_ann_primes; IN_ELIM_THM];
    MATCH_MP_TAC HECKE_CONVOLUTION_LZERO THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]]);;

(* ========================================================================= *)
(* The terms of a lower companion.                                           *)
(* ========================================================================= *)

(* At a prime p of a: the partner d of the tensor of the convolved           *)
(* components is spherical, p is outside the bad set, and d vanishes on the  *)
(* group when the partner y of the tensor of the components does (the side   *)
(* conditions of STF_PURE_REPLACE).                                          *)

let CMPL_LOWER_COMPONENT = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p j psl y d.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     j < cbd_comp_card l (h a) /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p psl) y /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring (psl
             Q) (cbd_comp_fin l (h a) j Q))) d
     ==> ~(p IN s) /\ d IN cbd_local_spherical k p /\
         ((!x. x IN
           group_carrier(general_linear_group(fraction_ring(
             adic_completion_ring (ring_of_integers k) p))) ==> y x = Cx(&0))
          ==> (!x. x IN
            group_carrier(general_linear_group(fraction_ring(
              adic_completion_ring (ring_of_integers k) p))) ==> d x =
                Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [cbd_local_partner]);
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `s:(A->bool)->bool`;
        `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
            `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
      `p:A->bool`; `j:num`;
        `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            `d:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
     CMPL_PARTNER_FIN_ZERO) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* The j-th term over k: for the designated partners faj of the j-th         *)
(* archimedean piece and dkj p of the tensors of the convolved components,   *)
(* the partner faj is in the algebra of k and a pure test function with      *)
(* the factor faj, the components dkj p at the primes of a and those of f    *)
(* elsewhere exists (STF_PURE_REPLACE; the zero condition at infinity is     *)
(* ANN_LOWER_ARCH_ZERO).                                                     *)

let CMPL_LOWER_TERM = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 pa psl fa ffn fs f j faj
    (dkj:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\ cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     is_unit_factorization k s1 f fa ffn fs /\
     pa IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p
                (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
     j < cbd_comp_card l (h a) /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k)
       (cbd_comp_arch l (h a) j pa) faj /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
            hecke_convolution
              (general_linear_group(fraction_ring(adic_completion_ring
                (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                  (psl Q) (cbd_comp_fin l (h a) j Q))) (dkj p))
     ==> faj IN cbd_arch_algebra k (cbd_ktypes k) /\
         ?e ffn'. (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring
           k))) ==> e gx = Cx(&0)) /\
                  is_unit_factorization k s1 e faj ffn' (\p. if a IN p then dkj
                    p else fs p) /\
                  cbd_pure_test_fn k (cbd_ktypes k) Uk s1 e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "kd"; "pr"; "pu"; "fa"; "ac"; "ap"; "sp"; "fp"; "jc";
    "aj"; "dk"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  SUBGOAL_THEN
   `cbd_comp_arch (l:B ring) ((h:A->B) a) j
     (pa:((B->complex)->complex)^2^2->complex) IN
    cbd_arch_accepted l`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_PIECES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`j:num`;
      `pa:((B->complex)->complex)^2^2->complex`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(faj:((A->complex)->complex)^2^2->complex) IN cbd_arch_algebra
    k (cbd_ktypes k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CMPL_ARCH_PARTNER_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `h:A->B`; `sg:B->B`;
      `cbd_comp_arch (l:B ring) ((h:A->B) a) j
        (pa:((B->complex)->complex)^2^2->complex)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s1:(A->bool)->bool`;
    `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `fa:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            `faj:((A->complex)->complex)^2^2->complex`;
    `\p:A->bool. if (a:A) IN p then
      (dkj:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
        else (fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
          p`]
   STF_PURE_REPLACE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`;
       `pa:((B->complex)->complex)^2^2->complex`;
      `fa:((A->complex)->complex)^2^2->complex`; `j:num`;
        `faj:((A->complex)->complex)^2^2->complex`] ANN_LOWER_ARCH_ZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  USE_THEN "pu" (MP_TAC o SPEC `p:A->bool` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes k a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
  USE_THEN "fp" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  USE_THEN "dk" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`; `j:num`;
      `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `(fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`;
          `(dkj:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
            p`]
   CMPL_LOWER_COMPONENT) THEN
  ASM_REWRITE_TAC[]);;

(* The j-th term over l of a companion is a pure test function:              *)
(* ANN_COMP_EXISTS gives pure terms with the same data, and the data         *)
(* determine a function that is 0 off GL2.                                   *)

let CMPL_UPPER_TERM_PURE = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 pa pf psl ph pj ph' j.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_companion_terms l (h a) (cbd_comp_card l (h a))
       (cbd_comp_fin l (h a)) (cbd_comp_arch l (h a))
       (cbd_primes_above (k,l) h s1) pa pf psl ph pj ph' /\
     j < cbd_comp_card l (h a)
     ==> cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) (pj
       j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC ["cy"; "rl"; "lv"; "pr"; "pp"; "ct"; "jc"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  USE_THEN "ct" (MP_TAC o GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["lf"; "la"; "ls"; "lj"; "lp"]) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
    `Ml:B->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s1`;
    `ph:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->complex`; `pa:((B->complex)->complex)^2^2->complex`;
        `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`])
            THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPL_PAIR_UNIT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
           `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
             bool)->bool))^2^2->bool`;
      `M:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `qj:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool))^2^2->complex` (X_CHOOSE_THEN
        `qs:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
          bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2
     (MP_TAC o SPEC `j:num` o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_companion_terms])
     (MP_TAC o SPEC `j:num`)))) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "lj" (fun th -> USE_THEN "jc" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zp")
   (X_CHOOSE_THEN
     `ffp:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`
       (LABEL_TAC "up"))) THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zq")
   (X_CHOOSE_THEN
     `ffq:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`
       (LABEL_TAC "uq"))) THEN
  USE_THEN "uq" (fun uq -> USE_THEN "up" (fun up ->
    MP_TAC(MATCH_MP UNIT_FACTORIZATION_UNIQUE (CONJ uq up)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* CMP_LOWER_TERMS: the terms of a lower companion are pure test functions   *)
(* with the factorizations of the definition; the partners at infinity are   *)
(* in the algebra of k.                                                      *)
(* ------------------------------------------------------------------------- *)

let CMP_LOWER_TERMS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
   pa pf psl fa ff fs ph f ph' fe.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ff fs ph f ph' fe
     ==> ?pj ej faj dkj.
           (!j. j < cbd_comp_card l (h a)
                ==> cbd_pure_test_fn l (cbd_ktypes l) Ul
                      (cbd_primes_above (k,l) h s1) (pj j) /\
                    (?pf'. is_unit_factorization l
                             (cbd_primes_above (k,l) h s1) (pj j)
                             (cbd_comp_arch l (h a) j pa) pf'
                             (\Q. if h a IN Q
                                  then hecke_convolution
                                    (general_linear_group(fraction_ring(
                                      adic_completion_ring (ring_of_integers l)
                                        Q))) (local_integral_set l Q)
                                          complex_ring
                                         (psl Q) (cbd_comp_fin l (h a) j Q)
                                  else psl Q)) /\
                    cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (ej j) /\
                    cbd_arch_partner (k,l) h sg (cbd_ktypes k)
                      (cbd_comp_arch l (h a) j pa) (faj j) /\
                    faj j IN cbd_arch_algebra k (cbd_ktypes k) /\
                    (!p. p IN cbd_ann_primes k a
                         ==> cbd_local_partner (k,l) h sg p
                               (cbd_fibre_tensor (k,l) h p (\Q.
                                 hecke_convolution
                                   (general_linear_group(fraction_ring(
                                     adic_completion_ring (ring_of_integers l)
                                       Q))) (local_integral_set l Q)
                                         complex_ring (psl Q) (cbd_comp_fin l
                                           (h a) j Q))) (dkj j p)) /\
                    (?ff'. is_unit_factorization k s1 (ej j) (faj j) ff'
                             (\p. if a IN p then dkj j p else fs p))) /\
           ph' = (\g. vsum {j | j < cbd_comp_card l (h a)} (\j. pj j g)) /\
           fe = (\g. vsum {j | j < cbd_comp_card l (h a)} (\j. ej j g))`,
  REPEAT CMPL_GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "kd"; "pr"; "ss"; "pp"; "pf"; "lc"]) THEN
  USE_THEN "lc" (MP_TAC o GEN_REWRITE_RULE I [cbd_lower_companion]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `pj:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool))^2^2->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `faj:num->((A->complex)->complex)^2^2->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
    `dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      THEN
  DISCH_THEN(CMPL_LABELS_TAC ["ct"; "kf"; "ka"; "kp"; "kj"; "ke"]) THEN
  USE_THEN "ct" (MP_TAC o GEN_REWRITE_RULE I [cbd_companion_terms]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["lf"; "la"; "ls"; "lj"; "-"]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    CONJ_TAC THENL
     [USE_THEN "ct" (ACCEPT_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [cbd_companion_terms]);
      USE_THEN "ke" ACCEPT_TAC]] THEN
  X_GEN_TAC `j:num` THEN DISCH_THEN(LABEL_TAC "jc") THEN
  USE_THEN "kj" (fun th -> USE_THEN "jc" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["a1"; "d1"; "z1"; "u1"]) THEN
  USE_THEN "lj" (fun th -> USE_THEN "jc" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["z2"; "u2"]) THEN
  SUBGOAL_THEN
   `cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul
      (cbd_primes_above (k:A ring,l) (h:A->B) s1)
        ((pj:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
          B->bool)->bool))^2^2->complex) j)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CMPL_UPPER_TERM_PURE THEN
    MAP_EVERY EXISTS_TAC
     [`sg:B->B`; `u:A->bool`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`; `M:A->bool`;
      `a:A`; `pa:((B->complex)->complex)^2^2->complex`;
        `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
            `ph:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->complex`;
                `ph':(((B->complex)->complex)#((B->bool)->(num->B->bool)#
                  (num->B->bool)->bool))^2^2->complex`]
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(faj:num->((A->complex)->complex)^2^2->complex) j IN cbd_arch_algebra k
     (cbd_ktypes k) /\
    cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1
      ((ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex) j)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `s:(A->bool)->bool`;
        `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
            `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
      `s1:(A->bool)->bool`; `pa:((B->complex)->complex)^2^2->complex`;
        `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `fa:((A->complex)->complex)^2^2->complex`;
      `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`; `j:num`;
              `(faj:num->((A->complex)->complex)^2^2->complex) j`;
      `(dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
        j`] CMPL_LOWER_TERM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN
       `e:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2->complex` (X_CHOOSE_THEN
           `ffe:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "ze")
         (CONJUNCTS_THEN2 (LABEL_TAC "ue") ASSUME_TAC))))) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "u1" (X_CHOOSE_THEN
      `ffj:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
        (LABEL_TAC "uj")) THEN
    USE_THEN "ue" (fun ue -> USE_THEN "uj" (fun uj ->
      MP_TAC(MATCH_MP UNIT_FACTORIZATION_UNIQUE (CONJ ue uj)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* CMP_LOWER_EXISTS: the designated partner of the companion exists.         *)
(* ========================================================================= *)

(* The data of a lower companion that do not depend on the terms.            *)

let CMPL_LOWER_COMPANION_DATA = prove
 (`!(k:A ring) (l:B ring) h sg a s1 pa pf psl fa ffn fs ph f ph' fek.
     cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ffn fs ph f ph' fek
     ==> pa IN cbd_arch_accepted l /\
         is_unit_factorization l (cbd_primes_above (k,l) h s1) ph pa pf psl /\
         is_unit_factorization k s1 f fa ffn fs /\
         cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
         (!Q. Q IN cbd_ann_primes l (h a)
              ==> Q IN cbd_primes_above (k,l) h s1 /\ psl Q IN
                cbd_local_spherical l Q) /\
         (!p. p IN cbd_ann_primes k a
              ==> p IN s1 /\
                  cbd_local_partner (k,l) h sg p
                    (cbd_fibre_tensor (k,l) h p psl) (fs p))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_lower_companion; cbd_companion_terms] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The terms over l: ANN_COMP_EXISTS for l, h a, the level Ul.               *)

let CMPL_UPPER_EXISTS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 pa pf psl ph.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     is_unit_factorization l (cbd_primes_above (k,l) h s1) ph pa pf psl /\
     pa IN cbd_arch_accepted l /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> Q IN cbd_primes_above (k,l) h s1 /\ psl Q IN cbd_local_spherical
            l Q)
     ==> ?pj ph'.
           cbd_companion_terms l (h a) (cbd_comp_card l (h a))
             (cbd_comp_fin l (h a)) (cbd_comp_arch l (h a))
             (cbd_primes_above (k,l) h s1) pa pf psl ph pj ph' /\
           (!j. j < cbd_comp_card l (h a)
                ==> cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above
                  (k,l) h s1) (pj j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "pr"; "pp"; "lf"; "la"; "ls"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL
   [`Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
    `Ml:B->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s1`;
    `ph:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->complex`; `pa:((B->complex)->complex)^2^2->complex`;
        `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`])
            THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPL_PAIR_UNIT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
           `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
             bool)->bool))^2^2->bool`;
      `M:A->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* The terms over k: the partners faj j at infinity, dkj j p at the primes   *)
(* of a, and the pure test functions ej j, chosen for every j.               *)

let CMPL_LOWER_EXISTS_TERMS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 pa psl fa ffn fs f.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\ cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     is_unit_factorization k s1 f fa ffn fs /\
     pa IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p
                (cbd_fibre_tensor (k,l) h p psl) (fs p))
     ==> ?ej faj dkj.
           !j. j < cbd_comp_card l (h a)
               ==> cbd_arch_partner (k,l) h sg (cbd_ktypes k)
                     (cbd_comp_arch l (h a) j pa) (faj j) /\
                   (!p. p IN cbd_ann_primes k a
                        ==> cbd_local_partner (k,l) h sg p
                              (cbd_fibre_tensor (k,l) h p (\Q.
                                hecke_convolution
                                  (general_linear_group(fraction_ring(
                                    adic_completion_ring (ring_of_integers l)
                                      Q))) (local_integral_set l Q)
                                        complex_ring (psl Q) (cbd_comp_fin l (h
                                          a) j Q))) (dkj j p)) /\
                   (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring
                     k))) ==> ej j gx = Cx(&0)) /\
                   (?ffn'. is_unit_factorization k s1 (ej j) (faj j) ffn'
                             (\p. if a IN p then dkj j p else fs p)) /\
                   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (ej j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "kd"; "pr"; "pu"; "fa"; "ac"; "ap"; "sp"; "fp"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  SUBGOAL_THEN
   `?faj. !j. j < cbd_comp_card (l:B ring) ((h:A->B) a)
              ==> cbd_arch_partner (k:A ring,l) h sg (cbd_ktypes k)
                    (cbd_comp_arch l (h a) j
                      (pa:((B->complex)->complex)^2^2->complex)) (faj j)`
  (X_CHOOSE_THEN `faj:num->((A->complex)->complex)^2^2->complex` (LABEL_TAC
    "fj")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
      `cbd_comp_arch (l:B ring) ((h:A->B) a) j
        (pa:((B->complex)->complex)^2^2->complex)`]
     CMPL_ARCH_PARTNER_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_PIECES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`j:num`;
        `pa:((B->complex)->complex)^2^2->complex`] o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `fx:((A->complex)->complex)^2^2->complex`
        STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `fx:((A->complex)->complex)^2^2->complex` THEN
        ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?dkj. !j p. j < cbd_comp_card (l:B ring) ((h:A->B) a) /\
                p IN cbd_ann_primes (k:A ring) a
                ==> cbd_local_partner (k,l) h sg p
                      (cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p (\Q.
                        hecke_convolution
                          (general_linear_group(fraction_ring(
                            adic_completion_ring (ring_of_integers l) Q)))
                              (local_integral_set l Q) complex_ring
                                ((psl:(B->bool)->((num->B->bool)#(num->B->
                                  bool)->bool)^2^2->complex) Q) (cbd_comp_fin l
                                    (h a) j Q))) (dkj j p)`
  (X_CHOOSE_THEN
    `dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      (LABEL_TAC "dj")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `p:A->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `s:(A->bool)->bool`;
        `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
            `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
      `p:A->bool`; `j:num`;
        `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `(fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
            p`]
     CMPL_PARTNER_FIN) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `ex:((num->A->bool)#(num->A->bool)->bool)^2^2->complex` (fun th ->
      EXISTS_TAC (rand(concl th)) THEN ACCEPT_TAC th));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ej. !j. j < cbd_comp_card (l:B ring) ((h:A->B) a)
             ==> (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring
               k))) ==> ej j gx = Cx(&0)) /\
                 (?ffn'. is_unit_factorization (k:A ring) s1 (ej j)
                           ((faj:num->((A->complex)->complex)^2^2->complex) j)
                             ffn'
                           (\p. if a IN p then
                             (dkj:num->(A->bool)->((num->A->bool)#(num->A->
                               bool)->bool)^2^2->complex) j p
                                else
                                  (fs:(A->bool)->((num->A->bool)#(num->A->
                                    bool)->bool)^2^2->complex) p)) /\
                 cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (ej j)`
  (X_CHOOSE_THEN
    `ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex` (LABEL_TAC "ej")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `s:(A->bool)->bool`;
        `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
            `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
      `s1:(A->bool)->bool`; `pa:((B->complex)->complex)^2^2->complex`;
        `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `fa:((A->complex)->complex)^2^2->complex`;
      `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`; `j:num`;
              `(faj:num->((A->complex)->complex)^2^2->complex) j`;
      `(dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
        j`] CMPL_LOWER_TERM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `e:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex` (X_CHOOSE_THEN
          `ffe:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      STRIP_ASSUME_TAC) o CONJUNCT2) THEN
    EXISTS_TAC
      `e:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
      `ffe:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN
        ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2->complex`;
       `faj:num->((A->complex)->complex)^2^2->complex`;
         `dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
           complex`] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "fj" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
  USE_THEN "ej" (fun th -> FIRST_ASSUM
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) o
    MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  USE_THEN "dj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CMP_LOWER_EXISTS = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1
   pa pf psl fa ff fs ph f.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) ph /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
     cbd_arch_kind (k,l) h /\
     is_unit_factorization l (cbd_primes_above (k,l) h s1) ph pa pf psl /\
     is_unit_factorization k s1 f fa ff fs /\
     pa IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
     (!p. p IN cbd_ann_primes k a
          ==> p IN s1 /\
              (!Q. Q IN prime_fibre (k,l) h p
                   ==> psl Q IN cbd_local_spherical l Q) /\
              cbd_local_partner (k,l) h sg p
                (cbd_fibre_tensor (k,l) h p psl) (fs p))
     ==> ?ph' fe. cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ff fs
                    ph f ph' fe /\
                  cbd_test_fn l (cbd_ktypes l) Ul
                    (cbd_primes_above (k,l) h s1) ph' /\
                  cbd_test_fn k (cbd_ktypes k) Uk s1 fe`,
  REPEAT CMPL_GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "pr"; "ss"; "pp"; "pf"; "kd"; "lf"; "kf"; "la"; "ka";
    "hp"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  SUBGOAL_THEN
   `!Q. Q IN cbd_ann_primes (l:B ring) ((h:A->B) a)
        ==> Q IN cbd_primes_above (k:A ring,l) h s1 /\
            (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
              Q IN cbd_local_spherical l Q`
  (LABEL_TAC "ls") THENL
   [X_GEN_TAC `Q:B->bool` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
      CMP_ANN_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CBD_PRIMES_ABOVE_MEMBER] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    USE_THEN "hp" (fun th -> FIRST_ASSUM
      (STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `s1:(A->bool)->bool`; `pa:((B->complex)->complex)^2^2->complex`;
      `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `ph:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->complex`]
   CMPL_UPPER_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `pj:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool))^2^2->complex` (X_CHOOSE_THEN
        `ph':(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
          bool)->bool))^2^2->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "ct") (LABEL_TAC "pt")))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `s1:(A->bool)->bool`; `pa:((B->complex)->complex)^2^2->complex`;
      `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `fa:((A->complex)->complex)^2^2->complex`;
    `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`] CMPL_LOWER_EXISTS_TERMS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex` (X_CHOOSE_THEN
        `faj:num->((A->complex)->complex)^2^2->complex`
   (X_CHOOSE_THEN
     `dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`
       (LABEL_TAC "tj")))) THEN
  MAP_EVERY EXISTS_TAC
   [`ph':(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
     bool))^2^2->complex`;
    `\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2. vsum {j | j < cbd_comp_card (l:B ring) ((h:A->B) a)}
                    (\j.
                      (ej:num->(((A->complex)->complex)#((A->bool)->(num->A->
                        bool)#(num->A->bool)->bool))^2^2->complex) j gx)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[cbd_lower_companion] THEN
    MAP_EVERY EXISTS_TAC
     [`pj:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
       bool)->bool))^2^2->complex`;
         `ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2->complex`;
             `faj:num->((A->complex)->complex)^2^2->complex`;
      `dkj:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
        THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
     [USE_THEN "hp" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      SIMP_TAC[];
      USE_THEN "tj" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      SIMP_TAC[]];
    REWRITE_TAC[cbd_test_fn] THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_comp_card (l:B ring) ((h:A->B) a)`;
       `pj:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
         bool)->bool))^2^2->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "ct" (ACCEPT_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_companion_terms]);
    REWRITE_TAC[cbd_test_fn] THEN
    MAP_EVERY EXISTS_TAC
     [`cbd_comp_card (l:B ring) ((h:A->B) a)`;
       `ej:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex`] THEN
    REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "tj" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* CMP_LOWER_MATCHING: the companion and its designated partner match.       *)
(* ========================================================================= *)

(* Two functions with unit factorizations over the primes above s1 and over  *)
(* s1 whose archimedean factors match and whose components match at every   *)
(* prime of s1 (the tensor over the fibre against the component) match; the  *)
(* function over l, when a pure test function with its factor in the         *)
(* algebra, is a pure test function "above" (LS_ABOVE_PURE turns the unit    *)
(* factorization into a semilocal one).                                      *)

let CMPL_MATCHING_PURE = prove
 (`!(k:A ring) (l:B ring) h sg Ul s1 pt ft pa pf pc fa ffn fc.
     cbd_cyclic_extension (k,l) h sg /\ FINITE s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
       /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) pt /\
     is_unit_factorization l (cbd_primes_above (k,l) h s1) pt pa pf pc /\
     pa IN cbd_arch_algebra l (cbd_ktypes l) /\
     is_unit_factorization k s1 ft fa ffn fc /\
     are_matching_arch (k,l) h sg pa fa /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p pc) (fc p))
     ==> are_matching_at (k,l) h sg s1 pt ft /\
         cbd_pure_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 pt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "fi"; "pm"; "pu"; "lf"; "al"; "kf"; "ma"; "ml"]) THEN
  SUBGOAL_THEN
   `is_semilocal_factorization (k:A ring,l:B ring) h s1
     (pt:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
       bool))^2^2->complex) pa pf
      (\p. cbd_fibre_tensor (k,l) h p
        (pc:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex))`
  (LABEL_TAC "sl") THENL
   [MATCH_MP_TAC LS_ABOVE_PURE THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[are_matching_at] THEN
    MAP_EVERY EXISTS_TAC
     [`pa:((B->complex)->complex)^2^2->complex`;
       `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
      `\p:A->bool. cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p
                     (pc:(B->bool)->((num->B->bool)#(num->B->bool)->
                       bool)^2^2->complex)`;
      `fa:((A->complex)->complex)^2^2->complex`;
        `ffn:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `fc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
            THEN
    ASM_REWRITE_TAC[];
    USE_THEN "pu" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
    REWRITE_TAC[cbd_pure_test_fn_above] THEN
    DISCH_THEN(CMPL_LABELS_TAC ["-"; "-"; "co"; "cs"; "bi"; "-"]) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`pa:((B->complex)->complex)^2^2->complex`;
       `pf:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
      `\p:A->bool. cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p
                     (pc:(B->bool)->((num->B->bool)#(num->B->bool)->
                       bool)^2^2->complex)`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* CMP_LEVEL_SUPERSET: a level is a level for every larger finite set of     *)
(* nonzero primes (the local groups at the new primes are the whole groups   *)
(* in the product form; integrality is the clause before it).                *)
(* ========================================================================= *)

let CMP_LEVEL_SUPERSET = prove
 (`!(k:A ring) s s1 U.
     cbd_level k s U /\ FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1
          ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     ==> cbd_level k s1 U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "triv")
       (X_CHOOSE_THEN
         `Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool`
           (LABEL_TAC "prod")))))))) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC
     `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2` THEN STRIP_TAC THEN
    USE_THEN "triv" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
    EXISTS_TAC `\p:A->bool. if p IN s then
      (Up:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->bool) p
                else (:((num->A->bool)#(num->A->bool)->bool)^2^2)` THEN
    USE_THEN "prod" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN GEN_TAC THEN
    REPEAT(MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
           DISCH_TAC) THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[IN_UNIV];
      SUBGOAL_THEN `(p:A->bool) IN s1` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The zero function is in the archimedean algebra (the empty sum).          *)
(* ------------------------------------------------------------------------- *)

let CMPL_ARCH_ALGEBRA_ZERO = prove
 (`!(k:A ring) chis. (\x. Cx(&0)) IN cbd_arch_algebra k chis`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  EXISTS_TAC `0` THEN EXISTS_TAC `(\j x.
    Cx(&0)):num->((A->complex)->complex)^2^2->complex` THEN
  REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* The local image of a level at a nonzero prime is an open compact subgroup *)
(* (subgroup: the image under the component homomorphism; open and compact:  *)
(* its indicator is a local test function, a component of the level unit     *)
(* with the zero factor, STF_LEVEL_UNIT_PURE_EXTEND).                        *)
(* ------------------------------------------------------------------------- *)

let CMPL_LEVEL_IMAGE = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> IMAGE (local_at k p) U subgroup_of
       general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p)) /\
         open_in (general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers k) p)) (adic_completion_field_topology
             (ring_of_integers k) p)) (IMAGE (local_at k p) U) /\
         compact_in (general_linear_topology
           (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (adic_completion_field_topology (ring_of_integers k) p)) (IMAGE
               (local_at k p) U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (local_at (k:A ring) p) U subgroup_of
    general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
      k) p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `(general_linear_group(adele_ring (k:A
      ring)):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2)group)` THEN
    ASM_SIMP_TAC[LOCAL_AT_GROUP_HOMOMORPHISM] THEN
    FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INDICATOR_LOCALLY_CONSTANT_OPEN_COMPACT THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_level]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["-"; "-"; "-"; "fs"; "ps"; "-"; "-"]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `(p:A->bool) INSERT s`;
    `(\x. Cx(&0)):((A->complex)->complex)^2^2->complex`]
      STF_LEVEL_UNIT_PURE_EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CMPL_ARCH_ALGEBRA_ZERO; FINITE_INSERT;
                    FORALL_IN_INSERT] THEN
    SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ffz:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
   (MP_TAC o SPEC `p:A->bool` o el 2 o CONJUNCTS o
    GEN_REWRITE_RULE I [is_unit_factorization]) o CONJUNCT2) THEN
  REWRITE_TAC[IN_INSERT; is_local_test_fn] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Convolutions for the measure local_haar k p. On spherical functions the   *)
(* integral is the coset sum (HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN; the       *)
(* integral group has measure 1). The convolution of a function that is      *)
(* right invariant under the local image of a level with the indicator of    *)
(* that image is the volume times the function. The volume is 1 outside the  *)
(* bad set (GPS_LEVEL_LOCAL) and never 0.                                    *)
(* ------------------------------------------------------------------------- *)

let CMPL_SPHERICAL_CONVOLUTION = prove
 (`!(k:A ring) p f1 f2.
     number_field k /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     f1 IN cbd_local_spherical k p /\ f2 IN cbd_local_spherical k p
     ==> cbd_local_convolution k p f1 f2 = hecke_convolution
       (general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p))) (local_integral_set k p) complex_ring f1
           f2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN
  REWRITE_TAC[cbd_local_convolution] THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[hecke_convolution; COMPLEX_RING_CLAUSES]] THEN
  SUBGOAL_THEN
   `!y z. y IN local_integral_set (k:A ring) p /\ z IN
     group_carrier(general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers k) p)))
          ==> (f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
            (group_mul (general_linear_group(fraction_ring(adic_completion_ring
              (ring_of_integers k) p))) y z) = f2 z`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) IN
     cbd_local_spherical k p` THEN
    REWRITE_TAC[cbd_local_spherical; hecke_functions; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] COMPACT_OPEN_LOCAL_INTEGRAL_SET) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring))
       (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
         `(general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (p:A->bool)))
             (adic_completion_field_topology (ring_of_integers k)
               p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`;
                 `local_haar (k:A ring) p`;
    `local_integral_set (k:A ring) p`;
      `f1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `f2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `x:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   HECKE_CONVOLUTION_HAAR_INTEGRAL_GEN) THEN
  ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                  GSYM cbd_local_spherical] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP); COMPLEX_MUL_LID]);;

let CMPL_LOCAL_CONVOLUTION_UNIT = prove
 (`!(k:A ring) s U p (ph:((num->A->bool)#(num->A->bool)->bool)^2^2->complex) x.
     number_field k /\ cbd_level k s U /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     (!y z. y IN
       group_carrier(general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p))) /\ z IN IMAGE (local_at k p) U
            ==> ph(group_mul
              (general_linear_group(fraction_ring(adic_completion_ring
                (ring_of_integers k) p))) y z) = ph y) /\
     x IN group_carrier(general_linear_group(fraction_ring(adic_completion_ring
       (ring_of_integers k) p)))
     ==> cbd_local_convolution k p ph
           (\y. if y IN IMAGE (local_at k p) U then Cx(&1) else Cx(&0)) x =
         Cx(measure_value (local_haar k p) (IMAGE (local_at k p) U)) * ph x`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[cbd_local_convolution] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `p:A->bool`]
    CMPL_LEVEL_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring))
       (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
         `(general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (p:A->bool)))
             (adic_completion_field_topology (ring_of_integers k)
               p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`;
                 `local_haar (k:A ring) p`;
    `IMAGE (local_at (k:A ring) p) U`;
      `ph:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `x:((num->A->bool)#(num->A->bool)->bool)^2^2`]
   HAAR_INTEGRAL_SUBGROUP_INDICATOR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)]);;

let CMPL_LEVEL_VOLUME_ONE = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\ ~(p IN s)
     ==> IMAGE (local_at k p) U = local_integral_set k p /\
         measure_value (local_haar k p) (IMAGE (local_at k p) U) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `p:A->bool`]
    GPS_LEVEL_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]);;

let CMPL_LEVEL_VOLUME_NONZERO = prove
 (`!(k:A ring) s U p.
     number_field k /\ cbd_level k s U /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> ~(measure_value (local_haar k p) (IMAGE (local_at k p) U) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `p:A->bool`]
    CMPL_LEVEL_IMAGE) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] LOCAL_HAAR) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring))
       (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
         `(general_linear_topology (fraction_ring(adic_completion_ring
           (ring_of_integers (k:A ring)) (p:A->bool)))
             (adic_completion_field_topology (ring_of_integers k)
               p):(((num->A->bool)#(num->A->bool)->bool)^2^2)topology)`;
                 `local_haar (k:A ring) p`;
    `IMAGE (local_at (k:A ring) p) U`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[measure_null] THEN
  SUBGOAL_THEN
   `IMAGE (local_at (k:A ring) p) U IN measure_finite (local_haar k p)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o GEN_REWRITE_RULE I
      [haar_measure]) THEN
    DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS o
      GEN_REWRITE_RULE I [radon_measure]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id
      (general_linear_group(fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring))
          (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)` THEN
    ASM_MESON_TAC[IN_SUBGROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Scalar multiples in the archimedean algebra. COPIES, under CMPL_ names,   *)
(* of five lemmas of FLT/cbd_ann_companion.ml, with their proofs: the        *)
(* scalar multiple of an archimedean test factor (there the proof of         *)
(* SPM_ARCH_TEST_FACTOR_CMUL of FLT/archsplitfam.ml), of a member of a       *)
(* complex function span, of a cut submodule, of a bi-finite factor, and of  *)
(* a member of the archimedean algebra.                                      *)
(* ------------------------------------------------------------------------- *)

let CMPL_ARCH_TEST_FACTOR_CMUL =
  let dl = prove
   (`!(f:real^1->complex) f' a x.
       (f has_vector_derivative f') (at x)
       ==> ((\t. a * f t) has_vector_derivative (a * f')) (at x)`,
    (* Multivariate/canal.ml *)
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]) in
  prove
 (`!(l:B ring) (phia:((B->complex)->complex)^2^2->complex) (a:complex).
     number_field l /\ is_arch_test_factor l phia
     ==> is_arch_test_factor l (\g. a * phia g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_arch_test_factor] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:(((B->complex)->complex)^2^2->complex)->bool`
      STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `c:(((B->complex)->complex)^2^2)->bool`
      STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `c:(((B->complex)->complex)^2^2)->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  EXISTS_TAC
   `{fz:((B->complex)->complex)^2^2->complex |
       ?q. q IN d /\
           !x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
               ==> fz x = a * q x}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `phia:((B->complex)->complex)^2^2->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `fz:((B->complex)->complex)^2^2->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->complex)->complex)^2^2->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qe"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:((B->complex)->complex)^2^2->complex`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "du")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `\x:((B->complex)->complex)^2^2.
                  a * (q:((B->complex)->complex)^2^2->complex) x` THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN CONJ_TAC THENL
     [USE_THEN "qe" (fun th -> SIMP_TAC[th]);
      MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL_EUCLIDEAN THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV]];
    ALL_TAC] THEN
  X_GEN_TAC `u:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "du" (MP_TAC o SPEC `u:((B->complex)->complex)^2^2`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(general_linear_group(infinite_adele_ring l))
        ==> ((\t:real^1. (fz:((B->complex)->complex)^2^2->complex) ((lambda i
            j. RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
             has_vector_derivative
             (a * vector_derivative
                   (\t:real^1. (q:((B->complex)->complex)^2^2->complex)
                       ((lambda i j. RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
                   (at (lift(&0)))))
            (at (lift(&0)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `x:((B->complex)->complex)^2^2`;
      `u:((B->complex)->complex)^2^2`] GL_INFINITE_ADELE_LINE_OPEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC
     `\t:real^1. a * (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
         RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2)` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "qe" MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `dist(t:real^1,lift(&0)) < e` THEN
      REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP; REAL_SUB_RZERO];
      MATCH_MP_TAC dl THEN REWRITE_TAC[GSYM VECTOR_DERIVATIVE_WORKS] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[has_vector_derivative; differentiable];
    EXISTS_TAC `\x:((B->complex)->complex)^2^2.
       vector_derivative
        (\t:real^1. (q:((B->complex)->complex)^2^2->complex) ((lambda i j.
            RESTRICTION (complex_embeddings l)
            (\e. ((x:((B->complex)->complex)^2^2)$i$j) e + Cx (drop t) *
                ((u:((B->complex)->complex)^2^2)$i$j) e))
          :((B->complex)->complex)^2^2))
        (at (lift(&0)))` THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:((B->complex)->complex)^2^2` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC VECTOR_DERIVATIVE_AT THEN ASM_SIMP_TAC[]]);;

let CMPL_COMPLEX_FUNCTION_SPAN_CMUL = prove
 (`!(s:(B->complex)->bool) f a.
        f IN complex_function_span s
        ==> (\x. a * f x) IN complex_function_span s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_function_span; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `c:num->complex`
    (X_CHOOSE_THEN `g0:num->B->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `\i:num. a * (c:num->complex) i`; `g0:num->B->complex`] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG; COMPLEX_MUL_ASSOC]);;

let CMPL_ARCH_FACTOR_CUT_SUBMODULE_CMUL = prove
 (`!(k:A ring) tys f a.
        f IN arch_factor_cut_submodule k tys
        ==> (\x. a * f x) IN arch_factor_cut_submodule k tys`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[arch_factor_cut_submodule] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; CMPL_COMPLEX_FUNCTION_SPAN_CMUL]);;

let CMPL_ARCH_FACTOR_BI_FINITE_CMUL = prove
 (`!(k:A ring) tys fa a.
        is_arch_factor_bi_finite k tys fa
        ==> is_arch_factor_bi_finite k tys (\x. a * fa x)`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[is_arch_factor_bi_finite; arch_factor_dual_cut_submodule] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x. if x IN group_carrier
                    (general_linear_group(infinite_adele_ring (k:A ring)))
           then a * (fa:((A->complex)->complex)^2^2->complex)
                      (group_inv
                         (general_linear_group(infinite_adele_ring k)) x)
           else Cx(&0)) =
      (\x. a * (\x. if x IN group_carrier
                           (general_linear_group(infinite_adele_ring k))
                    then fa(group_inv
                              (general_linear_group(infinite_adele_ring k))
                              x)
                    else Cx(&0)) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO];
      MATCH_MP_TAC CMPL_ARCH_FACTOR_CUT_SUBMODULE_CMUL THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CMPL_ARCH_FACTOR_CUT_SUBMODULE_CMUL THEN ASM_REWRITE_TAC[]]);;

let CMPL_ARCH_ALGEBRA_CMUL = prove
 (`!(k:A ring) chis fa a.
        number_field k /\ fa IN cbd_arch_algebra k chis
        ==> (\x. a * fa x) IN cbd_arch_algebra k chis`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_algebra; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN
     `faj:num->((A->complex)->complex)^2^2->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (x:((A->complex)->complex)^2^2).
        a * (faj:num->((A->complex)->complex)^2^2->complex) j x`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CMPL_ARCH_TEST_FACTOR_CMUL THEN
      ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CMPL_ARCH_FACTOR_BI_FINITE_CMUL THEN
      ASM_REWRITE_TAC[ETA_AX]];
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the archimedean algebra is 0 off GL2 of the infinite adeles *)
(* (CBD_ARCH_ALGEBRA_ZERO_OFF); so a convolution whose first factor is in    *)
(* the algebra and vanishes on the group vanishes.                           *)
(* ------------------------------------------------------------------------- *)

let CMPL_ARCH_CONVOLUTION_ZERO = prove
 (`!(k:A ring) chis fa1 fa2.
     fa1 IN cbd_arch_algebra k chis /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
       fa1 y = Cx(&0))
     ==> !x. cbd_arch_convolution k fa1 fa2 x = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y:((A->complex)->complex)^2^2.
    (fa1:((A->complex)->complex)^2^2->complex) y = Cx(&0)`
   (fun th -> REWRITE_TAC[cbd_arch_convolution; th]) THENL
   [X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN ASM_CASES_TAC
     `(y:((A->complex)->complex)^2^2) IN
       group_carrier(general_linear_group(infinite_adele_ring k))` THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[CBD_ARCH_ALGEBRA_ZERO_OFF]];
    REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0;
                COND_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The partner of a convolution of accepted factors: the convolution is      *)
(* accepted (ANN_ARCH_CONVOLUTION_ACCEPTED), its designated partner is the   *)
(* convolution of the partners (LS_K3_CONV where the places split,           *)
(* CR_ARCH_PARTNER_CONV at the real place), which is in the algebra of k.    *)
(* ------------------------------------------------------------------------- *)

let CMPL_ARCH_CONV_PARTNER = prove
 (`!(k:A ring) (l:B ring) h sg pa1 pa2 fa1 fa2.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_arch_kind (k,l) h /\
     pa1 IN cbd_arch_accepted l /\ pa2 IN cbd_arch_accepted l /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa1 fa1 /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa2 fa2
     ==> cbd_arch_convolution l pa1 pa2 IN cbd_arch_accepted l /\
         cbd_arch_partner (k,l) h sg (cbd_ktypes k)
           (cbd_arch_convolution l pa1 pa2)
           (cbd_arch_convolution k fa1 fa2) /\
         cbd_arch_convolution k fa1 fa2 IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC ["cy"; "rl"; "kd"; "a1"; "a2"; "p1"; "p2"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  SUBGOAL_THEN `cbd_arch_convolution (l:B ring) pa1 pa2 IN cbd_arch_accepted l`
  (LABEL_TAC "ac") THENL
   [MP_TAC(ISPECL [`l:B ring`; `pa1:((B->complex)->complex)^2^2->complex`;
     `pa2:((B->complex)->complex)^2^2->complex`]
      ANN_ARCH_CONVOLUTION_ACCEPTED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ac" (fun th -> REWRITE_TAC[th]) THEN
  MAP_EVERY (fun lab -> USE_THEN lab
    (MP_TAC o REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]))
    ["a1"; "a2"; "ac"] THEN
  DISCH_THEN(CMPL_LABELS_TAC ["cg"; "cb"; "-"]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["g2"; "b2"; "-"]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["g1"; "b1"; "-"]) THEN
  USE_THEN "kd" (MP_TAC o GEN_REWRITE_RULE I [cbd_arch_kind]) THEN
  DISCH_THEN(DISJ_CASES_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [SUBGOAL_THEN
     `fa1 = cbd_split_arch_partner (k:A ring,l:B ring) h sg pa1 /\
      fa2 = cbd_split_arch_partner (k,l) h sg pa2`
    (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC CBD_ARCH_PARTNER_UNIQUE THENL
       [MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
          `cbd_ktypes (k:A ring)`; `pa1:((B->complex)->complex)^2^2->complex`]
            THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       `pa1:((B->complex)->complex)^2^2->complex`] LS_K3) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
          `cbd_ktypes (k:A ring)`; `pa2:((B->complex)->complex)^2^2->complex`]
            THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       `pa2:((B->complex)->complex)^2^2->complex`] LS_K3) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `cbd_arch_convolution (l:B ring) pa1 pa2`] LS_K3) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `pa1:((B->complex)->complex)^2^2->complex`;
                     `pa2:((B->complex)->complex)^2^2->complex`] LS_K3_CONV)
                       THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[];
    SUBGOAL_THEN
     `fa1 = cbd_real_arch_partner (k:A ring,l:B ring) h sg pa1 /\
      fa2 = cbd_real_arch_partner (k,l) h sg pa2`
    (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC CBD_ARCH_PARTNER_UNIQUE THENL
       [MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
          `cbd_ktypes (k:A ring)`; `pa1:((B->complex)->complex)^2^2->complex`]
            THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       `pa1:((B->complex)->complex)^2^2->complex`]
                         CR_ARCH_PARTNER) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
          `cbd_ktypes (k:A ring)`; `pa2:((B->complex)->complex)^2^2->complex`]
            THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                       `pa2:((B->complex)->complex)^2^2->complex`]
                         CR_ARCH_PARTNER) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `cbd_arch_convolution (l:B ring) pa1 pa2`]
      CR_ARCH_PARTNER) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                   `pa1:((B->complex)->complex)^2^2->complex`;
                     `pa2:((B->complex)->complex)^2^2->complex`]
                       CR_ARCH_PARTNER_CONV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* CMP_LOWER_PRODUCT. The convolution of a pure test function f1 with a      *)
(* function f2 whose components are the indicators of the local images of    *)
(* the level off a set t of primes outside the bad set, both with spherical  *)
(* components on t: r times the convolution is a pure test function with     *)
(* the components of f1 off t and the hecke_convolution of the components on *)
(* t; the volumes of the local images at the bad primes go into the factor   *)
(* at infinity. One field; used for l and for k.                             *)
(* ========================================================================= *)

(* The pure test function with the kept components (STF_PURE_REPLACE).       *)

let CMPL_CONV_TERM_REPLACE = prove
 (`!(k:A ring) s U s1 f1 fa1 ff1 c1
   (c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) t
     (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) fa'.
     number_field k /\ cbd_level k s U /\
     cbd_pure_test_fn k (cbd_ktypes k) U s1 f1 /\
     is_unit_factorization k s1 f1 fa1 ff1 c1 /\
     fa' IN cbd_arch_algebra k (cbd_ktypes k) /\
     ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
       fa1 x = Cx(&0))
      ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> fa' x = Cx(&0))) /\
     (!p. p IN s1 /\ ~(p IN t) ==> c' p = c1 p) /\
     (!p. p IN s1 /\ p IN t
          ==> ~(p IN s) /\ c1 p IN cbd_local_spherical k p /\
              c2 p IN cbd_local_spherical k p /\
              c' p = hecke_convolution
                (general_linear_group(fraction_ring(adic_completion_ring
                  (ring_of_integers k) p))) (local_integral_set k p)
                    complex_ring (c1 p) (c2 p))
     ==> ?gg ffg. (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring
       k))) ==> gg gx = Cx(&0)) /\
                  is_unit_factorization k s1 gg fa' ffg c' /\
                  cbd_pure_test_fn k (cbd_ktypes k) U s1 gg`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["nf"; "lv"; "pu"; "u1"; "al"; "az"; "ot"; "it"]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s1:(A->bool)->bool`;
    `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `fa1:((A->complex)->complex)^2^2->complex`;
        `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            `fa':((A->complex)->complex)^2^2->complex`;
    `c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      STF_PURE_REPLACE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p:A->bool) IN t` THENL
   [DISJ2_TAC THEN REMOVE_THEN "it" (MP_TAC o SPEC `p:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[cbd_local_spherical] THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                      GSYM cbd_local_spherical];
      DISCH_TAC THEN X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2`
        THEN DISCH_THEN(K ALL_TAC) THEN
      SPEC_TAC(`x:((num->A->bool)#(num->A->bool)->bool)^2^2`,`x:((num->A->
        bool)#(num->A->bool)->bool)^2^2`) THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_LZERO THEN
      ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP]];
    DISJ1_TAC THEN USE_THEN "ot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* When f1 vanishes on GL2 of the adeles, so do the convolution and the      *)
(* function with the kept components (the zero dichotomy).                   *)

let CMPL_CONV_TERM_ZERO = prove
 (`!(k:A ring) U s1 f1 fa1 ff1 c1 f2
   (c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) t
     (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) fa' gg
       ffg.
     FINITE s1 /\ (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p =
       {ring_0 k})) /\
     cbd_pure_test_fn k (cbd_ktypes k) U s1 f1 /\
     is_unit_factorization k s1 f1 fa1 ff1 c1 /\
     ((!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
       fa1 x = Cx(&0))
      ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> fa' x = Cx(&0))) /\
     (!p. p IN s1 /\ ~(p IN t) ==> c' p = c1 p) /\
     (!p. p IN s1 /\ p IN t ==> c' p = hecke_convolution
       (general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p))) (local_integral_set k p) complex_ring (c1 p)
           (c2 p)) /\
     (!gx. ~(gx IN group_carrier(general_linear_group(adele_ring k))) ==> gg gx
       = Cx(&0)) /\
     is_unit_factorization k s1 gg fa' ffg c' /\
     (!gx. gx IN group_carrier(general_linear_group(adele_ring k)) ==> f1 gx =
       Cx(&0))
     ==> gg = (\gx. Cx(&0)) /\ cbd_convolution k f1 f2 = (\gx. Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["fi"; "pm"; "pu"; "u1"; "az"; "ot"; "it"; "zg"; "ug"; "z1"]) THEN
  SUBGOAL_THEN
    `!gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2.
        (f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) gx = Cx(&0)` (LABEL_TAC "zz") THENL
   [X_GEN_TAC
     `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2` THEN ASM_CASES_TAC
         `(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2) IN group_carrier(general_linear_group(adele_ring
             k))` THENL
     [ASM_SIMP_TAC[]; ASM_SMT_TAC[CBD_PURE_TEST_FN_ZERO_OFF]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[cbd_convolution; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0; COND_ID]] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
  ASM_CASES_TAC
    `(gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2) IN group_carrier(general_linear_group(adele_ring k))` THENL
        [ALL_TAC; ASM_SIMP_TAC[]] THEN
  POP_ASSUM MP_TAC THEN
    SPEC_TAC(`gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2`,`gx:(((A->complex)->complex)#((A->bool)->(num->A->
        bool)#(num->A->bool)->bool))^2^2`) THEN
  MATCH_MP_TAC UNIT_FACTORIZATION_VANISH THEN
  MAP_EVERY EXISTS_TAC
   [`s1:(A->bool)->bool`; `fa':((A->complex)->complex)^2^2->complex`;
     `ffg:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
       `c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s1:(A->bool)->bool`;
     `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`; `fa1:((A->complex)->complex)^2^2->complex`;
         `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      UNIT_FACTORIZATION_ZERO) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL
   [USE_THEN "az" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_CASES_TAC `(p:A->bool) IN t` THENL
   [SUBGOAL_THEN
     `(c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p =
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers k) p))) (local_integral_set k p) complex_ring (c1
             p) (c2 p)` SUBST1_TAC THENL
     [USE_THEN "it" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:((num->A->bool)#(num->A->bool)->bool)^2^2` THEN DISCH_THEN(K
      ALL_TAC) THEN
    SPEC_TAC(`x:((num->A->bool)#(num->A->bool)->bool)^2^2`,`x:((num->A->bool)#
      (num->A->bool)->bool)^2^2`) THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_LZERO THEN
    ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP];
    SUBGOAL_THEN
      `(c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p =
        c1 p` SUBST1_TAC THENL
     [USE_THEN "ot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* When f1 does not vanish, its components are invariant under the local     *)
(* images of the level (STF_PURE_COMPONENTS), and the local convolutions of  *)
(* STF_CONV_PURE are the volumes times the new components.                   *)

let CMPL_CONV_TERM_COMPONENT = prove
 (`!(k:A ring) s U s1 f1 fa1 ff1 c1
   (c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) t
     (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p x.
     number_field k /\ cbd_level k s U /\
     cbd_pure_test_fn k (cbd_ktypes k) U s1 f1 /\
     is_unit_factorization k s1 f1 fa1 ff1 c1 /\
     ~(!gx. gx IN group_carrier(general_linear_group(adele_ring k)) ==> f1 gx =
       Cx(&0)) /\
     (!p. p IN s1 /\ ~(p IN t)
          ==> c' p = c1 p /\
              c2 p = (\x. if x IN IMAGE (local_at k p) U
                          then Cx(&1) else Cx(&0))) /\
     (!p. p IN s1 /\ p IN t
          ==> ~(p IN s) /\ c1 p IN cbd_local_spherical k p /\
              c2 p IN cbd_local_spherical k p /\
              c' p = hecke_convolution
                (general_linear_group(fraction_ring(adic_completion_ring
                  (ring_of_integers k) p))) (local_integral_set k p)
                    complex_ring (c1 p) (c2 p)) /\
     p IN s1 /\ x IN
       group_carrier(general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers k) p)))
     ==> cbd_local_convolution k p (c1 p) (c2 p) x =
         Cx(measure_value (local_haar k p) (IMAGE (local_at k p) U)) *
         c' p x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["nf"; "lv"; "pu"; "u1"; "nz"; "ot"; "it"; "ps"; "xg"]) THEN
  USE_THEN "pu" (MP_TAC o SPEC `p:A->bool` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `(p:A->bool) IN t` THENL
   [REMOVE_THEN "it" (MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
      `(c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`;
        `(c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`]
      CMPL_SPHERICAL_CONVOLUTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `p:A->bool`]
      CMPL_LEVEL_VOLUME_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  REMOVE_THEN "ot" (MP_TAC o SPEC `p:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC CMPL_LOCAL_CONVOLUTION_UNIT THEN
  EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `p:A->bool`]
    CMPL_LEVEL_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s1:(A->bool)->bool`;
    `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `fa1:((A->complex)->complex)^2^2->complex`;
        `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            `p:A->bool`]
   STF_PURE_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inv") THEN
  MAP_EVERY X_GEN_TAC [`y:((num->A->bool)#(num->A->bool)->bool)^2^2`;
    `z:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
  REMOVE_THEN "inv" (MP_TAC o SPECL
   [`y:((num->A->bool)#(num->A->bool)->bool)^2^2`; `group_id
     (general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring))
         (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
           `z:((num->A->bool)#(num->A->bool)->bool)^2^2`]) THEN
  SUBGOAL_THEN `(z:((num->A->bool)#(num->A->bool)->bool)^2^2) IN
    group_carrier(general_linear_group(fraction_ring(adic_completion_ring
      (ring_of_integers k) p)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; GROUP_MUL_LID; GROUP_MUL]);;

(* The product of the volumes over a set of primes that contains the bad set *)
(* is the product over the bad set, and it is not 0.                         *)

let CMPL_VOLUME_PRODUCT = prove
 (`!(k:A ring) s U s1.
     number_field k /\ cbd_level k s U /\ FINITE s1 /\ s SUBSET s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}))
     ==> cproduct s1 (\p. Cx(measure_value (local_haar k p) (IMAGE (local_at k
       p) U))) = cproduct s (\p. Cx(measure_value (local_haar k p) (IMAGE
         (local_at k p) U))) /\ ~(cproduct s (\p. Cx(measure_value (local_haar
           k p) (IMAGE (local_at k p) U))) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[CX_INJ] THEN
    MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
      `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`; `p:A->bool`]
      CMPL_LEVEL_VOLUME_ONE) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `FINITE (s:(A->bool)->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0; CX_INJ; NOT_EXISTS_THM] THEN
    X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> ~b`] THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPL_LEVEL_VOLUME_NONZERO THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBSET]]);;

(* The term of a product: for a constant c with the property of              *)
(* STF_CONV_PURE, r times the convolution of f1 and f2 is a pure test        *)
(* function with the archimedean factor (Cx c * the product of the volumes   *)
(* over the bad set * r) times the convolution of the factors, and the       *)
(* components c'. Proof: the function gg of CMPL_CONV_TERM_REPLACE equals r  *)
(* times the convolution: both vanish when f1 does; otherwise the scaled     *)
(* uniqueness of unit factorizations.                                        *)

let CMPL_CONV_TERM = prove
 (`!(k:A ring) c s U s1 f1 fa1 ff1 c1 f2 fa2 ff2
   (c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) t
     (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) r.
     number_field k /\
     (!s f1 fa1 ffn1 fs1 f2 fa2 ffn2 fs2.
          FINITE s /\
          (!p. p IN s
               ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
          is_unit_factorization k s f1 fa1 ffn1 fs1 /\
          is_unit_factorization k s f2 fa2 ffn2 fs2
          ==> ?ffn. is_unit_factorization k s (cbd_convolution k f1 f2)
                      (\x. Cx c * cbd_arch_convolution k fa1 fa2 x) ffn
                      (\p. cbd_local_convolution k p (fs1 p) (fs2 p))) /\
     cbd_level k s U /\ s SUBSET s1 /\
     cbd_pure_test_fn k (cbd_ktypes k) U s1 f1 /\
     is_unit_factorization k s1 f1 fa1 ff1 c1 /\
     is_unit_factorization k s1 f2 fa2 ff2 c2 /\
     fa1 IN cbd_arch_algebra k (cbd_ktypes k) /\
     (\x. (Cx c * cproduct s (\p. Cx(measure_value (local_haar k p) (IMAGE
       (local_at k p) U))) * r) * cbd_arch_convolution k fa1 fa2 x) IN
     cbd_arch_algebra k (cbd_ktypes k) /\
     (!p. p IN s1 /\ ~(p IN t)
          ==> c' p = c1 p /\
              c2 p = (\x. if x IN IMAGE (local_at k p) U
                          then Cx(&1) else Cx(&0))) /\
     (!p. p IN s1 /\ p IN t
          ==> ~(p IN s) /\ c1 p IN cbd_local_spherical k p /\
              c2 p IN cbd_local_spherical k p /\
              c' p = hecke_convolution
                (general_linear_group(fraction_ring(adic_completion_ring
                  (ring_of_integers k) p))) (local_integral_set k p)
                    complex_ring (c1 p) (c2 p))
     ==> cbd_pure_test_fn k (cbd_ktypes k) U s1
           (\gx. r * cbd_convolution k f1 f2 gx) /\
         ?ffn. is_unit_factorization k s1
                 (\gx. r * cbd_convolution k f1 f2 gx)
                 (\x. (Cx c * cproduct s (\p. Cx(measure_value (local_haar k p)
                   (IMAGE (local_at k p) U))) * r) *
                      cbd_arch_convolution k fa1 fa2 x) ffn c'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["nf"; "cv"; "lv"; "ss"; "pu"; "u1"; "u2"; "a1"; "al"; "ot"; "it"]) THEN
  USE_THEN "pu" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["fi"; "pm"; "-"; "-"; "-"; "-"]) THEN
  ABBREV_TAC
   `fa':((A->complex)->complex)^2^2->complex =
    \x. (Cx c * cproduct s (\p. Cx(measure_value (local_haar k p) (IMAGE
      (local_at k p) U))) * r) * cbd_arch_convolution k fa1 fa2 x` THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(general_linear_group(infinite_adele_ring k)) ==>
     (fa1:((A->complex)->complex)^2^2->complex) x = Cx(&0))
    ==> (!x. x IN group_carrier(general_linear_group(infinite_adele_ring k))
      ==> (fa':((A->complex)->complex)^2^2->complex) x = Cx(&0))`
  (LABEL_TAC "az") THENL
   [DISCH_TAC THEN EXPAND_TAC "fa'" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `cbd_ktypes (k:A ring)`;
      `fa1:((A->complex)->complex)^2^2->complex`;
                   `fa2:((A->complex)->complex)^2^2->complex`]
                     CMPL_ARCH_CONVOLUTION_ZERO) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN s1 /\ ~(p IN t) ==>
     (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p = c1
       p) /\
    (!p. p IN s1 /\ p IN t ==>
      (c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p =
        hecke_convolution
          (general_linear_group(fraction_ring(adic_completion_ring
            (ring_of_integers k) p))) (local_integral_set k p) complex_ring (c1
              p) (c2 p))`
  (CONJUNCTS_THEN2 (LABEL_TAC "ot'") (LABEL_TAC "it'")) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s1:(A->bool)->bool`;
    `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `fa1:((A->complex)->complex)^2^2->complex`;
        `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            `c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `t:(A->bool)->bool`;
      `c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `fa':((A->complex)->complex)^2^2->complex`]
   CMPL_CONV_TERM_REPLACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `gg:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex` (X_CHOOSE_THEN
        `ffg:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
   (CMPL_LABELS_TAC ["zg"; "ug"; "pg"]))) THEN
  SUBGOAL_THEN `(\gx. r * cbd_convolution (k:A ring) f1 f2 gx) = gg`
  SUBST1_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN EXISTS_TAC
      `ffg:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex` THEN
        ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `!gx. gx IN group_carrier(general_linear_group(adele_ring k))
    ==>
      (f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex) gx = Cx(&0)` THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
       `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2->bool`; `s1:(A->bool)->bool`;
           `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
             bool)->bool))^2^2->complex`;
               `fa1:((A->complex)->complex)^2^2->complex`;
      `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `f2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
              `c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                complex`; `t:(A->bool)->bool`;
      `c':(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `fa':((A->complex)->complex)^2^2->complex`;
          `gg:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->complex`;
              `ffg:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                complex`]
     CMPL_CONV_TERM_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  REMOVE_THEN "cv" (MP_TAC o SPECL
   [`s1:(A->bool)->bool`;
     `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex`; `fa1:((A->complex)->complex)^2^2->complex`;
         `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
           `c1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `f2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `fa2:((A->complex)->complex)^2^2->complex`;
        `ff2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `c2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`])
            THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `fft:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      (LABEL_TAC "ut")) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`;
                 `s1:(A->bool)->bool`] CMPL_VOLUME_PRODUCT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ve") (LABEL_TAC "vn")) THEN
  USE_THEN "ut" (fun ut -> USE_THEN "ug" (fun ug ->
    MP_TAC(ISPECL
     [`\p:A->bool. Cx(measure_value (local_haar (k:A ring) p)
                        (IMAGE (local_at k p)
                          (U:(((A->complex)->complex)#((A->bool)->(num->A->
                            bool)#(num->A->bool)->bool))^2^2->bool)))`;
      `cproduct (s:(A->bool)->bool)
         (\p. Cx(measure_value (local_haar (k:A ring) p)
                   (IMAGE (local_at k p)
                     (U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                       (num->A->bool)->bool))^2^2->bool)))) * (r:complex)`]
     (MATCH_MP UNIT_FACTORIZATION_SCALED (CONJ ut ug))))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN EXPAND_TAC
       "fa'" THEN
      REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`p:A->bool`;
        `x:((num->A->bool)#(num->A->bool)->bool)^2^2`] THEN STRIP_TAC THEN
      MATCH_MP_TAC CMPL_CONV_TERM_COMPONENT THEN
      MAP_EVERY EXISTS_TAC
       [`s:(A->bool)->bool`; `s1:(A->bool)->bool`;
         `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->complex`;
             `fa1:((A->complex)->complex)^2^2->complex`;
        `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
          `t:(A->bool)->bool`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[cbd_convolution] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ve" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2`) THEN
  USE_THEN "vn" MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The components of a product term at a prime p of a. ANN_LOWER_PARTNER_FIN *)
(* gives, with ONE function e for all spherical families psl and partners y  *)
(* of their tensors, the partner y * e of the tensor of psl Q * X_i Q. For   *)
(* the family of the units of the level its partner is unit * e, which is    *)
(* the component dkj i p of the second pair (LP_PARTNER_UNIQUE); so the      *)
(* tensor of (psl Q * X_j Q) * (unit Q * X_i Q) has the partner y1 * y2.     *)
(* ------------------------------------------------------------------------- *)

let CMPL_PARTNER_FIN_COMMON = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p j.
     cbd_cyclic_extension (k,l) h sg /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\ j < cbd_comp_card l (h a)
     ==> ?e. !psl y.
               (!Q. Q IN cbd_ann_primes l (h a)
                    ==> psl Q IN cbd_local_spherical l Q) /\
               cbd_local_partner (k,l) h sg p
                 (cbd_fibre_tensor (k,l) h p psl) y
               ==> cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p
                 (\Q. hecke_convolution
                   (general_linear_group(fraction_ring(adic_completion_ring
                     (ring_of_integers l) Q))) (local_integral_set l Q)
                       complex_ring (psl Q) (cbd_comp_fin l (h a) j Q)))
                     (hecke_convolution
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers k) p))) (local_integral_set k p)
                           complex_ring y e)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   ((rand o rand o snd o dest_imp o snd o strip_forall o concl)
    ANN_LOWER_PARTNER_FIN) THEN
  MAP_EVERY X_GEN_TAC
    [`psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
      `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN STRIP_TAC
        THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
        ==> (psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
          Q IN cbd_local_spherical l Q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC CMPL_FIBRE_ANN THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `sg:B->B`; `u:A->bool`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
      `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool))^2^2->bool`; `M:A->bool`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(p:A->bool) IN cbd_ann_primes k a` THEN
  REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `a:A`; `p:A->bool`;
    `j:num`;
      `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `y:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
          ANN_LOWER_PARTNER_FIN) THEN
  ASM_SIMP_TAC[]);;

(* At a prime Q above a prime of a the unit of the level is the unit of the  *)
(* spherical Hecke algebra.                                                  *)

let CMPL_UNIT_COMP_LID = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p Q i.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\ Q IN prime_fibre (k,l) h p /\
     i < cbd_comp_card l (h a)
     ==> hecke_convolution
       (general_linear_group(fraction_ring(adic_completion_ring
         (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
           (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))
           (cbd_comp_fin l (h a) i Q) =
         cbd_comp_fin l (h a) i Q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC ["cy"; "rl"; "lv"; "pr"; "pp"; "qf"; "ic"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> USE_THEN "qf" (STRIP_ASSUME_TAC o MATCH_MP th)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    PRIME_FIBRE_MEMBER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "pp" MP_TAC THEN
    SIMP_TAC[cbd_ann_primes; IN_ELIM_THM];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
    `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->bool`; `Q:B->bool`] CMPL_LEVEL_VOLUME_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC HECKE_CONVOLUTION_INDICATOR_LID THEN
  REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP; GSYM cbd_local_spherical] THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_PIECES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CMPL_FIBRE_ANN THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `sg:B->B`; `u:A->bool`; `s:(A->bool)->bool`;
     `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->bool`; `M:A->bool`; `p:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

let CMPL_PRODUCT_PARTNER_FIN = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p j i psl y1 y2.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     p IN cbd_ann_primes k a /\
     j < cbd_comp_card l (h a) /\ i < cbd_comp_card l (h a) /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))
              IN cbd_local_spherical l Q) /\
     cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring (psl
             Q) (cbd_comp_fin l (h a) j Q))) y1 /\
     cbd_local_partner (k,l) h sg p
       (cbd_fibre_tensor (k,l) h p
          (\Q x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0)))
       (\x. if x IN IMAGE (local_at k p) Uk then Cx(&1) else Cx(&0)) /\
     cbd_local_partner (k,l) h sg p
       (cbd_fibre_tensor (k,l) h p
          (\Q. hecke_convolution
            (general_linear_group(fraction_ring(adic_completion_ring
              (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                 (\x. if x IN IMAGE (local_at l Q) Ul
                      then Cx(&1) else Cx(&0))
                 (cbd_comp_fin l (h a) i Q))) y2
     ==> cbd_local_partner (k,l) h sg p
           (cbd_fibre_tensor (k,l) h p
              (\Q. hecke_convolution
                (general_linear_group(fraction_ring(adic_completion_ring
                  (ring_of_integers l) Q))) (local_integral_set l Q)
                    complex_ring
                     (hecke_convolution
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers l) Q))) (local_integral_set l Q)
                           complex_ring (psl Q) (cbd_comp_fin l (h a) j Q))
                     (hecke_convolution
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers l) Q))) (local_integral_set l Q)
                           complex_ring
                        (\x. if x IN IMAGE (local_at l Q) Ul
                             then Cx(&1) else Cx(&0))
                        (cbd_comp_fin l (h a) i Q))))
           (hecke_convolution
             (general_linear_group(fraction_ring(adic_completion_ring
               (ring_of_integers k) p))) (local_integral_set k p) complex_ring
                 y1 y2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "pr"; "pp"; "jc"; "ic"; "sp"; "su"; "p1"; "pu";
    "p2"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "fq"))) THEN
  USE_THEN "pp" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[cbd_ann_primes; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_PIECES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "xs" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`;
    `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->bool`; `p:A->bool`]
    CMPL_LEVEL_VOLUME_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `p:A->bool`; `i:num`] CMPL_PARTNER_FIN_COMMON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `e:((num->A->bool)#(num->A->bool)->bool)^2^2->complex` (LABEL_TAC "ee"))
      THEN
  USE_THEN "ee" (MP_TAC o REWRITE_RULE[] o SPECL
   [`\Q:B->bool. hecke_convolution
     (general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
       (l:B ring)) (Q:B->bool)))) (local_integral_set l Q) complex_ring
         ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex)
           Q)
                   (cbd_comp_fin l ((h:A->B) a) j Q)`;
    `y1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[cbd_local_spherical] THEN
    MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                GSYM cbd_local_spherical] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "m1")] THEN
  USE_THEN "ee" (MP_TAC o REWRITE_RULE[] o SPECL
   [`\(Q:B->bool) (x:((num->B->bool)#(num->B->bool)->bool)^2^2).
        if x IN IMAGE (local_at (l:B ring) Q) Ul then Cx(&1) else Cx(&0)`;
    `\x:((num->A->bool)#(num->A->bool)->bool)^2^2. if x IN local_integral_set
      (k:A ring) p
               then Cx(&1) else Cx(&0)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "m3")] THEN
  SUBGOAL_THEN
   `y2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex =
    hecke_convolution (general_linear_group(fraction_ring(adic_completion_ring
      (ring_of_integers k) p))) (local_integral_set k p) complex_ring (\x. if x
        IN local_integral_set k p then Cx(&1) else Cx(&0)) e`
  (LABEL_TAC "ye") THENL
   [MATCH_MP_TAC LP_PARTNER_UNIQUE THEN
    USE_THEN "p2" (fun th -> MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
      rand(rator(concl th))]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "fq" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p
      (\Q. hecke_convolution
        (general_linear_group(fraction_ring(adic_completion_ring
          (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
             (hecke_convolution
               (general_linear_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q))) (local_integral_set l Q)
                   complex_ring
                     ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->
                       bool)^2^2->complex) Q) (cbd_comp_fin l (h a) j Q))
             (hecke_convolution
               (general_linear_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q))) (local_integral_set l Q)
                   complex_ring
                (\x. if x IN IMAGE (local_at l Q) Ul
                     then Cx(&1) else Cx(&0))
                (cbd_comp_fin l (h a) i Q))) =
    cbd_fibre_tensor (k,l) h p
      (\Q. hecke_convolution
        (general_linear_group(fraction_ring(adic_completion_ring
          (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
             (hecke_convolution
               (general_linear_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q))) (local_integral_set l Q)
                   complex_ring (psl Q) (cbd_comp_fin l (h a) j Q))
             (cbd_comp_fin l (h a) i Q))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CMPL_UNIT_COMP_LID THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `sg:B->B`; `u:A->bool`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`;
      `M:A->bool`; `p:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ye" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`(general_linear_group(fraction_ring(adic_completion_ring (ring_of_integers
     (k:A ring))
       (p:A->bool))):(((num->A->bool)#(num->A->bool)->bool)^2^2)group)`;
         `local_integral_set (k:A ring) p`;
           `y1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `e:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
      HECKE_CONVOLUTION_INDICATOR_ABSORB) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                GSYM cbd_local_spherical] THEN
    USE_THEN "ye" (SUBST1_TAC o SYM) THEN
    USE_THEN "p2" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [cbd_local_partner]);
    DISCH_THEN SUBST1_TAC THEN USE_THEN "m1" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of two finite sums of continuous functions with compact   *)
(* support on GL2 of the adeles is the sum over the pairs of the             *)
(* convolutions of the terms (STF_CONVOLUTION_VSUM, twice).                  *)
(* ------------------------------------------------------------------------- *)

let CMPL_CONVOLUTION_DOUBLE_SUM = prove
 (`!(k:A ring) m
   (aj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
     bool)->bool))^2^2->complex)
       (bj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->complex).
     number_field k /\
     (!j. j < m
          ==> continuous_map (general_linear_topology (adele_ring k)
            (adele_topology k),euclidean) (aj j) /\
              (?cpt. compact_in (general_linear_topology (adele_ring k)
                (adele_topology k)) cpt /\
                     !gx. ~(gx IN cpt) ==> aj j gx = Cx(&0))) /\
     (!j. j < m
          ==> continuous_map (general_linear_topology (adele_ring k)
            (adele_topology k),euclidean) (bj j) /\
              (?cpt. compact_in (general_linear_topology (adele_ring k)
                (adele_topology k)) cpt /\
                     !gx. ~(gx IN cpt) ==> bj j gx = Cx(&0)))
     ==> cbd_convolution k (\gx. vsum {j | j < m} (\j. aj j gx))
                           (\gx. vsum {j | j < m} (\j. bj j gx)) =
         (\gx. vsum {n | n < m * m}
                 (\n. cbd_convolution k (aj (n MOD m)) (bj (n DIV m)) gx))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC ["nf"; "aa"; "bb"]) THEN
  MP_TAC(ISPECL
   [`(general_linear_topology (adele_ring (k:A ring)) (adele_topology
     k):((((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2)topology)`; `m:num`;
         `aj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2->complex`]
   CONTINUOUS_COMPACT_SUPPORT_VSUM) THEN
  ANTS_TAC THENL [USE_THEN "aa" ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`;
     `bj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex`;
    `\gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2. vsum {j | j < m} (\j.
        (aj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex) j gx)`]
   STF_CONVOLUTION_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC
     `c:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC
    `gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2` THEN
  REWRITE_TAC[GSYM VSUM_VSUM_NUMSEG_LT_DIVMOD] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`;
     `aj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex`;
         `(bj:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
           A->bool)->bool))^2^2->complex) i`]
   STF_CONVOLUTION_VSUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "bb" (fun th -> FIRST_ASSUM(ACCEPT_TAC o MATCH_MP th));
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[]]);;

(* ========================================================================= *)
(* CMP_LOWER_PRODUCT, second part: the terms of two companions; the          *)
(* product of the companions and the product of their designated partners    *)
(* match up to a nonzero constant.                                           *)
(* ========================================================================= *)

(* CMPL_CONV_TERM for the terms of companions: components xc p resp. zc p at *)
(* the primes that contain an element b (they are outside the bad set and    *)
(* the components there are spherical), components yc p resp. the units of   *)
(* the level elsewhere.                                                      *)

let CMPL_CONV_TERM_ANN = prove
 (`!(k:A ring) c s U s1 b f1 fa1 ff1
   (xc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
     (yc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) f2 fa2
       ff2
    (zc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) r.
     number_field k /\ (!s f1 fa1 ffn1 fs1 f2 fa2 ffn2 fs2. FINITE s /\ (!p. p
       IN s ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
         is_unit_factorization k s f1 fa1 ffn1 fs1 /\ is_unit_factorization k s
           f2 fa2 ffn2 fs2 ==> ?ffn. is_unit_factorization k s (cbd_convolution
             k f1 f2) (\x. Cx c * cbd_arch_convolution k fa1 fa2 x) ffn (\p.
               cbd_local_convolution k p (fs1 p) (fs2 p))) /\
     cbd_level k s U /\ s SUBSET s1 /\
     cbd_pure_test_fn k (cbd_ktypes k) U s1 f1 /\
     is_unit_factorization k s1 f1 fa1 ff1
       (\p. if b IN p then xc p else yc p) /\
     is_unit_factorization k s1 f2 fa2 ff2
       (\p. if b IN p then zc p
            else (\x. if x IN IMAGE (local_at k p) U then Cx(&1)
                      else Cx(&0))) /\
     fa1 IN cbd_arch_algebra k (cbd_ktypes k) /\
     (\x. (Cx c * cproduct s (\p. Cx(measure_value (local_haar k p) (IMAGE
       (local_at k p) U))) * r) * cbd_arch_convolution k fa1 fa2 x) IN
     cbd_arch_algebra k (cbd_ktypes k) /\
     (!p. p IN cbd_ann_primes k b
          ==> ~(p IN s) /\ xc p IN cbd_local_spherical k p /\
              zc p IN cbd_local_spherical k p)
     ==> cbd_pure_test_fn k (cbd_ktypes k) U s1
           (\gx. r * cbd_convolution k f1 f2 gx) /\
         ?ffn. is_unit_factorization k s1
                 (\gx. r * cbd_convolution k f1 f2 gx)
                 (\x. (Cx c * cproduct s (\p. Cx(measure_value (local_haar k p)
                   (IMAGE (local_at k p) U))) * r) *
                      cbd_arch_convolution k fa1 fa2 x) ffn
                 (\p. if b IN p then hecke_convolution
                   (general_linear_group(fraction_ring(adic_completion_ring
                     (ring_of_integers k) p))) (local_integral_set k p)
                       complex_ring (xc p) (zc p) else yc p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["nf"; "cv"; "lv"; "ss"; "pu"; "u1"; "u2"; "a1"; "al"; "sp"]) THEN
  USE_THEN "pu" (LABEL_TAC "pm" o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `c:real`; `s:(A->bool)->bool`;
     `U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `s1:(A->bool)->bool`;
      `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->complex`; `fa1:((A->complex)->complex)^2^2->complex`;
          `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `\p:A->bool. if (b:A) IN p then
      (xc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p else
        (yc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p`;
    `f2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`; `fa2:((A->complex)->complex)^2^2->complex`;
        `ff2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `\p:A->bool. if (b:A) IN p then
      (zc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex) p
                 else (\x. if x IN IMAGE (local_at (k:A ring) p)
                   (U:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                     (num->A->bool)->bool))^2^2->bool)
                           then Cx(&1) else Cx(&0))`;
    `{p:A->bool | (b:A) IN p}`;
    `\p:A->bool. if (b:A) IN p
                 then hecke_convolution
                   (general_linear_group(fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (p:A->bool))))
                       (local_integral_set k p) complex_ring
                         ((xc:(A->bool)->((num->A->bool)#(num->A->bool)->
                           bool)^2^2->complex) p)
                             ((zc:(A->bool)->((num->A->bool)#(num->A->bool)->
                               bool)^2^2->complex) p)
                 else
                   (yc:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
                     complex) p`;
    `r:complex`] CMPL_CONV_TERM) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "pm" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  USE_THEN "sp" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]);;

(* The components of the product terms (j,i) match at a nonzero prime p: at  *)
(* a prime of a by CMPL_PRODUCT_PARTNER_FIN (the tensor reads the primes     *)
(* above p only, and they contain h a), elsewhere the matching components of *)
(* the first pair.                                                           *)

let CMPL_PRODUCT_LOCAL_MATCHING = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p j i psl fsp y1 y2.
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     j < cbd_comp_card l (h a) /\ i < cbd_comp_card l (h a) /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0)) IN
            cbd_local_spherical l Q) /\
     (a IN p
      ==> cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
        hecke_convolution
          (general_linear_group(fraction_ring(adic_completion_ring
            (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
              (psl Q) (cbd_comp_fin l (h a) j Q))) y1 /\
          cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q x. if
            x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))) (\x. if x IN
              IMAGE (local_at k p) Uk then Cx(&1) else Cx(&0)) /\
          cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
            hecke_convolution
              (general_linear_group(fraction_ring(adic_completion_ring
                (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                  (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))
                    (cbd_comp_fin l (h a) i Q))) y2) /\
     are_matching_local (k,l) h p sg (cbd_fibre_tensor (k,l) h p psl) fsp
     ==> are_matching_local (k,l) h p sg
           (cbd_fibre_tensor (k,l) h p (\Q. if h a IN Q then hecke_convolution
             (general_linear_group(fraction_ring(adic_completion_ring
               (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                 (hecke_convolution
                   (general_linear_group(fraction_ring(adic_completion_ring
                     (ring_of_integers l) Q))) (local_integral_set l Q)
                       complex_ring (psl Q) (cbd_comp_fin l (h a) j Q))
                         (hecke_convolution
                           (general_linear_group(fraction_ring(
                             adic_completion_ring (ring_of_integers l) Q)))
                               (local_integral_set l Q) complex_ring (\x. if x
                                 IN IMAGE (local_at l Q) Ul then Cx(&1) else
                                   Cx(&0)) (cbd_comp_fin l (h a) i Q)) else psl
                                     Q))
           (if a IN p then hecke_convolution
             (general_linear_group(fraction_ring(adic_completion_ring
               (ring_of_integers k) p))) (local_integral_set k p) complex_ring
                 y1 y2 else fsp)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "pr"; "pp"; "pn"; "jc"; "ic"; "s1"; "s2"; "dp";
    "ml"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  ASM_CASES_TAC `(a:A) IN p` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p (\Q. if h a IN Q then
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
             (hecke_convolution
               (general_linear_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q))) (local_integral_set l Q)
                   complex_ring (psl Q) (cbd_comp_fin l (h a) j Q))
                     (hecke_convolution
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers l) Q))) (local_integral_set l Q)
                           complex_ring (\x. if x IN IMAGE (local_at l Q) Ul
                             then Cx(&1) else Cx(&0)) (cbd_comp_fin l (h a) i
                               Q)) else psl Q) =
      cbd_fibre_tensor (k,l) h p (\Q. hecke_convolution
        (general_linear_group(fraction_ring(adic_completion_ring
          (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
            (hecke_convolution
              (general_linear_group(fraction_ring(adic_completion_ring
                (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                  (psl Q) (cbd_comp_fin l (h a) j Q)) (hecke_convolution
                    (general_linear_group(fraction_ring(adic_completion_ring
                      (ring_of_integers l) Q))) (local_integral_set l Q)
                        complex_ring (\x. if x IN IMAGE (local_at l Q) Ul then
                          Cx(&1) else Cx(&0)) (cbd_comp_fin l (h a) i Q)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->B) a IN Q` (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `Q:B->bool`; `a:A`] PRIME_FIBRE_IMAGE_IN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "dp" (fun th -> FIRST_ASSUM
     (CMPL_LABELS_TAC ["d1"; "d2"; "d3"] o MP th)) THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes k a` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `s:(A->bool)->bool`;
        `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
            `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
      `p:A->bool`; `j:num`; `i:num`;
        `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `y1:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
            `y2:((num->A->bool)#(num->A->bool)->bool)^2^2->complex`]
     CMPL_PRODUCT_PARTNER_FIN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[cbd_local_partner]];
    SUBGOAL_THEN
     `cbd_fibre_tensor (k:A ring,l:B ring) (h:A->B) p (\Q. if h a IN Q then
       hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
             (hecke_convolution
               (general_linear_group(fraction_ring(adic_completion_ring
                 (ring_of_integers l) Q))) (local_integral_set l Q)
                   complex_ring (psl Q) (cbd_comp_fin l (h a) j Q))
                     (hecke_convolution
                       (general_linear_group(fraction_ring(adic_completion_ring
                         (ring_of_integers l) Q))) (local_integral_set l Q)
                           complex_ring (\x. if x IN IMAGE (local_at l Q) Ul
                             then Cx(&1) else Cx(&0)) (cbd_comp_fin l (h a) i
                               Q)) else psl Q) =
      cbd_fibre_tensor (k,l) h p psl`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `~((h:A->B) a IN Q)` (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `Q:B->bool`; `a:A`] PRIME_FIBRE_IMAGE_IN) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "ml" ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The product term (j,i): the convolution of the j-th term of the first     *)
(* companion with the i-th term of the companion of the level unit over l,   *)
(* and rho times the convolution of the corresponding terms over k, are pure *)
(* test functions that match (rho is tied to the constants cl, ck of the     *)
(* convolution of unit factorizations and the volumes of the levels).        *)
(* ------------------------------------------------------------------------- *)

let CMPL_PRODUCT_TERM = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a s1 cl ck rho j i
    pa1 psl fs pt1 pf1 et1 fj1 ffn1
      (d1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
    pa2 pt2 pf2 et2 fj2 ffn2
      (d2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex).
     cbd_cyclic_extension (k,l) h sg /\ real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\ cbd_arch_kind (k,l) h /\
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\ s SUBSET s1 /\
     (!s f1 fa1 ffn1 fs1 f2 fa2 ffn2 fs2. FINITE s /\ (!p. p IN s ==>
       prime_ideal (ring_of_integers l) p /\ ~(p = {ring_0 l})) /\
         is_unit_factorization l s f1 fa1 ffn1 fs1 /\ is_unit_factorization l s
           f2 fa2 ffn2 fs2 ==> ?ffn. is_unit_factorization l s (cbd_convolution
             l f1 f2) (\x. Cx cl * cbd_arch_convolution l fa1 fa2 x) ffn (\p.
               cbd_local_convolution l p (fs1 p) (fs2 p))) /\
     (!s f1 fa1 ffn1 fs1 f2 fa2 ffn2 fs2. FINITE s /\ (!p. p IN s ==>
       prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
         is_unit_factorization k s f1 fa1 ffn1 fs1 /\ is_unit_factorization k s
           f2 fa2 ffn2 fs2 ==> ?ffn. is_unit_factorization k s (cbd_convolution
             k f1 f2) (\x. Cx ck * cbd_arch_convolution k fa1 fa2 x) ffn (\p.
               cbd_local_convolution k p (fs1 p) (fs2 p))) /\
     Cx cl * cproduct (cbd_primes_above (k,l) h s) (\p. Cx(measure_value
       (local_haar l p) (IMAGE (local_at l p) Ul))) = Cx ck * cproduct s (\p.
         Cx(measure_value (local_haar k p) (IMAGE (local_at k p) Uk))) * rho /\
     j < cbd_comp_card l (h a) /\ i < cbd_comp_card l (h a) /\
     pa1 IN cbd_arch_accepted l /\ pa2 IN cbd_arch_accepted l /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> psl Q IN cbd_local_spherical l Q) /\
     (!Q. Q IN cbd_ann_primes l (h a)
          ==> (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0)) IN
            cbd_local_spherical l Q) /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q x.
            if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))) (\x. if x
              IN IMAGE (local_at k p) Uk then Cx(&1) else Cx(&0))) /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul (cbd_primes_above (k,l) h s1) pt1 /\
     is_unit_factorization l (cbd_primes_above (k,l) h s1) pt1 (cbd_comp_arch l
       (h a) j pa1) pf1
       (\Q. if h a IN Q then hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring (psl
             Q) (cbd_comp_fin l (h a) j Q) else psl Q) /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 et1 /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k)
       (cbd_comp_arch l (h a) j pa1) fj1 /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
            hecke_convolution
              (general_linear_group(fraction_ring(adic_completion_ring
                (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                  (psl Q) (cbd_comp_fin l (h a) j Q))) (d1 p)) /\
     is_unit_factorization k s1 et1 fj1 ffn1 (\p. if a IN p then d1 p else fs
       p) /\
     is_unit_factorization l (cbd_primes_above (k,l) h s1) pt2 (cbd_comp_arch l
       (h a) i pa2) pf2
       (\Q. if h a IN Q then hecke_convolution
         (general_linear_group(fraction_ring(adic_completion_ring
           (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring (\x.
             if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))
               (cbd_comp_fin l (h a) i Q) else (\x. if x IN IMAGE (local_at l
                 Q) Ul then Cx(&1) else Cx(&0))) /\
     cbd_arch_partner (k,l) h sg (cbd_ktypes k)
       (cbd_comp_arch l (h a) i pa2) fj2 /\
     (!p. p IN cbd_ann_primes k a
          ==> cbd_local_partner (k,l) h sg p (cbd_fibre_tensor (k,l) h p (\Q.
            hecke_convolution
              (general_linear_group(fraction_ring(adic_completion_ring
                (ring_of_integers l) Q))) (local_integral_set l Q) complex_ring
                  (\x. if x IN IMAGE (local_at l Q) Ul then Cx(&1) else Cx(&0))
                    (cbd_comp_fin l (h a) i Q))) (d2 p)) /\
     is_unit_factorization k s1 et2 fj2 ffn2
       (\p. if a IN p then d2 p else (\x. if x IN IMAGE (local_at k p) Uk then
         Cx(&1) else Cx(&0)))
     ==> are_matching_at (k,l) h sg s1 (cbd_convolution l pt1 pt2)
           (\gx. rho * cbd_convolution k et1 et2 gx) /\
         cbd_pure_test_fn_above (k,l) h (cbd_ktypes l) Ul s1
           (cbd_convolution l pt1 pt2) /\
         cbd_pure_test_fn k (cbd_ktypes k) Uk s1
           (\gx. rho * cbd_convolution k et1 et2 gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["cy"; "rl"; "lv"; "kd"; "pr"; "ss"; "vl"; "vk"; "rh"; "jc"; "ic"; "a1";
    "a2"; "s1"; "s2"; "up"; "ml"; "pu"; "u1"; "pe"; "ap1"; "dp1"; "k1"; "u2";
    "ap2"; "dp2"; "k2"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  USE_THEN "ss" (ASSUME_TAC o MATCH_MP
   (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CBD_PRIMES_ABOVE_MONO)) THEN
  USE_THEN "pe" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["fi"; "pm"; "-"; "-"; "-"; "-"]) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`] ANN_COMP_PIECES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf")
   (LABEL_TAC "ca" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `cbd_comp_arch (l:B ring) ((h:A->B) a) j
     (pa1:((B->complex)->complex)^2^2->complex) IN
    cbd_arch_accepted l /\
    cbd_comp_arch l (h a) i (pa2:((B->complex)->complex)^2^2->complex) IN
      cbd_arch_accepted l`
  (CONJUNCTS_THEN2 (LABEL_TAC "b1") (LABEL_TAC "b2")) THENL
   [CONJ_TAC THEN USE_THEN "ca" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
    `cbd_comp_arch (l:B ring) ((h:A->B) a) j
      (pa1:((B->complex)->complex)^2^2->complex)`;
    `cbd_comp_arch (l:B ring) ((h:A->B) a) i
      (pa2:((B->complex)->complex)^2^2->complex)`;
    `fj1:((A->complex)->complex)^2^2->complex`;
      `fj2:((A->complex)->complex)^2^2->complex`] CMPL_ARCH_CONV_PARTNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CMPL_LABELS_TAC ["v1"; "v2"; "v3"]) THEN
  USE_THEN "b1" (LABEL_TAC "g1" o CONJUNCT1 o
    REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
  USE_THEN "v1" (LABEL_TAC "g2" o CONJUNCT1 o
    REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `(\x. (Cx cl * cproduct (cbd_primes_above (k:A ring,l:B ring) (h:A->B) s)
     (\p. Cx(measure_value (local_haar l p) (IMAGE (local_at l p)
       (Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
         bool)->bool))^2^2->bool)))) * Cx(&1)) *
         cbd_arch_convolution l
           (cbd_comp_arch l ((h:A->B) a) j
             (pa1:((B->complex)->complex)^2^2->complex))
           (cbd_comp_arch l (h a) i (pa2:((B->complex)->complex)^2^2->complex))
             x) IN
    cbd_arch_algebra l (cbd_ktypes l)`
  (LABEL_TAC "g3") THENL
   [MATCH_MP_TAC CMPL_ARCH_ALGEBRA_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cl:real`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
    `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s1`;
    `(h:A->B) a`;
      `pt1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
        bool)->bool))^2^2->complex`;
    `cbd_comp_arch (l:B ring) ((h:A->B) a) j
      (pa1:((B->complex)->complex)^2^2->complex)`;
        `pf1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `\Q:B->bool. hecke_convolution
      (general_linear_group(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (Q:B->bool)))) (local_integral_set l Q)
          complex_ring
            ((psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->
              complex) Q)
                   (cbd_comp_fin l ((h:A->B) a) j Q)`;
    `psl:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
      `pt2:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
        bool)->bool))^2^2->complex`;
    `cbd_comp_arch (l:B ring) ((h:A->B) a) i
      (pa2:((B->complex)->complex)^2^2->complex)`;
        `pf2:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `\Q:B->bool. hecke_convolution
      (general_linear_group(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (Q:B->bool)))) (local_integral_set l Q)
          complex_ring
        (\x:((num->B->bool)#(num->B->bool)->bool)^2^2. if x IN IMAGE (local_at
          l Q)
            (Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool) then Cx(&1)
                   else Cx(&0))
        (cbd_comp_fin l ((h:A->B) a) i Q)`;
    `Cx(&1)`] CMPL_CONV_TERM_ANN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[cbd_ann_primes; IN_ELIM_THM] th)) THEN
    USE_THEN "s1" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "s2" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN
     `cbd_comp_fin (l:B ring) ((h:A->B) a) j Q IN cbd_local_spherical l Q /\
      cbd_comp_fin l (h a) i Q IN cbd_local_spherical l Q`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `s:(A->bool)->bool`;
         `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
           bool)->bool))^2^2->bool`;
        `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
          bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`; `Q:B->bool`]
            CMPL_PAIR_UNIT) THEN
      ASM_REWRITE_TAC[];
      CONJ_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[STF_LOCAL_INTEGRAL_SET_SUBGROUP;
                      GSYM cbd_local_spherical]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lp")
    (X_CHOOSE_THEN
      `pfc:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`
        (LABEL_TAC "lu")) o
    REWRITE_RULE[COMPLEX_MUL_LID; ETA_AX]) THEN
  SUBGOAL_THEN `(fj1:((A->complex)->complex)^2^2->complex) IN cbd_arch_algebra
    k (cbd_ktypes k)`
  (LABEL_TAC "f1") THENL
   [MATCH_MP_TAC CMPL_ARCH_PARTNER_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `h:A->B`; `sg:B->B`;
      `cbd_comp_arch (l:B ring) ((h:A->B) a) j
        (pa1:((B->complex)->complex)^2^2->complex)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (Cx ck * cproduct (s:(A->bool)->bool) (\p. Cx(measure_value
     (local_haar (k:A ring) p) (IMAGE (local_at k p)
       (Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool)))) * rho) *
         cbd_arch_convolution k (fj1:((A->complex)->complex)^2^2->complex) fj2
           x) IN
    cbd_arch_algebra k (cbd_ktypes k)`
  (LABEL_TAC "g4") THENL
   [MATCH_MP_TAC CMPL_ARCH_ALGEBRA_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ck:real`; `s:(A->bool)->bool`;
     `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`;
    `s1:(A->bool)->bool`; `a:A`;
      `et1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
        bool)->bool))^2^2->complex`;
          `fj1:((A->complex)->complex)^2^2->complex`;
            `ffn1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
              complex`;
    `d1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `fs:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `et2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`;
            `fj2:((A->complex)->complex)^2^2->complex`;
              `ffn2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                complex`;
    `d2:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `rho:complex`] CMPL_CONV_TERM_ANN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    USE_THEN "dp1" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "dp2" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `s:(A->bool)->bool`;
        `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->bool`;
            `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
              bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
      `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [cbd_local_partner]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kp")
    (X_CHOOSE_THEN
      `ffc:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
        (LABEL_TAC "ku"))) THEN
  USE_THEN "kp" (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC CMPL_MATCHING_PURE THEN
  USE_THEN "lu" (fun lu -> USE_THEN "ku" (fun ku ->
    MAP_EVERY EXISTS_TAC
     (let al = snd(strip_comb(concl lu))
      and ak = snd(strip_comb(concl ku)) in
      [el 3 al; el 4 al; el 5 al; el 3 ak; el 4 ak; el 5 ak]))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "rh" (fun th -> REWRITE_TAC[COMPLEX_MUL_RID; th]) THEN
    MATCH_MP_TAC ARE_MATCHING_ARCH_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    USE_THEN "v2" (ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [cbd_arch_partner]);
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPL_PRODUCT_LOCAL_MATCHING THEN
    MAP_EVERY EXISTS_TAC
     [`u:A->bool`; `s:(A->bool)->bool`;
       `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2->bool`; `M:A->bool`] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:A->bool) IN cbd_ann_primes k a` ASSUME_TAC THENL
     [ASM_SIMP_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* CMP_LOWER_PRODUCT. The constant: rho = (Cx cl * vl) / (Cx ck * vk), where *)
(* cl and ck are the constants of STF_CONV_PURE for l and k and vl, vk the   *)
(* products of the volumes of the local images of the levels over the bad    *)
(* sets. The products are the double sums of the products of the terms       *)
(* (CMPL_CONVOLUTION_DOUBLE_SUM), and every pair of terms is a matching pair *)
(* of pure test functions (CMPL_PRODUCT_TERM). The hypotheses on w0, n and   *)
(* the regular Iwahori functions are not used.                               *)
(* ------------------------------------------------------------------------- *)

let CMP_LOWER_PRODUCT = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul.
     cbd_cyclic_extension (k,l) h sg /\
     real_infinite_places l = {} /\
     cbd_comparison_levels (k,l) h sg u s Uk Ul /\
     cbd_arch_kind (k,l) h
     ==> ?rho. ~(rho = Cx(&0)) /\
               !M a s1 w0 (n:num)
                pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
                pa2 pf2 fa2 ff2 ph2' fe2.
                  cbd_annihilator_pair (k,l) h s Uk Ul M a /\
                  s SUBSET s1 /\
                  cbd_pure_test_fn l (cbd_ktypes l) Ul
                    (cbd_primes_above (k,l) h s1) ph1 /\
                  cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
                  cbd_lower_companion (k,l) h sg a s1
                    pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1 /\
                  (!p. p IN s1
                       ==> are_matching_local (k,l) h p sg
                             (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
                  w0 IN prime_fibre (k,l) h u /\
                  psl1 w0 = cbd_regular_iwahori l w0 n /\
                  (!Q. Q IN prime_fibre (k,l) h u /\ ~(Q = w0)
                       ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
                  fs1 u =
                  (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                        (extension_degree (k,l) h - 1)) *
                       cbd_regular_iwahori k u n x) /\
                  cbd_lower_companion (k,l) h sg a s1 pa2 pf2
                    (\Q x. if x IN IMAGE (local_at l Q) Ul
                           then Cx(&1) else Cx(&0))
                    fa2 ff2
                    (\p x. if x IN IMAGE (local_at k p) Uk
                           then Cx(&1) else Cx(&0))
                    (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
                    ph2' fe2
                  ==> cbd_matching (k,l) h sg (cbd_ktypes k) (cbd_ktypes l)
                        Uk Ul s1
                        (cbd_convolution l ph1' ph2')
                        (\g. rho * cbd_convolution k fe1 fe2 g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC ["cy"; "rl"; "lv"; "kd"]) THEN
  USE_THEN "cy" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lv" (CMPL_LABELS_TAC ["lk"; "ll"; "-"] o
    MATCH_MP CMPL_LEVELS) THEN
  USE_THEN "lk" (CMPL_LABELS_TAC ["-"; "-"; "-"; "fk"; "pk"; "-"; "-"] o
    GEN_REWRITE_RULE I [cbd_level]) THEN
  USE_THEN "ll" (CMPL_LABELS_TAC ["-"; "-"; "-"; "fl"; "pl"; "-"; "-"] o
    GEN_REWRITE_RULE I [cbd_level]) THEN
  MP_TAC(ISPEC `l:B ring` STF_CONV_PURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cl:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cpl") (LABEL_TAC "vl"))) THEN
  MP_TAC(ISPEC `k:A ring` STF_CONV_PURE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ck:real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cpk") (LABEL_TAC "vk"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s:(A->bool)->bool`]
   CMPL_VOLUME_PRODUCT) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(LABEL_TAC "nk") THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
    `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`]
   CMPL_VOLUME_PRODUCT) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(LABEL_TAC "nl") THEN
  SUBGOAL_THEN
   `?rho. ~(rho = Cx(&0)) /\
          Cx cl * cproduct (cbd_primes_above (k:A ring,l:B ring) (h:A->B) s)
            (\p. Cx(measure_value (local_haar l p) (IMAGE (local_at l p)
              (Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->
                B->bool)->bool))^2^2->bool)))) = Cx ck * cproduct
                  (s:(A->bool)->bool) (\p. Cx(measure_value (local_haar (k:A
                    ring) p) (IMAGE (local_at k p)
                      (Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))^2^2->bool)))) * rho`
  (X_CHOOSE_THEN `rho:complex`
    (CONJUNCTS_THEN2 (LABEL_TAC "rn") (LABEL_TAC "rh"))) THENL
   [EXISTS_TAC `(Cx cl * cproduct (cbd_primes_above (k:A ring,l:B ring)
     (h:A->B) s) (\p. Cx(measure_value (local_haar l p) (IMAGE (local_at l p)
       (Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
         bool)->bool))^2^2->bool))))) / (Cx ck * cproduct (s:(A->bool)->bool)
           (\p. Cx(measure_value (local_haar (k:A ring) p) (IMAGE (local_at k
             p)
               (Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
                 A->bool)->bool))^2^2->bool)))))` THEN
    SUBGOAL_THEN `~(Cx cl = Cx(&0)) /\ ~(Cx ck = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN USE_THEN "cpl" MP_TAC THEN
      USE_THEN "cpk" MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "nk" MP_TAC THEN USE_THEN "nl" MP_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `rho:complex` THEN
  CONJ_TAC THENL [USE_THEN "rn" ACCEPT_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CMPL_LABELS_TAC
   ["pr"; "ss"; "pp"; "pf"; "lc1"; "ml"; "-"; "-"; "-"; "-"; "lc2"]) THEN
  USE_THEN "pr" (STRIP_ASSUME_TAC o MATCH_MP CMPL_PAIR_ELEMENT) THEN
  USE_THEN "ss" (LABEL_TAC "sS" o MATCH_MP
   (ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CBD_PRIMES_ABOVE_MONO)) THEN
  USE_THEN "lc1" (MP_TAC o MATCH_MP CMPL_LOWER_COMPANION_DATA) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["la1"; "-"; "-"; "-"; "sp1"; "-"]) THEN
  USE_THEN "lc2" (MP_TAC o REWRITE_RULE[] o
    MATCH_MP CMPL_LOWER_COMPANION_DATA) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["la2"; "-"; "-"; "ka2"; "sp2"; "kp2"]) THEN
  USE_THEN "sp1" (LABEL_TAC "s1" o MATCH_MP (MESON[]
   `(!x:A. P x ==> Q x /\ R x) ==> (!x. P x ==> R x)`)) THEN
  USE_THEN "sp2" (LABEL_TAC "s2" o MATCH_MP (MESON[]
   `(!x:A. P x ==> Q x /\ R x) ==> (!x. P x ==> R x)`)) THEN
  USE_THEN "kp2" (LABEL_TAC "up" o MATCH_MP (MESON[]
   `(!x:A. P x ==> Q x /\ R x) ==> (!x. P x ==> R x)`)) THEN
  USE_THEN "pp" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["f1"; "p1"; "-"; "-"; "-"; "-"]) THEN
  USE_THEN "pf" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["f2"; "p2"; "-"; "-"; "-"; "-"]) THEN
  USE_THEN "la2" (LABEL_TAC "al2" o CONJUNCT1 o
    REWRITE_RULE[cbd_arch_accepted; IN_ELIM_THM]) THEN
  SUBGOAL_THEN `(fa2:((A->complex)->complex)^2^2->complex) IN cbd_arch_algebra
    k (cbd_ktypes k)`
  (LABEL_TAC "ak2") THENL
   [MATCH_MP_TAC CMPL_ARCH_PARTNER_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `h:A->B`; `sg:B->B`;
      `pa2:((B->complex)->complex)^2^2->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s`;
    `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->bool`; `cbd_primes_above (k:A ring,l:B ring) (h:A->B) s1`;
    `pa2:((B->complex)->complex)^2^2->complex`] STF_LEVEL_UNIT_PURE_EXTEND)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ul" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`;
     `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->bool`; `s1:(A->bool)->bool`;
    `fa2:((A->complex)->complex)^2^2->complex`] STF_LEVEL_UNIT_PURE_EXTEND)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "uk" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `s1:(A->bool)->bool`; `pa1:((B->complex)->complex)^2^2->complex`;
      `pf1:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
        `psl1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
          `fa1:((A->complex)->complex)^2^2->complex`;
    `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
      `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `ph1:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
          bool)->bool))^2^2->complex`;
            `f1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
              bool)->bool))^2^2->complex`;
                `ph1':(((B->complex)->complex)#((B->bool)->(num->B->bool)#
                  (num->B->bool)->bool))^2^2->complex`;
    `fe1:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`] CMP_LOWER_TERMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `pj1:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool))^2^2->complex` (X_CHOOSE_THEN
        `ej1:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN `faj1:num->((A->complex)->complex)^2^2->complex`
     (X_CHOOSE_THEN
       `dkj1:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
         complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "t1")
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`;
      `Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool`;
          `Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool`; `M:A->bool`; `a:A`;
    `s1:(A->bool)->bool`; `pa2:((B->complex)->complex)^2^2->complex`;
      `pf2:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `\(Q:B->bool) (x:((num->B->bool)#(num->B->bool)->bool)^2^2).
        if x IN IMAGE (local_at (l:B ring) Q)
          (Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
            bool)->bool))^2^2->bool) then Cx(&1)
        else Cx(&0)`;
    `fa2:((A->complex)->complex)^2^2->complex`;
      `ff2:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `\(p:A->bool) (x:((num->A->bool)#(num->A->bool)->bool)^2^2).
        if x IN IMAGE (local_at (k:A ring) p)
          (Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2->bool) then Cx(&1)
        else Cx(&0)`;
    `cbd_level_unit (l:B ring)
      (Ul:(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
        bool))^2^2->bool) (pa2:((B->complex)->complex)^2^2->complex)`;
    `cbd_level_unit (k:A ring)
      (Uk:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2->bool) (fa2:((A->complex)->complex)^2^2->complex)`;
    `ph2':(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->
      bool))^2^2->complex`;
        `fe2:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2->complex`] CMP_LOWER_TERMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `pj2:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool))^2^2->complex` (X_CHOOSE_THEN
        `ej2:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->
          A->bool)->bool))^2^2->complex`
   (X_CHOOSE_THEN `faj2:num->((A->complex)->complex)^2^2->complex`
     (X_CHOOSE_THEN
       `dkj2:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->
         complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "t2")
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))))) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `cbd_comp_card (l:B ring) ((h:A->B) a)`;
     `pj1:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
       bool)->bool))^2^2->complex`;
    `pj2:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->
      bool)->bool))^2^2->complex`] CMPL_CONVOLUTION_DOUBLE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THENL
     [USE_THEN "t1" (fun th -> FIRST_ASSUM
       (MP_TAC o CONJUNCT1 o MATCH_MP th));
      USE_THEN "t2" (fun th -> FIRST_ASSUM
       (MP_TAC o CONJUNCT1 o MATCH_MP th))] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `cbd_comp_card (l:B ring) ((h:A->B) a)`;
     `ej1:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
       bool)->bool))^2^2->complex`;
    `ej2:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
      bool)->bool))^2^2->complex`] CMPL_CONVOLUTION_DOUBLE_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THENL
     [USE_THEN "t1" (fun th -> FIRST_ASSUM
       (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o MATCH_MP th));
      USE_THEN "t2" (fun th -> FIRST_ASSUM
       (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o MATCH_MP th))] THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[cbd_matching] THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_comp_card (l:B ring) ((h:A->B) a) * cbd_comp_card l (h a)`;
    `\n. cbd_convolution (l:B ring)
           ((pj1:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#
             (num->B->bool)->bool))^2^2->complex) (n MOD cbd_comp_card l
               ((h:A->B) a)))
           ((pj2:num->(((B->complex)->complex)#((B->bool)->(num->B->bool)#
             (num->B->bool)->bool))^2^2->complex) (n DIV cbd_comp_card l (h
               a)))`;
    `\n
      (gx:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2).
        (rho:complex) *
        cbd_convolution (k:A ring)
          ((ej1:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) (n MOD cbd_comp_card (l:B
              ring) ((h:A->B) a)))
          ((ej2:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->complex) (n DIV cbd_comp_card l (h a)))
              gx`] THEN
  REWRITE_TAC[] THEN SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `ix:num` THEN DISCH_THEN(LABEL_TAC "nc") THEN
  SUBGOAL_THEN
   `ix MOD cbd_comp_card (l:B ring) ((h:A->B) a) < cbd_comp_card l (h a) /\
    ix DIV cbd_comp_card l (h a) < cbd_comp_card l (h a)`
  (CONJUNCTS_THEN2 (LABEL_TAC "jc") (LABEL_TAC "ic")) THENL
   [ASM_CASES_TAC `cbd_comp_card (l:B ring) ((h:A->B) a) = 0` THENL
     [REMOVE_THEN "nc" MP_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; LT];
      ASM_SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ]];
    ALL_TAC] THEN
  USE_THEN "t1" (fun th -> USE_THEN "jc" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["x1"; "x2"; "x3"; "x4"; "-"; "x6"; "x7"]) THEN
  USE_THEN "t2" (fun th -> USE_THEN "ic" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(CMPL_LABELS_TAC ["-"; "y2"; "-"; "y4"; "-"; "y6"; "y7"]) THEN
  USE_THEN "x2" (X_CHOOSE_THEN
    `pfa:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`
      (LABEL_TAC "x2'")) THEN
  USE_THEN "x7" (X_CHOOSE_THEN
    `ffa:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      (LABEL_TAC "x7'")) THEN
  USE_THEN "y2" (X_CHOOSE_THEN
    `pfb:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`
      (LABEL_TAC "y2'")) THEN
  USE_THEN "y7" (X_CHOOSE_THEN
    `ffb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`
      (LABEL_TAC "y7'")) THEN
  MATCH_MP_TAC CMPL_PRODUCT_TERM THEN
  MAP_EVERY EXISTS_TAC
   [`u:A->bool`; `s:(A->bool)->bool`; `M:A->bool`; `a:A`; `cl:real`;
    `ck:real`; `ix MOD cbd_comp_card (l:B ring) ((h:A->B) a)`;
    `ix DIV cbd_comp_card (l:B ring) ((h:A->B) a)`;
      `pa1:((B->complex)->complex)^2^2->complex`;
    `psl1:(B->bool)->((num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
      `fs1:(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
        `pfa:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `(faj1:num->((A->complex)->complex)^2^2->complex) (ix MOD cbd_comp_card
      (l:B ring) ((h:A->B) a))`;
    `ffa:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `(dkj1:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
      (ix MOD cbd_comp_card (l:B ring) ((h:A->B) a))`;
    `pa2:((B->complex)->complex)^2^2->complex`;
      `pfb:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2->complex`;
    `(faj2:num->((A->complex)->complex)^2^2->complex) (ix DIV cbd_comp_card
      (l:B ring) ((h:A->B) a))`;
    `ffb:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`;
    `(dkj2:num->(A->bool)->((num->A->bool)#(num->A->bool)->bool)^2^2->complex)
      (ix DIV cbd_comp_card (l:B ring) ((h:A->B) a))`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface as it was before this file.                                 *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_cmp_lower_saved_interface;;
type_invention_error := cbd_cmp_lower_saved_tie;;
