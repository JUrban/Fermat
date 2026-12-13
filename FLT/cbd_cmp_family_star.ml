(* ========================================================================= *)
(* Langlands-Tunnell, cyclic base change for GL2 by a cuspidal simple trace  *)
(* formula, the comparison of the two trace formulas: the identity (S) for   *)
(* the members of large exponent of the regular family at the Iwahori prime  *)
(* (the statement CMP_FAMILY_STAR).                                          *)
(*                                                                           *)
(* CMP_FAMILY_STAR: for a cyclic extension l/k with comparison levels there  *)
(* is a constant rho, not 0, such that, whenever the identity (S) holds with *)
(* a constant c0 for all products of annihilated test functions with         *)
(* elliptic terms only, it holds with the constant c0 * rho for the lower    *)
(* companions of the member of exponent n of the regular family at u and of  *)
(* the level units, for all n beyond a bound n0.                             *)
(*                                                                           *)
(* Route. rho is the constant of CMP_LOWER_PRODUCT. The lower companions are *)
(* finite sums of pure test functions (CMP_LOWER_TERMS); the products of     *)
(* their terms are regular at u (REG_PRODUCT, REG_PRODUCT_ABOVE with the     *)
(* exponents n and 0) and supported, off u, in ONE compact set for all n     *)
(* (REG_SUPPORT_OFF, REG_SUPPORT_CONV), so that for large n the products     *)
(* have elliptic terms only (REG_VANISH, REG_VANISH_ABOVE). The identity (S) *)
(* is applied to the upper product and to rho times the lower one: a scalar  *)
(* multiple of an annihilated test function is one (CM2B_TEST_FN_CMUL,       *)
(* CM2B_ANNIHILATED_CMUL), the convolution and the trace on a class space    *)
(* are linear in the function (CM2B_CONVOLUTION_LMUL, CM2B_CONV_TRACE_CMUL), *)
(* and the scalar leaves the sum over the classes because the traces are     *)
(* summable (STF_UNTWISTED) and the sum over the characters because they are *)
(* finitely many (ORB_FINITE_XI).                                            *)
(*                                                                           *)
(* GENERAL STATEMENTS:                                                       *)
(*   COMPACT_IN_UNIFORM_NUMSEG_LT, USUM_COMPLEX_LMUL_ON (the case of         *)
(*   USUM_COMPLEX_LMUL_EQ_ON of FLT/adelicpoissonsb.ml, which is not         *)
(*   under this file), VSUM_NUMSEG_LT_COMPLEX_NONZERO.                       *)
(* PRODUCT_MODULE_COMPLEX_CLAUSES,                                           *)
(* TRACE_ON_SUBSPACE_MODULE, TRACE_ON_MODULE_HOMOMORPHISM,                   *)
(* TRACE_ON_COMPLEX_LMUL (the trace of a subspace of functions as a module   *)
(* trace); CM2B_CONV_OP_LINEAR (conv_op of a continuous function with        *)
(* compact support is linear on continuous functions). The file of the       *)
(* tables, FLT/cbd_cmp_tables.ml, uses them.                                 *)
(*                                                                           *)
(* The file uses STF_LEVEL_UNIT_PURE_EXTEND (FLT/cbd_stf_testfn.ml);         *)
(* CMP_ANN_PRIMES_OUTSIDE, CMP_LOWER_TERMS, CMP_LOWER_PRODUCT and 13 of its  *)
(* lemmas (FLT/cbd_cmp_lower.ml); CMP_REGULAR_IWAHORI_UNIT                   *)
(* (FLT/cbd_cmp_regular.ml); ANN_LOWER_ANNIHILATED                           *)
(* (FLT/cbd_ann_lower_kernel.ml); LP_PARTNER_UNIQUE                          *)
(* (FLT/cbd_lp_unique.ml); REG_PRODUCT, REG_PRODUCT_ABOVE, REG_SUPPORT_OFF,  *)
(* REG_SUPPORT_CONV, REG_VANISH, REG_VANISH_ABOVE (FLT/cbd_reg_vanish.ml);   *)
(* LS_REGULAR_PAIR (FLT/cbd_split_corollaries.ml); LS_ABOVE                  *)
(* (FLT/cbd_split_above.ml); STF_UNTWISTED (FLT/cbd_stf_trace.ml);           *)
(* GPS_CLASS_SUBSPACE (FLT/cbd_gps_class.ml); ORB_XI_MODULUS, ORB_FINITE_XI  *)
(* (FLT/cbd_orb_characters.ml). Numeral priorities are pinned for the text   *)
(* and the interface is restored at the end; type_invention_error is on for  *)
(* the text. No name of a constant of the tree is a free variable in a       *)
(* proof.                                                                    *)
(* ========================================================================= *)

let cbd_cmp_family_star_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
(* The regular family (CMP_REGULAR_IWAHORI_UNIT) and the lower companion.    *)
type_invention_error := false;;
needs "FLT/cbd_cmp_regular.ml";;
type_invention_error := false;;
needs "FLT/cbd_cmp_lower.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
(* Convolutions of pure tensors and flats.                                   *)
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* LS_ABOVE.                                                                 *)
type_invention_error := false;;
needs "FLT/cbd_split_above.ml";;
(* LS_REGULAR_PAIR.                                                          *)
type_invention_error := false;;
needs "FLT/cbd_split_corollaries.ml";;
(* LP_PARTNER_UNIQUE.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_lp_unique.ml";;
(* REG_PRODUCT, REG_PRODUCT_ABOVE, REG_SUPPORT_OFF, REG_SUPPORT_CONV,        *)
(* REG_VANISH, REG_VANISH_ABOVE.                                             *)
type_invention_error := false;;
needs "FLT/cbd_reg_vanish.ml";;
(* ORB_XI_MODULUS, ORB_FINITE_XI.                                            *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* GPS_CLASS_SUBSPACE.                                                       *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* STF_UNTWISTED.                                                            *)
type_invention_error := false;;
needs "FLT/cbd_stf_trace.ml";;
(* ANN_LOWER_ANNIHILATED.                                                    *)
type_invention_error := false;;
needs "FLT/cbd_ann_lower_kernel.ml";;
type_invention_error := true;;

let cbd_cmp_family_star_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The free variable of a goal with a given name.                            *)

let cm2b_fv ((asl,w):goal) (name:string) : term =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cm2b_fv: no free variable "^name);;

(* CM2B_USE f th: MP_TAC of th specialized (with type instantiation, also in *)
(* its hypotheses) to the terms f v, where v name is the free variable of    *)
(* the goal with that name; CM2B_MP names th: the same for a list of names.  *)

let CM2B_USE (f:(string->term)->term list) (th:thm) : tactic =
  fun gl -> MP_TAC (ISPECL (f (cm2b_fv gl)) th) gl;;

let CM2B_MP (names:string list) (th:thm) : tactic =
  CM2B_USE (fun v -> map v names) th;;

(* The same with the instance beta-reduced (terms given for function         *)
(* variables are lambda terms).                                              *)

let CM2B_USE_BETA (f:(string->term)->term list) (th:thm) : tactic =
  fun gl -> MP_TAC (BETA_RULE (ISPECL (f (cm2b_fv gl)) th)) gl;;

(* CM2B_SPECL_MP lab names: the labelled assumption lab specialized to the   *)
(* free variables of the goal with these names, put before the goal.         *)

let CM2B_SPECL_MP (lab:string) (names:string list) : tactic =
  USE_THEN lab (fun th gl -> MP_TAC (SPECL (map (cm2b_fv gl) names) th) gl);;

let CM2B_X_CHOOSE_THEN (n:string) (ttac:thm_tactic) : thm_tactic =
  fun th ->
    X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) ttac th;;

(* GEN_TAC for the statement: none of its bound variables is the name of a   *)
(* constant of the closure, and the variable is given the name new when its  *)
(* name is old.                                                              *)

let CM2B_X_GEN_TAC (name:string) : tactic =
  fun (asl,w) ->
    let x,_ = try dest_forall w
              with Failure _ -> failwith "CM2B_X_GEN_TAC" in
    X_GEN_TAC (mk_var(name,type_of x)) (asl,w);;

(* The conjuncts of a theorem as labelled assumptions, in order; a conjunct  *)
(* whose label is "" (or that has no label) is stripped, one whose label is  *)
(* "-" is dropped.                                                           *)

let CM2B_LABELS_TAC (names:string list) : thm_tactic =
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

(* CM2B_ASM_MP lab tm: the labelled assumption lab (a universal             *)
(* implication) specialized to tm, with its antecedent discharged by an      *)
(* assumption that is the antecedent itself; the consequent is put before    *)
(* the goal. (ASM_REWRITE_TAC after MP_TAC of an instance of an assumption   *)
(* would rewrite the instance to T.)                                         *)

let CM2B_ASM_MP (lab:string) (tm:term) : tactic =
  USE_THEN lab (MP_TAC o SPEC tm) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

(* Type abbreviations for the quotations of this file (removed at its end):  *)
(* the matrices of GL2 of the adeles, of the infinite adeles, of the finite  *)
(* adeles and of a completion, over k:A ring (..k) and over l:B ring (..l).  *)

new_type_abbrev("cm2b_adk",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("cm2b_adl",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;
new_type_abbrev("cm2b_glk",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("cm2b_gll",
 `:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`);;
new_type_abbrev("cm2b_gik",`:((A->complex)->complex)^2^2`);;
new_type_abbrev("cm2b_gil",`:((B->complex)->complex)^2^2`);;
new_type_abbrev("cm2b_gfk",
 `:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`);;
new_type_abbrev("cm2b_gfl",
 `:((B->bool)->(num->B->bool)#(num->B->bool)->bool)^2^2`);;
new_type_abbrev("cm2b_gpk",`:((num->A->bool)#(num->A->bool)->bool)^2^2`);;
new_type_abbrev("cm2b_gpl",`:((num->B->bool)#(num->B->bool)->bool)^2^2`);;

(* Text abbreviations for the long statements of this file: a macro is a     *)
(* term with free variables, bound to a name; cm2b_stmt names t replaces     *)
(* every free variable of t that has the name and the type of a macro by     *)
(* the macro's term and then quantifies over the variables with the given    *)
(* names, in that order (a name that is not free is passed over). A free     *)
(* variable with the name of a macro and another type is an error. The       *)
(* result is beta-reduced (a macro may be a lambda term).                    *)

let cm2b_macros = ref ([]:(string*term) list);;

let cm2b_macro (n:string) (t:term) =
  cm2b_macros := (n,t) :: filter (fun (n',_) -> not(n' = n)) (!cm2b_macros);;

let cm2b_expand (t:term) =
  let rec once t =
    let fvs = frees t in
    let pairs = mapfilter (fun v ->
      let (n,ty) = dest_var v in
      let m = assoc n (!cm2b_macros) in
      if type_of m = ty then (m,v)
      else failwith "cm2b_expand") fvs in
    let bad = filter (fun v ->
      let (n,ty) = dest_var v in
      can (assoc n) (!cm2b_macros) &&
      not(type_of(assoc n (!cm2b_macros)) = ty)) fvs in
    if not(bad = []) then
      failwith ("cm2b_expand: wrong type for the macro " ^
                fst(dest_var(hd bad)))
    else if pairs = [] then t else once (vsubst pairs t) in
  rand(concl(TOP_DEPTH_CONV BETA_CONV (once t)));;

let cm2b_stmt (names:string list) (t:term) =
  let t' = cm2b_expand t in
  let fvs = frees t' in
  let vars = mapfilter (fun n ->
    find (fun v -> fst(dest_var v) = n) fvs) names in
  list_mk_forall(vars,t');;

(* a term with macros, for tactics *)

let cm2b_tm (t:term) = cm2b_expand t;;

(* Macros (cm2b_stmt): the groups and topologies of GL2 of the adeles of the *)
(* two fields k:A ring and l:B ring of a statement, GL2 of the infinite      *)
(* adeles and of the completion at a prime p.                                *)

cm2b_macro "GLK"
 `group_carrier(general_linear_group(adele_ring (k:A ring))):cm2b_glk->bool`;;
cm2b_macro "GLL"
 `group_carrier(general_linear_group(adele_ring (l:B ring))):cm2b_gll->bool`;;
cm2b_macro "GTOPK"
 `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
  :(cm2b_glk)topology`;;
cm2b_macro "GTOPL"
 `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
  :(cm2b_gll)topology`;;
cm2b_macro "GIK"
 `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
  :cm2b_gik->bool`;;

(* The common hypotheses of CMP_FAMILY_STAR without the measure data (HCL),  *)
(* the constant VOLU of the family at u, the components of the member of     *)
(* exponent n as functions of n (PSLF n over l, FSF n over k), the           *)
(* indicators of the local groups of the levels, the primes above s1.        *)

cm2b_macro "HCL"
 `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
  real_infinite_places l = {} /\
  cbd_comparison_levels (k,l) h sg u s Uk Ul /\
  cbd_arch_kind (k,l) h`;;
cm2b_macro "VOLU"
 `Cx(measure_value (local_haar (k:A ring) u) (cbd_iwahori k u) pow
     (extension_degree (k,l:B ring) h - 1))`;;
cm2b_macro "PSLF"
 `\(n:num) (Q:B->bool).
     if Q = w0 then cbd_regular_iwahori (l:B ring) w0 n
     else (psl1:(B->bool)->cm2b_gpl->complex) Q`;;
cm2b_macro "FSF"
 `\(n:num) (p:A->bool).
     if p = u
     then (\x. Cx(measure_value (local_haar (k:A ring) u) (cbd_iwahori k u)
                   pow (extension_degree (k,l:B ring) h - 1)) *
               cbd_regular_iwahori k u n x)
     else (fs1:(A->bool)->cm2b_gpk->complex) p`;;
cm2b_macro "INDL"
 `\(Q:B->bool) (x:cm2b_gpl).
     if x IN IMAGE (local_at (l:B ring) Q) Ul then Cx(&1) else Cx(&0)`;;
cm2b_macro "INDK"
 `\(p:A->bool) (x:cm2b_gpk).
     if x IN IMAGE (local_at (k:A ring) p) Uk then Cx(&1) else Cx(&0)`;;
cm2b_macro "SL1"
 `cbd_primes_above (k:A ring,l:B ring) h s1`;;

(* ========================================================================= *)
(* General lemmas (no prefix).                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Finitely many properties of sets that are monotone and hold for some      *)
(* compact set each hold for one compact set.                                *)
(* ------------------------------------------------------------------------- *)

let COMPACT_IN_UNIFORM_NUMSEG_LT = prove
 (`!(top:A topology) (P:num->(A->bool)->bool) m.
        (!j c c'. P j c /\ c SUBSET c' ==> P j c') /\
        (!j. j < m ==> ?c. compact_in top c /\ P j c)
        ==> ?c. compact_in top c /\ !j. j < m ==> P j c`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC
   `!j c c':A->bool. (P:num->(A->bool)->bool) j c /\ c SUBSET c'
                     ==> P j c'` THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `{}:A->bool` THEN
    REWRITE_TAC[COMPACT_IN_EMPTY; LT];
    ALL_TAC] THEN
  REWRITE_TAC[LT] THEN DISCH_THEN(LABEL_TAC "all") THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "all" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc1:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kc1"))) THEN
  REMOVE_THEN "all" (MP_TAC o SPEC `m:num`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc2:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `kc1 UNION kc2:A->bool` THEN
  ASM_SIMP_TAC[COMPACT_IN_UNION] THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check
   (fun th -> length(fst(strip_forall(concl th))) = 3)) THENL
   [EXISTS_TAC `kc2:A->bool` THEN ASM_REWRITE_TAC[SUBSET_UNION];
    EXISTS_TAC `kc1:A->bool` THEN ASM_SIMP_TAC[SUBSET_UNION]]);;

(* ------------------------------------------------------------------------- *)
(* A scalar leaves the unordered sum of a summable family (it is the second  *)
(* conjunct of USUM_COMPLEX_LMUL_EQ_ON of FLT/adelicpoissonsb.ml, a          *)
(* file that is not under this one). For a family that is not summable both  *)
(* sums are the same unspecified number.                                     *)
(* ------------------------------------------------------------------------- *)

let USUM_COMPLEX_LMUL_ON = prove
 (`!(s:A->bool) (f:A->complex) f' c.
        family_summable s f /\ (!x. x IN s ==> f' x = c * f x)
        ==> family_sum s f' = c * family_sum s f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC `\x:A. c * (f:A->complex) x` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
  MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of complex numbers that is not 0 has a term that is not 0.   *)
(* ------------------------------------------------------------------------- *)

let VSUM_NUMSEG_LT_COMPLEX_NONZERO = prove
 (`!m (t:num->complex).
        ~(vsum {j | j < m} t = Cx(&0)) ==> ?j. j < m /\ ~(t j = Cx(&0))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_VEC_0]);;

(* ========================================================================= *)
(* Traces of stable linear operators on a subspace of complex functions      *)
(* (trace_on of FLT/cuttrace.ml): the module of the subspace, a              *)
(* stable linear operator is a module homomorphism, the trace of a           *)
(* scalar multiple.                                                          *)
(* ========================================================================= *)

let PRODUCT_MODULE_COMPLEX_CLAUSES = prove
 (`group_carrier(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
     (:B->complex) /\
   group_id(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
     (\x:B. Cx(&0)) /\
   group_mul(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
     (\(u:B->complex) v x. u x + v x) /\
   group_inv(FST(product_module (:B) (\i:B. ring_module complex_ring))) =
     (\(u:B->complex) x. --(u x)) /\
   SND(product_module (:B) (\i:B. ring_module complex_ring)) =
     (\(a:complex) (u:B->complex) x. a * u x)`,
  REWRITE_TAC[product_module; PRODUCT_GROUP; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; FST; SND] THEN
  REWRITE_TAC[RESTRICTION_UNIV; CARTESIAN_PRODUCT_UNIV]);;

let TRACE_ON_SUBSPACE_MODULE = prove
 (`!W:(B->complex)->bool.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W)
     ==> module complex_ring
           (submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W) /\
         group_carrier
          (FST(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W)) =
         W /\
         group_mul
          (FST(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W)) =
         (\(u:B->complex) v x. u x + v x) /\
         SND(submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W) =
         (\(a:complex) (u:B->complex) x. a * u x)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module complex_ring (product_module (:B) (\i:B. ring_module
     complex_ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; CARRIER_SUBMODULE_GENERATED;
               MODULE_SPAN_EQ_SELF; SUBMODULE_GENERATED;
               PRODUCT_MODULE_COMPLEX_CLAUSES] THEN
  MP_TAC(ISPECL
   [`FST(product_module (:B) (\i:B. ring_module complex_ring))`;
    `complex_ring`;
    `SND(product_module (:B) (\i:B. ring_module complex_ring))`;
    `W:(B->complex)->bool`] submodule) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[subgroup_of; PRODUCT_MODULE_COMPLEX_CLAUSES; SUBSET_UNIV;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `u:B->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:B. --((u:B->complex) x)) = (\x. --Cx(&1) * u x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID];
    ASM_SIMP_TAC[]]);;

let TRACE_ON_MODULE_HOMOMORPHISM = prove
 (`!(W:(B->complex)->bool) op.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     is_stable_linear_on W op
     ==> module_homomorphism complex_ring
           (submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W,
            submodule_generated complex_ring
              (product_module (:B) (\i:B. ring_module complex_ring)) W)
           op`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_stable_linear_on] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `W:(B->complex)->bool` TRACE_ON_SUBSPACE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `M = submodule_generated complex_ring
      (product_module (:B) (\i:B. ring_module complex_ring))
      (W:(B->complex)->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
    `SND(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
    `FST(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
    `SND(M:(B->complex)group#(complex->(B->complex)->(B->complex)))`;
    `op:(B->complex)->B->complex`] MODULE_HOMOMORPHISM_ALT) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

let TRACE_ON_COMPLEX_LMUL = prove
 (`!(W:(B->complex)->bool) (op:(B->complex)->B->complex) op2 c.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     is_stable_linear_on W op /\
     (!u. u IN W ==> op2 u = (\x. c * op u x))
     ==> trace_on W op2 = c * trace_on W op`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:(B->complex)->bool`; `op:(B->complex)->B->complex`]
    TRACE_ON_MODULE_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `W:(B->complex)->bool` TRACE_ON_SUBSPACE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[trace_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `M = submodule_generated complex_ring
      (product_module (:B) (\i:B. ring_module complex_ring))
      (W:(B->complex)->bool)` THEN
  REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:(B->complex)->bool` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `module_trace complex_ring M
      (\x. SND M c ((op:(B->complex)->B->complex) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`complex_ring`;
      `M:(B->complex)group#(complex->(B->complex)->(B->complex))`;
      `op:(B->complex)->B->complex`; `c:complex`; `b:(B->complex)->bool`]
      MODULE_TRACE_SMUL) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]]);;


(* conv_op of a continuous function with compact support is additive and     *)
(* homogeneous on continuous functions (the integrands are integrable:       *)
(* HAAR_MEASURE_CONVOLUTION_INTEGRAND).                                      *)

let CM2B_CONV_OP_LINEAR = prove
 (cm2b_stmt ["k";"f";"u";"v";"c"]
  `number_field (k:A ring) /\
   continuous_map (GTOPK,euclidean) f /\
   (?cpt. compact_in GTOPK cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
   continuous_map (GTOPK,euclidean) u /\
   continuous_map (GTOPK,euclidean) v
   ==> conv_op k f (\x. u x + v x) =
       (\x. conv_op k f u x + conv_op k f v x) /\
       conv_op k f (\x. c * u x) = (\x. c * conv_op k f u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` STF_HAAR_ADELE_GL2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w x. continuous_map
            (general_linear_topology (adele_ring (k:A ring))
               (adele_topology k),euclidean) w /\
          x IN group_carrier(general_linear_group(adele_ring k))
          ==> measure_integrable
               (@m. haar_measure (general_linear_group(adele_ring k))
                      (general_linear_topology (adele_ring k)
                                               (adele_topology k)) m)
               (\y. w(group_mul (general_linear_group(adele_ring k)) x y) *
                    (f:cm2b_glk->complex) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group(adele_ring (k:A ring)):(cm2b_glk)group`;
      `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
       :(cm2b_glk)topology`;
      `(@m. haar_measure (general_linear_group(adele_ring (k:A ring)))
              (general_linear_topology (adele_ring k) (adele_topology k)) m)
       :(cm2b_glk)measure_space`;
      `f:cm2b_glk->complex`; `w:cm2b_glk->complex`; `cpt:cm2b_glk->bool`;
      `x:cm2b_glk`] HAAR_MEASURE_CONVOLUTION_INTEGRAND) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[conv_op; right_convolution; FUN_EQ_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `x:cm2b_glk` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_MUL_RZERO] THENL
   [REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_ADD]
     `!m (f:Z->real^N) h.
        measure_integrable m f /\ measure_integrable m h
        ==> measure_integral m (\x. f x + h x) =
            measure_integral m f + measure_integral m h`) THEN
    CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]]);;

(* ========================================================================= *)
(* Part 1: scalar multiples of functions on GL2 of the adeles.               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The operator, the convolution and the trace on a subspace of continuous   *)
(* functions are homogeneous in the function.                                *)
(* ------------------------------------------------------------------------- *)

let CM2B_CONV_OP_LMUL = prove
 (`!(k:A ring) (f:cm2b_glk->complex) u c.
        conv_op k (\gx. c * f gx) u = (\x. c * conv_op k f u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[conv_op; right_convolution; FUN_EQ_THM] THEN
  X_GEN_TAC `x:cm2b_glk` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  AP_TERM_TAC THEN ABS_TAC THEN CONV_TAC COMPLEX_RING);;

let CM2B_CONVOLUTION_LMUL = prove
 (`!(k:A ring) (f1:cm2b_glk->complex) f2 c.
        cbd_convolution k (\gx. c * f1 gx) f2 =
        (\gx. c * cbd_convolution k f1 f2 gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_convolution; FUN_EQ_THM] THEN
  X_GEN_TAC `x:cm2b_glk` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]);;

let CM2B_CONV_TRACE_CMUL = prove
 (cm2b_stmt ["k";"W";"f";"c"]
  `number_field (k:A ring) /\
   (\x:cm2b_glk. Cx(&0)) IN W /\
   (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
   (!a u. u IN W ==> (\x. a * u x) IN W) /\
   (!u. u IN W ==> continuous_map (GTOPK,euclidean) u) /\
   continuous_map (GTOPK,euclidean) f /\
   (?cpt. compact_in GTOPK cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
   ~(c = Cx(&0))
   ==> conv_trace_on k W (\gx. c * f gx) = c * conv_trace_on k W f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC
   ["nf";"wz";"wadd";"wmul";"wcont";"fc";"fs";"cnz"]) THEN
  REWRITE_TAC[conv_trace_on; CM2B_CONV_OP_LMUL] THEN
  SUBGOAL_THEN
   `(!u:cm2b_glk->complex.
        u IN W ==> (\x. c * conv_op (k:A ring) f u x) IN W) <=>
    (!u:cm2b_glk->complex. u IN W ==> conv_op k f u IN W)`
  SUBST1_TAC THENL
   [EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `u:cm2b_glk->complex` THEN
    DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `u:cm2b_glk->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> USE_THEN "wmul" (fun cl ->
        MP_TAC(SPEC `inv c:complex` (MATCH_MP cl th)))) THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_MUL_LID; ETA_AX];
      USE_THEN "wmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MATCH_MP_TAC TRACE_ON_COMPLEX_LMUL THEN
  ASM_REWRITE_TAC[CM2B_CONV_OP_LMUL] THEN
  REWRITE_TAC[is_stable_linear_on] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:cm2b_glk->complex`; `v:cm2b_glk->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:cm2b_glk->complex`; `u:cm2b_glk->complex`;
      `v:cm2b_glk->complex`; `Cx(&0)`] CM2B_CONV_OP_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:complex`; `u:cm2b_glk->complex`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `f:cm2b_glk->complex`; `u:cm2b_glk->complex`;
      `u:cm2b_glk->complex`; `a:complex`] CM2B_CONV_OP_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Annihilation passes to scalar multiples (the kernel of the multiple is    *)
(* the multiple of the kernel; the flat of c * f is cnj c times the flat of  *)
(* f).                                                                       *)
(* ------------------------------------------------------------------------- *)

let CM2B_ANNIHILATED_BY_CMUL = prove
 (`!(k:A ring) a (f:cm2b_glk->complex) c.
        cbd_annihilated_by k a f
        ==> cbd_annihilated_by k a (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_annihilated_by] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `bk:cm2b_glk->cm2b_glk->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "b1")
       (CONJUNCTS_THEN2 (LABEL_TAC "b2") (LABEL_TAC "b3")))))) THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `\(x:cm2b_glk) (y:cm2b_glk).
       c * (bk:cm2b_glk->cm2b_glk->complex) x y` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:cm2b_glk` THEN DISCH_TAC THEN
    CM2B_ASM_MP "b2" `x:cm2b_glk` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `cpt:cm2b_glk->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup")))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN
      ASM_REWRITE_TAC[ETA_AX];
      EXISTS_TAC `cpt:cm2b_glk->bool` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:cm2b_glk` THEN
      REWRITE_TAC[COMPLEX_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      USE_THEN "sup" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN;
                GSYM COMPLEX_SUB_LDISTRIB] THEN
    AP_TERM_TAC THEN USE_THEN "b3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let CM2B_SPECTRUM_FLAT_CMUL = prove
 (`!(k:A ring) md (f:cm2b_glk->complex) c.
        spectrum_flat k md (\gx. c * f gx) =
        (\y. cnj c * spectrum_flat k md f y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; spectrum_flat] THEN
  X_GEN_TAC `y:cm2b_glk` THEN COND_CASES_TAC THEN
  REWRITE_TAC[CNJ_MUL; COMPLEX_MUL_RZERO; COMPLEX_MUL_ASSOC]);;

let CM2B_ANNIHILATED_CMUL = prove
 (`!(k:A ring) a md (f:cm2b_glk->complex) c.
        cbd_annihilated k a md f
        ==> cbd_annihilated k a md (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_annihilated; CM2B_SPECTRUM_FLAT_CMUL] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC CM2B_ANNIHILATED_BY_CMUL THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* A scalar multiple of a (pure) test function is one: the scalar goes into  *)
(* the archimedean factor (CMPL_ARCH_TEST_FACTOR_CMUL and                    *)
(* CMPL_ARCH_ALGEBRA_CMUL).                                                  *)
(* ------------------------------------------------------------------------- *)

let CM2B_PURE_TEST_FN_CMUL = prove
 (`!(k:A ring) U s (f:cm2b_glk->complex) c.
        number_field k /\ cbd_pure_test_fn k (cbd_ktypes k) U s f
        ==> cbd_pure_test_fn k (cbd_ktypes k) U s (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CM2B_LABELS_TAC ["fin";"pr";"cont";"cs";"bi";"uf"])) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_LMUL THEN ASM_REWRITE_TAC[ETA_AX];
    REMOVE_THEN "cs" (X_CHOOSE_THEN `cpt:cm2b_glk->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cpt:cm2b_glk->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO];
    USE_THEN "bi" (ASSUME_TAC o REWRITE_RULE[is_bi_invariant_under]) THEN
    REWRITE_TAC[is_bi_invariant_under] THEN ASM_SIMP_TAC[];
    REMOVE_THEN "uf" (X_CHOOSE_THEN `fa:cm2b_gik->complex`
     (X_CHOOSE_THEN `ffn:cm2b_gfk->complex`
       (X_CHOOSE_THEN `fs:(A->bool)->cm2b_gpk->complex`
         (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
    REWRITE_TAC[is_unit_factorization] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`\x:cm2b_gik. c * (fa:cm2b_gik->complex) x`;
      `ffn:cm2b_gfk->complex`;
      `fs:(A->bool)->cm2b_gpk->complex`] THEN
    ASM_SIMP_TAC[CMPL_ARCH_TEST_FACTOR_CMUL; CMPL_ARCH_ALGEBRA_CMUL] THEN
    ASM_SIMP_TAC[COMPLEX_MUL_ASSOC]]);;

let CM2B_TEST_FN_CMUL = prove
 (`!(k:A ring) U s (f:cm2b_glk->complex) c.
        number_field k /\ cbd_test_fn k (cbd_ktypes k) U s f
        ==> cbd_test_fn k (cbd_ktypes k) U s (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_test_fn] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `fj:num->cm2b_glk->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`;
    `\(j:num) (gx:cm2b_glk). c * (fj:num->cm2b_glk->complex) j gx`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CM2B_PURE_TEST_FN_CMUL THEN ASM_SIMP_TAC[ETA_AX];
    SIMP_TAC[FUN_EQ_THM; VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Regularity at u and supports off a set of primes pass to scalar           *)
(* multiples; the support condition is monotone in the compact set.          *)
(* ------------------------------------------------------------------------- *)

let CM2B_REGULAR_AT_CMUL = prove
 (`!(k:A ring) u n (f:cm2b_glk->complex) c.
        cbd_regular_at k u n f ==> cbd_regular_at k u n (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_regular_at; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `gx:cm2b_glk` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CM2B_SUPPORT_OFF_CMUL = prove
 (`!(k:A ring) su cpt (f:cm2b_glk->complex) c.
        cbd_support_off k su cpt f
        ==> cbd_support_off k su cpt (\gx. c * f gx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_support_off; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `gx:cm2b_glk` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CM2B_SUPPORT_OFF_MONO = prove
 (`!(k:A ring) su kc1 kc2 (f:cm2b_glk->complex).
        cbd_support_off k su kc1 f /\ kc1 SUBSET kc2
        ==> cbd_support_off k su kc2 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_support_off] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "so") ASSUME_TAC) THEN
  X_GEN_TAC `gx:cm2b_glk` THEN DISCH_TAC THEN
  CM2B_ASM_MP "so" `gx:cm2b_glk` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `gy:cm2b_glk` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Regularity at u, regularity above u and supports off a set of primes pass *)
(* to finite sums (a sum that is not 0 at a point has a term that is not 0   *)
(* there).                                                                   *)
(* ------------------------------------------------------------------------- *)

let CM2B_REGULAR_AT_VSUM = prove
 (`!(k:A ring) u n m (fj:num->cm2b_glk->complex).
        (!j. j < m ==> cbd_regular_at k u n (fj j))
        ==> cbd_regular_at k u n (\gx. vsum {j | j < m} (\j. fj j gx))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_regular_at] THEN DISCH_TAC THEN
  X_GEN_TAC `gx:cm2b_glk` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o BETA_RULE o
    MATCH_MP VSUM_NUMSEG_LT_COMPLEX_NONZERO)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CM2B_REGULAR_ABOVE_VSUM = prove
 (`!(k:A ring) (l:B ring) h u w0 n m (pj:num->cm2b_gll->complex).
        w0 IN prime_fibre (k,l) h u /\
        (!j. j < m ==> cbd_regular_above (k,l) h u w0 n (pj j))
        ==> cbd_regular_above (k,l) h u w0 n
              (\gx. vsum {j | j < m} (\j. pj j gx))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_regular_above] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `gx:cm2b_gll` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o BETA_RULE o
    MATCH_MP VSUM_NUMSEG_LT_COMPLEX_NONZERO)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let CM2B_SUPPORT_OFF_VSUM = prove
 (`!(k:A ring) su cpt m (fj:num->cm2b_glk->complex).
        (!j. j < m ==> cbd_support_off k su cpt (fj j))
        ==> cbd_support_off k su cpt (\gx. vsum {j | j < m} (\j. fj j gx))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_support_off] THEN DISCH_TAC THEN
  X_GEN_TAC `gx:cm2b_glk` THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC o BETA_RULE o
             MATCH_MP VSUM_NUMSEG_LT_COMPLEX_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 2: products of two finite sums of pure tensors with elliptic terms   *)
(* only. The first factor varies in a family with fixed archimedean factors  *)
(* and fixed components off a set su of primes; the second factor is fixed.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* One compact set for the supports off su of all the products               *)
(* (REG_SUPPORT_OFF for each term, COMPACT_IN_UNIFORM_NUMSEG_LT, sums,       *)
(* REG_SUPPORT_CONV). One field; used for k and for l.                       *)
(* ------------------------------------------------------------------------- *)

let CM2B_SUPPORT_CONV_UNIFORM = prove
 (cm2b_stmt ["k";"su";"s";"m1";"m2";"rt";"ra";"rs";"zt";"za";"zs"]
  `number_field (k:A ring) /\ FINITE s /\
   (!p. p IN s
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
   su SUBSET s /\
   (!j. j < m1
        ==> ?rf. is_unit_factorization k s
                   ((rt:num->cm2b_glk->complex) j)
                   (ra j) rf (rs j)) /\
   (!i. i < m2
        ==> (!gx. ~(gx IN GLK) ==> zt i gx = Cx(&0)) /\
            ?zf. is_unit_factorization k s
                   ((zt:num->cm2b_glk->complex) i)
                   (za i) zf (zs i))
   ==> ?cpt. compact_in GTOPK cpt /\
             !fj:num->cm2b_glk->complex.
                (!j. j < m1
                     ==> (!gx. ~(gx IN GLK) ==> fj j gx = Cx(&0)) /\
                         ?ffn fs'.
                            is_unit_factorization k s (fj j) (ra j) ffn fs' /\
                            !q. q IN s /\ ~(q IN su) ==> fs' q = rs j q)
                ==> cbd_support_off k su cpt
                      (cbd_convolution k
                         (\gx. vsum {j | j < m1} (\j. fj j gx))
                         (\gx. vsum {i | i < m2} (\i. zt i gx)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC ["nf";"fin";"pr";"sub";"ref";"zer"]) THEN
  (* one compact set for the family of the first factor *)
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(cm2b_glk)topology`;
    `\(j:num) (cpt:cm2b_glk->bool).
        !(f':cm2b_glk->complex) ffn' fs'.
           (!gx. ~(gx IN group_carrier
                          (general_linear_group(adele_ring (k:A ring))))
                 ==> f' gx = Cx(&0)) /\
           is_unit_factorization k s f' (ra j) ffn' fs' /\
           (!q. q IN s /\ ~(q IN su)
                ==> fs' q = (rs:num->(A->bool)->cm2b_gpk->complex) j q)
           ==> cbd_support_off k su cpt f'`;
    `m1:num`] COMPACT_IN_UNIFORM_NUMSEG_LT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CM2B_SUPPORT_OFF_MONO THEN
      EXISTS_TAC `c:cm2b_glk->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ffn':cm2b_gfk->complex`; `fs':(A->bool)->cm2b_gpk->complex`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      CM2B_ASM_MP "ref" `j:num` THEN
      DISCH_THEN(X_CHOOSE_TAC `rf:cm2b_gfk->complex`) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `su:(A->bool)->bool`; `s:(A->bool)->bool`;
        `(rt:num->cm2b_glk->complex) j`;
        `(ra:num->cm2b_gik->complex) j`;
        `rf:cm2b_gfk->complex`;
        `(rs:num->(A->bool)->cm2b_gpk->complex) j`] REG_SUPPORT_OFF) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc1:cm2b_glk->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u1"))) THEN
  (* one compact set for the terms of the second factor *)
  MP_TAC(ISPECL
   [`general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
     :(cm2b_glk)topology`;
    `\(i:num) (cpt:cm2b_glk->bool).
        cbd_support_off (k:A ring) su cpt
          ((zt:num->cm2b_glk->complex) i)`;
    `m2:num`] COMPACT_IN_UNIFORM_NUMSEG_LT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CM2B_SUPPORT_OFF_MONO THEN
      EXISTS_TAC `c:cm2b_glk->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      CM2B_ASM_MP "zer" `i:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_TAC `zf:cm2b_gfk->complex`)) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `su:(A->bool)->bool`; `s:(A->bool)->bool`;
        `(zt:num->cm2b_glk->complex) i`;
        `(za:num->cm2b_gik->complex) i`;
        `zf:cm2b_gfk->complex`;
        `(zs:num->(A->bool)->cm2b_gpk->complex) i`] REG_SUPPORT_OFF) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:cm2b_glk->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`zf:cm2b_gfk->complex`;
        `(zs:num->(A->bool)->cm2b_gpk->complex) i`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc2:cm2b_glk->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u2"))) THEN
  (* the compact set of the convolutions *)
  MP_TAC(ISPECL
   [`k:A ring`; `su:(A->bool)->bool`; `kc1:cm2b_glk->bool`;
    `kc2:cm2b_glk->bool`] REG_SUPPORT_CONV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cpt:cm2b_glk->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cv")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `fj:num->cm2b_glk->complex` THEN DISCH_THEN(LABEL_TAC "mem") THEN
  USE_THEN "cv" MATCH_MP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC CM2B_SUPPORT_OFF_VSUM THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    CM2B_ASM_MP "mem" `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `ffn:cm2b_gfk->complex`
       (X_CHOOSE_THEN `fs':(A->bool)->cm2b_gpk->complex`
         STRIP_ASSUME_TAC))) THEN
    CM2B_ASM_MP "u1" `j:num` THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ffn:cm2b_gfk->complex`; `fs':(A->bool)->cm2b_gpk->complex`] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "u2" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The lower side: for large n the products (and their scalar multiples) of  *)
(* the sums of pure tensors with the component c * (regular Iwahori function *)
(* of exponent n) at u, by the fixed sum of pure tensors with the component  *)
(* c * (regular Iwahori function of exponent 0) at u, have elliptic terms    *)
(* only (REG_PRODUCT termwise, the bilinearity STFC_CONVOLUTION_VSUM,        *)
(* REG_VANISH).                                                              *)
(* ------------------------------------------------------------------------- *)

let CM2B_ELLIPTIC_LARGE = prove
 (cm2b_stmt ["k";"u";"s";"m1";"m2";"rt";"ra";"rs";"zt";"za";"zs"]
  `number_field (k:A ring) /\
   prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
   FINITE s /\
   (!p. p IN s
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
   u IN s /\
   (!j. j < m1
        ==> ?rf. is_unit_factorization k s
                   ((rt:num->cm2b_glk->complex) j)
                   (ra j) rf (rs j)) /\
   (!i. i < m2
        ==> continuous_map (GTOPK,euclidean) (zt i) /\
            (!gx. ~(gx IN GLK) ==> zt i gx = Cx(&0)) /\
            (?zf. is_unit_factorization k s
                    ((zt:num->cm2b_glk->complex) i)
                    (za i) zf (zs i)) /\
            (?c. ~(c = Cx(&0)) /\
                 zs i u = (\x. c * cbd_regular_iwahori k u 0 x)))
   ==> ?n0. !n (fj:num->cm2b_glk->complex).
          n0 < n /\
          (!j. j < m1
               ==> continuous_map (GTOPK,euclidean) (fj j) /\
                   (?kc. compact_in GTOPK kc /\
                         !pt. ~(pt IN kc) ==> fj j pt = Cx(&0)) /\
                   (!gx. ~(gx IN GLK) ==> fj j gx = Cx(&0)) /\
                   ?ffn fs'.
                      is_unit_factorization k s (fj j) (ra j) ffn fs' /\
                      (?c. ~(c = Cx(&0)) /\
                           fs' u = (\x. c * cbd_regular_iwahori k u n x)) /\
                      (!q. q IN s /\ ~(q = u) ==> fs' q = rs j q))
          ==> cbd_elliptic_only k
                (cbd_convolution k
                   (\gx. vsum {j | j < m1} (\j. fj j gx))
                   (\gx. vsum {i | i < m2} (\i. zt i gx))) /\
              !c. cbd_elliptic_only k
                    (\gx. c * cbd_convolution k
                               (\gx. vsum {j | j < m1} (\j. fj j gx))
                               (\gx. vsum {i | i < m2} (\i. zt i gx)) gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC
   ["nf";"up";"unz";"fin";"pr";"us";"ref";"zer"]) THEN
  CM2B_USE (fun v ->
    [v "k"; `{u:A->bool}`; v "s"; v "m1"; v "m2"; v "rt"; v "ra"; v "rs";
     v "zt"; v "za"; v "zs"]) CM2B_SUPPORT_CONV_UNIFORM THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    CM2B_ASM_MP "zer" `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cpt:cm2b_glk->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))) THEN
  CM2B_MP ["k";"u";"cpt"] REG_VANISH THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  DISCH_THEN(LABEL_TAC "van") THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `fj:num->cm2b_glk->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mem")) THEN
  (* the support off u *)
  SUBGOAL_THEN
   `cbd_support_off (k:A ring) {u} cpt
      (cbd_convolution k
         (\gx. vsum {j | j < m1} (\j. (fj:num->cm2b_glk->complex) j gx))
         (\gx. vsum {i | i < m2} (\i. (zt:num->cm2b_glk->complex) i gx)))`
  ASSUME_TAC THENL
   [USE_THEN "sup" MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    CM2B_ASM_MP "mem" `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ffn:cm2b_gfk->complex`
         (X_CHOOSE_THEN `fs':(A->bool)->cm2b_gpk->complex`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC))))))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`ffn:cm2b_gfk->complex`; `fs':(A->bool)->cm2b_gpk->complex`] THEN
    ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  (* regular at u: the double sum of the products of the terms *)
  SUBGOAL_THEN
   `cbd_regular_at (k:A ring) u n
      (cbd_convolution k
         (\gx. vsum {j | j < m1} (\j. (fj:num->cm2b_glk->complex) j gx))
         (\gx. vsum {i | i < m2} (\i. (zt:num->cm2b_glk->complex) i gx)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `cbd_convolution (k:A ring)
         (\gx. vsum {j | j < m1} (\j. (fj:num->cm2b_glk->complex) j gx))
         (\gx. vsum {i | i < m2} (\i. (zt:num->cm2b_glk->complex) i gx)) =
      (\x. vsum {j | j < m1}
            (\j. vsum {i | i < m2}
                  (\i. cbd_convolution k (fj j) (zt i) x)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cm2b_glk` THEN
      MATCH_MP_TAC STFC_CONVOLUTION_VSUM THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
       [CM2B_ASM_MP "mem" `j:num` THEN
        DISCH_THEN(fun th ->
          REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]);
        CM2B_ASM_MP "zer" `j:num` THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CM2B_REGULAR_AT_VSUM THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CM2B_REGULAR_AT_VSUM THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    CM2B_ASM_MP "mem" `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `ffn:cm2b_gfk->complex`
         (X_CHOOSE_THEN `fs':(A->bool)->cm2b_gpk->complex`
           (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))))) THEN
    CM2B_ASM_MP "zer" `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `zf:cm2b_gfk->complex`) ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `u:A->bool`; `n:num`; `0`; `s:(A->bool)->bool`;
      `(fj:num->cm2b_glk->complex) j`; `(ra:num->cm2b_gik->complex) j`;
      `ffn:cm2b_gfk->complex`; `fs':(A->bool)->cm2b_gpk->complex`;
      `(zt:num->cm2b_glk->complex) i`; `(za:num->cm2b_gik->complex) i`;
      `zf:cm2b_gfk->complex`;
      `(zs:num->(A->bool)->cm2b_gpk->complex) i`] REG_PRODUCT) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(n0:num) < n` THEN ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:complex` THEN USE_THEN "van" MATCH_MP_TAC THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CM2B_REGULAR_AT_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CM2B_SUPPORT_OFF_CMUL THEN ASM_REWRITE_TAC[ETA_AX]]]);;

(* ------------------------------------------------------------------------- *)
(* The upper side: for large n the products of the sums of pure tensors over *)
(* l with the component c * (regular Iwahori function of exponent n) at w0   *)
(* and c * (the Iwahori unit) at the other primes above u, by the fixed sum  *)
(* of pure tensors with the Iwahori units above u, have twisted elliptic     *)
(* terms only (REG_PRODUCT_ABOVE termwise, STFC_CONVOLUTION_VSUM,            *)
(* CM2B_SUPPORT_CONV_UNIFORM over l with su = the fibre of u,                *)
(* REG_VANISH_ABOVE).                                                        *)
(* ------------------------------------------------------------------------- *)

let CM2B_TWISTED_ELLIPTIC_LARGE = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"w0";"s";"m1";"m2";"rt";"ra";"rs";
             "zt";"za";"zs"]
  `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
   prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
   prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
   FINITE s /\ u IN s /\
   (!p. p IN s
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
   w0 IN prime_fibre (k,l) h u /\
   FINITE (cbd_primes_above (k,l) h s) /\
   (!Q. Q IN cbd_primes_above (k,l) h s
        ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
   (!j. j < m1
        ==> ?rf. is_unit_factorization l (cbd_primes_above (k,l) h s)
                   ((rt:num->cm2b_gll->complex) j) (ra j) rf (rs j)) /\
   (!i. i < m2
        ==> continuous_map (GTOPL,euclidean) (zt i) /\
            (!gx. ~(gx IN GLL) ==> zt i gx = Cx(&0)) /\
            (?zf. is_unit_factorization l (cbd_primes_above (k,l) h s)
                    ((zt:num->cm2b_gll->complex) i) (za i) zf (zs i)) /\
            (!Q. Q IN prime_fibre (k,l) h u
                 ==> ?c. ~(c = Cx(&0)) /\
                         zs i Q = (\x. c * cbd_regular_iwahori l Q 0 x)))
   ==> ?n0. !n (pj:num->cm2b_gll->complex).
          n0 < n /\
          (!j. j < m1
               ==> continuous_map (GTOPL,euclidean) (pj j) /\
                   (?kc. compact_in GTOPL kc /\
                         !pt. ~(pt IN kc) ==> pj j pt = Cx(&0)) /\
                   (!gx. ~(gx IN GLL) ==> pj j gx = Cx(&0)) /\
                   ?pfn ps'.
                      is_unit_factorization l (cbd_primes_above (k,l) h s)
                        (pj j) (ra j) pfn ps' /\
                      (?c. ~(c = Cx(&0)) /\
                           ps' w0 =
                           (\x. c * cbd_regular_iwahori l w0 n x)) /\
                      (!Q. Q IN prime_fibre (k,l) h u /\ ~(Q = w0)
                           ==> ?c. ~(c = Cx(&0)) /\
                                   ps' Q =
                                   (\x. c * cbd_regular_iwahori l Q 0 x)) /\
                      (!Q. Q IN cbd_primes_above (k,l) h s /\
                           ~(Q IN prime_fibre (k,l) h u)
                           ==> ps' Q = rs j Q))
          ==> cbd_twisted_elliptic_only (k,l) h sg
                (cbd_convolution l
                   (\gx. vsum {j | j < m1} (\j. pj j gx))
                   (\gx. vsum {i | i < m2} (\i. zt i gx)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC
   ["cyc";"up";"unz";"fsz";"fin";"us";"prs";"w0";"finl";"prl";"ref";"zer"])
  THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  SUBGOAL_THEN
   `prime_fibre (k:A ring,l:B ring) h u SUBSET cbd_primes_above (k,l) h s`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; CBD_PRIMES_ABOVE_MEMBER] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN EXISTS_TAC `u:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CM2B_USE (fun v ->
    [v "l"; `prime_fibre (k:A ring,l:B ring) h u`;
     `cbd_primes_above (k:A ring,l:B ring) h s`; v "m1"; v "m2";
     v "rt"; v "ra"; v "rs"; v "zt"; v "za"; v "zs"])
    CM2B_SUPPORT_CONV_UNIFORM THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    CM2B_ASM_MP "zer" `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cpt:cm2b_gll->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sup"))) THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"w0";"cpt"] REG_VANISH_ABOVE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  DISCH_THEN(LABEL_TAC "van") THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `pj:num->cm2b_gll->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mem")) THEN
  USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(* regular above u: the double sum of the products of the terms *)
    SUBGOAL_THEN
     `cbd_convolution (l:B ring)
         (\gx. vsum {j | j < m1} (\j. (pj:num->cm2b_gll->complex) j gx))
         (\gx. vsum {i | i < m2} (\i. (zt:num->cm2b_gll->complex) i gx)) =
      (\x. vsum {j | j < m1}
            (\j. vsum {i | i < m2}
                  (\i. cbd_convolution l (pj j) (zt i) x)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cm2b_gll` THEN
      MATCH_MP_TAC STFC_CONVOLUTION_VSUM THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
       [CM2B_ASM_MP "mem" `j:num` THEN
        DISCH_THEN(fun th ->
          REWRITE_TAC[CONJUNCT1 th; CONJUNCT1(CONJUNCT2 th)]);
        CM2B_ASM_MP "zer" `j:num` THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC CM2B_REGULAR_ABOVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CM2B_REGULAR_ABOVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    CM2B_ASM_MP "mem" `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (X_CHOOSE_THEN `pfn:cm2b_gfl->complex`
         (X_CHOOSE_THEN `ps':(B->bool)->cm2b_gpl->complex`
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))))))) THEN
    CM2B_ASM_MP "zer" `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `zf:cm2b_gfl->complex`)
       (LABEL_TAC "zc")))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
      `w0:B->bool`; `n:num`; `0`; `s:(A->bool)->bool`;
      `(pj:num->cm2b_gll->complex) j`; `(ra:num->cm2b_gil->complex) j`;
      `pfn:cm2b_gfl->complex`; `ps':(B->bool)->cm2b_gpl->complex`;
      `(zt:num->cm2b_gll->complex) i`; `(za:num->cm2b_gil->complex) i`;
      `zf:cm2b_gfl->complex`;
      `(zs:num->(B->bool)->cm2b_gpl->complex) i`] REG_PRODUCT_ABOVE) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "zc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      USE_THEN "zc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* the support off the fibre of u *)
    USE_THEN "sup" MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    CM2B_ASM_MP "mem" `j:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `pfn:cm2b_gfl->complex`
         (X_CHOOSE_THEN `ps':(B->bool)->cm2b_gpl->complex`
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
             (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)))))))) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`pfn:cm2b_gfl->complex`; `ps':(B->bool)->cm2b_gpl->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Part 3: the data of CMP_FAMILY_STAR.                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* What the common hypotheses and the two pure functions of the first pair   *)
(* give: the fields, the levels, the prime u, the sets of primes, and that   *)
(* the constant of the family at u is not 0 (CMPL_LEVEL_VOLUME_NONZERO).     *)
(* ------------------------------------------------------------------------- *)

let CM2B_SETUP = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"s1";"ph1";"f1"]
  `HCL /\ s SUBSET s1 /\
   cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul SL1 ph1 /\
   cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f1
   ==> number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
       cbd_level k s Uk /\ cbd_level l (cbd_primes_above (k,l) h s) Ul /\
       u IN s /\ u IN s1 /\
       prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
       prime_fibre (k,l) h u HAS_SIZE extension_degree (k,l) h /\
       cbd_iwahori_at k u Uk /\
       (!w. w IN prime_fibre (k,l) h u ==> cbd_iwahori_at l w Ul) /\
       FINITE s1 /\
       (!p. p IN s1
            ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
       FINITE SL1 /\
       (!Q. Q IN SL1
            ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})) /\
       prime_fibre (k,l) h u SUBSET SL1 /\
       cbd_primes_above (k,l) h s SUBSET SL1 /\
       ~(VOLU = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CM2B_LABELS_TAC ["cyc";"rinf";"lev";"kind"])
   (CM2B_LABELS_TAC ["ss";"p1l";"p1k"])) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  USE_THEN "lev" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_comparison_levels]) THEN
  USE_THEN "p1k" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "pr1") (K ALL_TAC))) THEN
  USE_THEN "p1l" (MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "prl") (K ALL_TAC))) THEN
  SUBGOAL_THEN `(u:A->bool) IN s1` ASSUME_TAC THENL
   [USE_THEN "ss" (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CM2B_ASM_MP "pr1" `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_fibre (k:A ring,l:B ring) h u SUBSET cbd_primes_above (k,l) h s1`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; CBD_PRIMES_ABOVE_MEMBER] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN EXISTS_TAC `u:A->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_primes_above (k:A ring,l:B ring) h s SUBSET
    cbd_primes_above (k,l) h s1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CBD_PRIMES_ABOVE_MONO THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `Uk:cm2b_glk->bool`; `u:A->bool`]
   CMPL_LEVEL_VOLUME_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [cbd_iwahori_at]) THEN
  REWRITE_TAC[CX_INJ; REAL_POW_EQ_0] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level units of the second pair are pure test functions over s1 and    *)
(* over the primes above s1 (STF_LEVEL_UNIT_PURE_EXTEND; the factor pa2 is   *)
(* accepted, so in the algebra of l, and its designated partner fa2 is in    *)
(* the algebra of k: CMPL_ARCH_PARTNER_ALGEBRA).                             *)
(* ------------------------------------------------------------------------- *)

let CM2B_LEVEL_UNITS = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"a";"s1";"ph1";"f1";
             "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2"]
  `HCL /\ s SUBSET s1 /\
   cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul SL1 ph1 /\
   cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f1 /\
   cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL fa2 ff2 INDK
     (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2
   ==> cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 (cbd_level_unit l Ul pa2) /\
       cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (cbd_level_unit k Uk fa2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcl")
   (CM2B_LABELS_TAC ["ss";"p1l";"p1k";"lc2"])) THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"s1";"ph1";"f1"]
    CM2B_SETUP THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hcl" (CM2B_LABELS_TAC ["cyc";"rinf";"lev";"kind"]) THEN
  USE_THEN "lc2" (STRIP_ASSUME_TAC o MATCH_MP CMPL_LOWER_COMPANION_DATA) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `cbd_primes_above (k:A ring,l:B ring) h s`;
      `Ul:cm2b_gll->bool`; `cbd_primes_above (k:A ring,l:B ring) h s1`;
      `pa2:cm2b_gil->complex`] STF_LEVEL_UNIT_PURE_EXTEND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `(pa2:cm2b_gil->complex) IN cbd_arch_accepted (l:B ring)` THEN
      REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
      SIMP_TAC[]];
    MP_TAC(ISPECL
     [`k:A ring`; `s:(A->bool)->bool`; `Uk:cm2b_glk->bool`;
      `s1:(A->bool)->bool`; `fa2:cm2b_gik->complex`]
     STF_LEVEL_UNIT_PURE_EXTEND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      CM2B_MP ["k";"l";"h";"sg";"pa2";"fa2"] CMPL_ARCH_PARTNER_ALGEBRA THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Primes above two different nonzero primes are different                   *)
(* (PRIME_FIBRE_MEMBER: a prime above p contracts to p); a prime of the bad  *)
(* set does not contain a (CMP_ANN_PRIMES_OUTSIDE); the indicator of the     *)
(* local group of a level that is Iwahori at u is the regular Iwahori        *)
(* function of exponent 0 (CMP_REGULAR_IWAHORI_UNIT).                        *)
(* ------------------------------------------------------------------------- *)

let CM2B_FIBRE_NE = prove
 (`!(k:A ring) (l:B ring) h p u Q w0.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
        ~(p = u) /\
        Q IN prime_fibre (k,l) h p /\ w0 IN prime_fibre (k,l) h u
        ==> ~(Q = w0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `w0:B->bool`]
   PRIME_FIBRE_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `u:A->bool`; `w0:B->bool`]
   PRIME_FIBRE_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let CM2B_ANN_NOT_BAD = prove
 (`!(k:A ring) (l:B ring) h sg u s Uk Ul M a p.
        cbd_cyclic_extension (k,l) h sg /\
        cbd_comparison_levels (k,l) h sg u s Uk Ul /\
        cbd_annihilator_pair (k,l) h s Uk Ul M a /\
        prime_ideal (ring_of_integers k) p /\ p IN s
        ==> ~(a IN p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`; `Uk:cm2b_glk->bool`; `Ul:cm2b_gll->bool`;
    `M:A->bool`; `a:A`; `p:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]);;

let CM2B_IWAHORI_UNIT_COMPONENT = prove
 (`!(k:A ring) u U.
        number_field k /\ prime_ideal (ring_of_integers k) u /\
        ~(u = {ring_0 k}) /\ cbd_iwahori_at k u U
        ==> (\x. if x IN IMAGE (local_at k u) U then Cx(&1) else Cx(&0)) =
            (\x. Cx(&1) * cbd_regular_iwahori k u 0 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_iwahori_at] THEN STRIP_TAC THEN
  CM2B_MP ["k";"u"] CMP_REGULAR_IWAHORI_UNIT THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

(* The facts of CM2B_SETUP as assumptions of a goal about k l h sg u s Uk Ul *)
(* s1 ph1 f1 whose assumptions hold its hypotheses; the clauses on the       *)
(* primes of s1, of the primes above s1 and on the Iwahori groups above u    *)
(* also get the labels pr1, prl, iwl.                                        *)

let CM2B_SETUP_TAC : tactic =
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"s1";"ph1";"f1"]
    CM2B_SETUP THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC th THEN
      LABEL_TAC "iwl" (el 11 (CONJUNCTS th)) THEN
      LABEL_TAC "pr1" (el 13 (CONJUNCTS th)) THEN
      LABEL_TAC "prl" (el 15 (CONJUNCTS th)))];;

(* ------------------------------------------------------------------------- *)
(* The components of the member of exponent n match at every prime of s1: at *)
(* u by LS_REGULAR_PAIR, elsewhere by the hypothesis on the first pair (the  *)
(* fibre tensor reads its family on the fibre only: CBD_FIBRE_TENSOR_EQ).    *)
(* ------------------------------------------------------------------------- *)

let CM2B_MEMBER_MATCHING = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"s1";"ph1";"f1";"psl1";
             "fs1";"w0";"n"]
  `HCL /\ s SUBSET s1 /\
   cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul SL1 ph1 /\
   cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f1 /\
   (!p. p IN s1
        ==> are_matching_local (k,l) h p sg
              (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
   (!Q. Q IN prime_fibre (k,l) h u ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
   w0 IN prime_fibre (k,l) h u
   ==> !p. p IN s1
           ==> are_matching_local (k,l) h p sg
                 (cbd_fibre_tensor (k,l) h p (PSLF (n:num)))
                 (FSF n p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcl")
   (CM2B_LABELS_TAC ["ss";"p1l";"p1k";"m1";"iw";"w0"])) THEN
  CM2B_SETUP_TAC THEN
  USE_THEN "hcl" (CM2B_LABELS_TAC ["cyc";"rinf";"lev";"kind"]) THEN
  X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `p:A->bool = u` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    CM2B_MP ["k";"l";"h";"sg";"u";"w0";"n"] LS_REGULAR_PAIR THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "iw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[] THEN CM2B_ASM_MP "m1" `p:A->bool` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(Q:B->bool = w0)` (fun th -> REWRITE_TAC[th]) THEN
    CM2B_ASM_MP "pr1" `p:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CM2B_FIBRE_NE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `u:A->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* At a prime q of a other than u the designated partners of the terms of    *)
(* the member and of the first pair agree: the two fibre tensors are equal   *)
(* (no prime above q is w0: CM2B_FIBRE_NE) and the partner is unique         *)
(* (LP_PARTNER_UNIQUE; no ramification above q: CMP_ANN_PRIMES_OUTSIDE).     *)
(* ------------------------------------------------------------------------- *)

let CM2B_PARTNER_FIN_EQ = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"q";"psl1";"w0";
             "n";"xf";"y";"y'"]
  `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
   cbd_comparison_levels (k,l) h sg u s Uk Ul /\
   cbd_annihilator_pair (k,l) h s Uk Ul M a /\
   prime_ideal (ring_of_integers k) u /\ ~(u = {ring_0 k}) /\
   w0 IN prime_fibre (k,l) h u /\
   prime_ideal (ring_of_integers k) q /\ a IN q /\ ~(q = u) /\
   cbd_local_partner (k,l) h sg q
     (cbd_fibre_tensor (k,l) h q
        (\Q. hecke_convolution
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
               (local_integral_set l Q) complex_ring (PSLF (n:num) Q)
               (xf Q))) y /\
   cbd_local_partner (k,l) h sg q
     (cbd_fibre_tensor (k,l) h q
        (\Q. hecke_convolution
               (general_linear_group
                 (fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
               (local_integral_set l Q) complex_ring (psl1 Q) (xf Q))) y'
   ==> y = y'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC
   ["cyc";"lev";"ap";"up";"unz";"w0";"qp";"aq";"qu";"pn";"pr"]) THEN
  USE_THEN "cyc" (STRIP_ASSUME_TAC o MATCH_MP CMPL_CYCLIC_FIELDS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`;
    `s:(A->bool)->bool`; `Uk:cm2b_glk->bool`; `Ul:cm2b_gll->bool`;
    `M:A->bool`; `a:A`; `q:A->bool`] CMP_ANN_PRIMES_OUTSIDE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ram"))) THEN
  SUBGOAL_THEN (cm2b_tm
   `cbd_fibre_tensor (k:A ring,l:B ring) h q
      (\Q. hecke_convolution
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
             (local_integral_set l Q) complex_ring (PSLF (n:num) Q)
             ((xf:(B->bool)->cm2b_gpl->complex) Q)) =
    cbd_fibre_tensor (k,l) h q
      (\Q. hecke_convolution
             (general_linear_group
               (fraction_ring(adic_completion_ring (ring_of_integers l) Q)))
             (local_integral_set l Q) complex_ring (psl1 Q) (xf Q))`)
  (fun th -> USE_THEN "pn" (LABEL_TAC "pm" o REWRITE_RULE[th])) THENL
   [MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(Q:B->bool = w0)` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC CM2B_FIBRE_NE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `q:A->bool`; `u:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "pr" (fun th ->
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `q:A->bool`;
      rand(rator(concl th));
      `y:cm2b_gpk->complex`; `y':cm2b_gpk->complex`]
     LP_PARTNER_UNIQUE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    CM2B_ASM_MP "ram" `Q:B->bool` THEN SIMP_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A pure test function is continuous, vanishes off a compact set and off    *)
(* GL2 of the adeles (the definition; CBD_PURE_TEST_FN_ZERO_OFF).            *)
(* ------------------------------------------------------------------------- *)

let CM2B_PURE_FACTS = prove
 (cm2b_stmt ["k";"chis";"U";"s";"f"]
  `cbd_pure_test_fn (k:A ring) chis U s f
   ==> continuous_map (GTOPK,euclidean) f /\
       (?kc. compact_in GTOPK kc /\ !pt. ~(pt IN kc) ==> f pt = Cx(&0)) /\
       (!gx. ~(gx IN GLK) ==> f gx = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_pure_test_fn]) THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  X_GEN_TAC `gx:cm2b_glk` THEN DISCH_TAC THEN
  CM2B_MP ["k";"chis";"U";"s";"f";"gx"] CBD_PURE_TEST_FN_ZERO_OFF THEN
  ASM_REWRITE_TAC[]);;

(* The facts of CM2B_PURE_FACTS for a theorem cbd_pure_test_fn k chis U s f  *)
(* (by ISPECL: the lemma is used over k and over l). The archimedean factors *)
(* and the components of the terms of a companion as functions of the index: *)
(* th is the first clause of the conclusion of CMP_LOWER_TERMS (for all j    *)
(* below the number of terms, a conjunction), and its conjunct i says that   *)
(* some finite factor makes a unit factorization of the term j.              *)

let cm2b_pure_facts (th:thm) : thm =
  let tm = concl th in
  let f = rand tm in
  let s = rand(rator tm) in
  let u = rand(rator(rator tm)) in
  let chis = rand(rator(rator(rator tm))) in
  let k = rand(rator(rator(rator(rator tm)))) in
  MP (ISPECL [k;chis;u;s;f] CM2B_PURE_FACTS) th;;

let cm2b_term_data (th:thm) (i:int) : term * term =
  let j,bod = dest_forall(concl th) in
  let c = el i (conjuncts(rand bod)) in
  let uf = snd(dest_exists c) in
  mk_abs(j,rand(rator(rator uf))),mk_abs(j,rand uf);;

(* ------------------------------------------------------------------------- *)
(* The lower side of CMP_FAMILY_STAR: beyond a bound n0 the product of the   *)
(* lower companion of the member of exponent n with that of the level units  *)
(* has elliptic terms only, and so has every scalar multiple of it. The      *)
(* terms of the companions are those of CMP_LOWER_TERMS; the terms of the    *)
(* member have the archimedean factors of the terms of the first pair        *)
(* (CBD_ARCH_PARTNER_UNIQUE) and their components off u                      *)
(* (CM2B_PARTNER_FIN_EQ at the primes of a), the component VOLU * (regular   *)
(* Iwahori function of exponent n) at u; the terms of the second companion   *)
(* have the Iwahori unit at u (a is not in u).                               *)
(* ------------------------------------------------------------------------- *)

let CM2B_LOWER_LARGE = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
             "pa1";"pf1";"psl1";"fa1";"ff1";"fs1";"ph1";"f1";"ph1'";"fe1";
             "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2";"w0"]
  `HCL /\
   cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 ph1 /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
   cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
     ph1 f1 ph1' fe1 /\
   cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL fa2 ff2 INDK
     (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2 /\
   w0 IN prime_fibre (k,l) h u
   ==> ?n0. !(n:num) phn pfn fn ffn phn' fen.
          n0 < n /\
          cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 phn /\
          cbd_pure_test_fn k (cbd_ktypes k) Uk s1 fn /\
          cbd_lower_companion (k,l) h sg a s1 pa1 pfn (PSLF n) fa1 ffn
            (FSF n) phn fn phn' fen
          ==> cbd_elliptic_only k (cbd_convolution k fen fe2) /\
              !c. cbd_elliptic_only k
                    (\gx. c * cbd_convolution k fen fe2 gx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcl")
   (CM2B_LABELS_TAC ["ap";"ss";"p1l";"p1k";"lc1";"lc2";"w0"])) THEN
  CM2B_SETUP_TAC THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"a";"s1";"ph1";"f1";
           "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2"] CM2B_LEVEL_UNITS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hcl" (CM2B_LABELS_TAC ["cyc";"rinf";"lev";"kind"]) THEN
  SUBGOAL_THEN `~((a:A) IN u)` ASSUME_TAC THENL
   [CM2B_USE (fun v ->
      [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
       v "a"; v "u"]) CM2B_ANN_NOT_BAD THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the terms of the companion of the first pair *)
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
           "pa1";"pf1";"psl1";"fa1";"ff1";"fs1";"ph1";"f1";"ph1'";"fe1"]
    CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pj1" (CM2B_X_CHOOSE_THEN "ej1"
   (CM2B_X_CHOOSE_THEN "faj1" (CM2B_X_CHOOSE_THEN "dkj1"
     (CONJUNCTS_THEN2 (LABEL_TAC "t1") (K ALL_TAC)))))) THEN
  (* the terms of the companion of the level units *)
  CM2B_USE_BETA (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa2"; v "pf2";
     cm2b_tm `INDL:(B->bool)->cm2b_gpl->complex`;
     v "fa2"; v "ff2";
     cm2b_tm `INDK:(A->bool)->cm2b_gpk->complex`;
     `cbd_level_unit (l:B ring) Ul pa2`;
     `cbd_level_unit (k:A ring) Uk fa2`;
     v "ph2'"; v "fe2"]) CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pj2" (CM2B_X_CHOOSE_THEN "ej2"
   (CM2B_X_CHOOSE_THEN "faj2" (CM2B_X_CHOOSE_THEN "dkj2"
     (CONJUNCTS_THEN2 (LABEL_TAC "t2")
       (CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC)))))) THEN
  (* the bound *)
  CM2B_USE_BETA (fun v ->
    [v "k"; v "u"; v "s1";
     `cbd_comp_card (l:B ring) ((h:A->B) a)`;
     `cbd_comp_card (l:B ring) ((h:A->B) a)`;
     v "ej1"; v "faj1";
     `\(j:num) (p:A->bool).
         if (a:A) IN p
         then (dkj1:num->(A->bool)->cm2b_gpk->complex) j p
         else (fs1:(A->bool)->cm2b_gpk->complex) p`;
     v "ej2"; v "faj2";
     cm2b_tm
      `\(i:num) (p:A->bool).
          if (a:A) IN p
          then (dkj2:num->(A->bool)->cm2b_gpk->complex) i p
          else (INDK:(A->bool)->cm2b_gpk->complex) p`])
    CM2B_ELLIPTIC_LARGE THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CM2B_ASM_MP "t1" `j:num` THEN
      DISCH_THEN(ACCEPT_TAC o last o CONJUNCTS);
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CM2B_ASM_MP "t2" `i:num` THEN
      DISCH_THEN(fun th ->
        STRIP_ASSUME_TAC(cm2b_pure_facts (el 2 (CONJUNCTS th))) THEN
        ASSUME_TAC(last(CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      MATCH_MP_TAC CM2B_IWAHORI_UNIT_COMPONENT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  DISCH_THEN(LABEL_TAC "ek") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC ["nn";"pnl";"pnk";"lcn"]) THEN
  (* the terms of the companion of the member *)
  CM2B_USE_BETA (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa1"; v "pfn";
     cm2b_tm `(PSLF:num->(B->bool)->cm2b_gpl->complex) n`;
     v "fa1"; v "ffn";
     cm2b_tm `(FSF:num->(A->bool)->cm2b_gpk->complex) n`;
     v "phn"; v "fn"; v "phn'"; v "fen"]) CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pjn" (CM2B_X_CHOOSE_THEN "ejn"
   (CM2B_X_CHOOSE_THEN "fajn" (CM2B_X_CHOOSE_THEN "dkjn"
     (CONJUNCTS_THEN2 (LABEL_TAC "tn")
       (CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC)))))) THEN
  USE_THEN "ek" (MP_TAC o SPECL [`n:num`; `ejn:num->cm2b_glk->complex`]) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  CM2B_ASM_MP "tn" `j:num` THEN CM2B_ASM_MP "t1" `j:num` THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun thn ->
    let c1 = CONJUNCTS th1 and cn = CONJUNCTS thn in
    REWRITE_TAC[cm2b_pure_facts (el 2 cn)] THEN
    X_CHOOSE_THEN `ffm:cm2b_gfk->complex` (LABEL_TAC "ufn")
     (REWRITE_RULE[MATCH_MP CBD_ARCH_PARTNER_UNIQUE
        (CONJ (el 3 cn) (el 3 c1))] (el 6 cn)) THEN
    LABEL_TAC "dn" (el 5 cn) THEN LABEL_TAC "d1" (el 5 c1))) THEN
  USE_THEN "ufn" (fun th ->
    MAP_EVERY EXISTS_TAC [`ffm:cm2b_gfk->complex`; rand(concl th)]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC (cm2b_tm `VOLU:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CM2B_ASM_MP "pr1" `q:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:A->bool) IN cbd_ann_primes (k:A ring) a` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM]; ALL_TAC] THEN
  CM2B_ASM_MP "dn" `q:A->bool` THEN CM2B_ASM_MP "d1" `q:A->bool` THEN
  DISCH_TAC THEN DISCH_TAC THEN
  CM2B_USE (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "q"; v "psl1"; v "w0"; v "n";
     `cbd_comp_fin (l:B ring) ((h:A->B) a) j`;
     `(dkjn:num->(A->bool)->cm2b_gpk->complex) j q`;
     `(dkj1:num->(A->bool)->cm2b_gpk->complex) j q`])
    CM2B_PARTNER_FIN_EQ THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The upper side of CMP_FAMILY_STAR: beyond a bound n0 the product of the   *)
(* companion of the member of exponent n with that of the level units has    *)
(* twisted elliptic terms only. The terms of the companions are those of     *)
(* CMP_LOWER_TERMS (the same archimedean factors for the member and for the  *)
(* first pair); h a lies in no prime above u (CMPL_PAIR_UNIT), so the        *)
(* components above u are those of the pure functions: the regular Iwahori   *)
(* function of exponent n at w0, the Iwahori units at the other primes above *)
(* u and, for the level units, at all of them                                *)
(* (CM2B_IWAHORI_UNIT_COMPONENT over l).                                     *)
(* ------------------------------------------------------------------------- *)

let CM2B_UPPER_LARGE = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
             "pa1";"pf1";"psl1";"fa1";"ff1";"fs1";"ph1";"f1";"ph1'";"fe1";
             "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2";"w0"]
  `HCL /\
   cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 ph1 /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
   cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
     ph1 f1 ph1' fe1 /\
   (!Q. Q IN prime_fibre (k,l) h u ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
   cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL fa2 ff2 INDK
     (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2 /\
   w0 IN prime_fibre (k,l) h u
   ==> ?n0. !(n:num) phn pfn fn ffn phn' fen.
          n0 < n /\
          cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 phn /\
          cbd_pure_test_fn k (cbd_ktypes k) Uk s1 fn /\
          cbd_lower_companion (k,l) h sg a s1 pa1 pfn (PSLF n) fa1 ffn
            (FSF n) phn fn phn' fen
          ==> cbd_twisted_elliptic_only (k,l) h sg
                (cbd_convolution l phn' ph2')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hcl")
   (CM2B_LABELS_TAC ["ap";"ss";"p1l";"p1k";"lc1";"iw";"lc2";"w0"])) THEN
  CM2B_SETUP_TAC THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"a";"s1";"ph1";"f1";
           "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2"] CM2B_LEVEL_UNITS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "hcl" (CM2B_LABELS_TAC ["cyc";"rinf";"lev";"kind"]) THEN
  (* h a lies in no prime above u *)
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h u ==> ~((h:A->B) a IN Q)`
  (LABEL_TAC "hau") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    CM2B_USE (fun v ->
      [v "k"; v "l"; v "h"; v "s"; v "Uk"; v "Ul"; v "M"; v "a"; v "Q"])
      CMPL_PAIR_UNIT THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[CBD_PRIMES_ABOVE_MEMBER] THEN
      EXISTS_TAC `u:A->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  CM2B_ASM_MP "hau" `w0:B->bool` THEN DISCH_TAC THEN
  (* the terms of the companion of the first pair *)
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
           "pa1";"pf1";"psl1";"fa1";"ff1";"fs1";"ph1";"f1";"ph1'";"fe1"]
    CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pj1" (CM2B_X_CHOOSE_THEN "ej1"
   (CM2B_X_CHOOSE_THEN "faj1" (CM2B_X_CHOOSE_THEN "dkj1"
     (CONJUNCTS_THEN2 (LABEL_TAC "t1") (K ALL_TAC)))))) THEN
  (* the terms of the companion of the level units *)
  CM2B_USE_BETA (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa2"; v "pf2";
     cm2b_tm `INDL:(B->bool)->cm2b_gpl->complex`;
     v "fa2"; v "ff2";
     cm2b_tm `INDK:(A->bool)->cm2b_gpk->complex`;
     `cbd_level_unit (l:B ring) Ul pa2`;
     `cbd_level_unit (k:A ring) Uk fa2`;
     v "ph2'"; v "fe2"]) CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pj2" (CM2B_X_CHOOSE_THEN "ej2"
   (CM2B_X_CHOOSE_THEN "faj2" (CM2B_X_CHOOSE_THEN "dkj2"
     (CONJUNCTS_THEN2 (LABEL_TAC "t2")
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC))))))) THEN
  (* the bound *)
  USE_THEN "t1" (fun t1 -> USE_THEN "t2" (fun t2 ->
    let ra,rs = cm2b_term_data t1 1 and za,zs = cm2b_term_data t2 1 in
    CM2B_USE_BETA (fun v ->
      [v "k"; v "l"; v "h"; v "sg"; v "u"; v "w0"; v "s1";
       `cbd_comp_card (l:B ring) ((h:A->B) a)`;
       `cbd_comp_card (l:B ring) ((h:A->B) a)`;
       v "pj1"; ra; rs; v "pj2"; za; zs])
      CM2B_TWISTED_ELLIPTIC_LARGE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CM2B_ASM_MP "t1" `j:num` THEN
      DISCH_THEN(ACCEPT_TAC o el 1 o CONJUNCTS);
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CM2B_ASM_MP "t2" `i:num` THEN
      DISCH_THEN(fun th ->
        STRIP_ASSUME_TAC(cm2b_pure_facts (el 0 (CONJUNCTS th))) THEN
        ASSUME_TAC(el 1 (CONJUNCTS th))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      CM2B_ASM_MP "hau" `Q:B->bool` THEN DISCH_TAC THEN
      CM2B_ASM_MP "iwl" `Q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(Q:B->bool) IN cbd_primes_above (k:A ring,l:B ring) h s1`
      ASSUME_TAC THENL
       [REWRITE_TAC[CBD_PRIMES_ABOVE_MEMBER] THEN EXISTS_TAC `u:A->bool` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CM2B_ASM_MP "prl" `Q:B->bool` THEN STRIP_TAC THEN
      EXISTS_TAC `Cx(&1)` THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      CM2B_MP ["l";"Q";"Ul"] CM2B_IWAHORI_UNIT_COMPONENT THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n0:num` THEN
  DISCH_THEN(LABEL_TAC "el") THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC ["nn";"pnl";"pnk";"lcn"]) THEN
  (* the terms of the companion of the member *)
  CM2B_USE_BETA (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa1"; v "pfn";
     cm2b_tm `(PSLF:num->(B->bool)->cm2b_gpl->complex) n`;
     v "fa1"; v "ffn";
     cm2b_tm `(FSF:num->(A->bool)->cm2b_gpk->complex) n`;
     v "phn"; v "fn"; v "phn'"; v "fen"]) CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pjn" (CM2B_X_CHOOSE_THEN "ejn"
   (CM2B_X_CHOOSE_THEN "fajn" (CM2B_X_CHOOSE_THEN "dkjn"
     (CONJUNCTS_THEN2 (LABEL_TAC "tn")
       (CONJUNCTS_THEN2 SUBST_ALL_TAC (K ALL_TAC))))))) THEN
  USE_THEN "el" (MP_TAC o SPECL [`n:num`; `pjn:num->cm2b_gll->complex`]) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  CM2B_ASM_MP "tn" `j:num` THEN
  DISCH_THEN(fun thn ->
    let cn = CONJUNCTS thn in
    REWRITE_TAC[cm2b_pure_facts (el 0 cn)] THEN
    X_CHOOSE_THEN `pfm:cm2b_gfl->complex` (LABEL_TAC "ufn") (el 1 cn)) THEN
  USE_THEN "ufn" (fun th ->
    MAP_EVERY EXISTS_TAC [`pfm:cm2b_gfl->complex`; rand(concl th)]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `Cx(&1)` THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX];
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    CM2B_ASM_MP "hau" `Q:B->bool` THEN DISCH_TAC THEN
    CM2B_ASM_MP "iw" `Q:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `Cx(&1)` THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_MUL_LID; ETA_AX];
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q:B->bool = w0)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(w0 IN prime_fibre (k:A ring,l:B ring) h u)` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A lower companion and its designated partner are test functions: finite   *)
(* sums of the pure terms of CMP_LOWER_TERMS.                                *)
(* ------------------------------------------------------------------------- *)

let CM2B_COMPANION_TEST_FN = prove
 (cm2b_stmt ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
             "pa";"pf";"psl";"fa";"ffk";"fs";"ph";"f";"ph'";"fek"]
  `HCL /\
   cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 ph /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
   cbd_lower_companion (k,l) h sg a s1 pa pf psl fa ffk fs ph f ph' fek
   ==> cbd_test_fn l (cbd_ktypes l) Ul SL1 ph' /\
       cbd_test_fn k (cbd_ktypes k) Uk s1 fek`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
           "pa";"pf";"psl";"fa";"ffk";"fs";"ph";"f";"ph'";"fek"]
    CMP_LOWER_TERMS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CM2B_X_CHOOSE_THEN "pj" (CM2B_X_CHOOSE_THEN "ej"
   (CM2B_X_CHOOSE_THEN "faj" (CM2B_X_CHOOSE_THEN "dkj"
     (CONJUNCTS_THEN2 (LABEL_TAC "t")
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)))))) THEN
  REWRITE_TAC[cbd_test_fn] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`cbd_comp_card (l:B ring) ((h:A->B) a)`;
      `pj:num->cm2b_gll->complex`];
    MAP_EVERY EXISTS_TAC
     [`cbd_comp_card (l:B ring) ((h:A->B) a)`;
      `ej:num->cm2b_glk->complex`]] THEN
  REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  CM2B_ASM_MP "t" `j:num` THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* On a class space the trace of the operator of a scalar multiple of a      *)
(* continuous function with compact support is the multiple of the trace: a  *)
(* class space is a subspace (GPS_CLASS_SUBSPACE) of continuous functions    *)
(* (STF_CLASS_SPACE_MEMBER).                                                 *)
(* ------------------------------------------------------------------------- *)

let CM2B_CLASS_TRACE_CMUL = prove
 (cm2b_stmt ["k";"s0";"xc";"lev";"s";"W";"f";"c"]
  `number_field (k:A ring) /\ hecke_character k xc /\ cbd_level k s lev /\
   continuous_map (GTOPK,euclidean) f /\
   (?cpt. compact_in GTOPK cpt /\ !pt. ~(pt IN cpt) ==> f pt = Cx(&0)) /\
   ~(c = Cx(&0)) /\
   W IN cbd_classes k s0 xc lev s (cbd_ktypes k)
   ==> conv_trace_on k W (\gx. c * f gx) = c * conv_trace_on k W f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC ["nf";"hx";"lv";"fc";"fs";"cnz";"wc"]) THEN
  USE_THEN "wc" (MP_TAC o REWRITE_RULE[cbd_classes; IN_ELIM_THM]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY CM2B_X_GEN_TAC ["ev";"chi";"cht"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC CM2B_CONV_TRACE_CMUL THEN ASM_REWRITE_TAC[] THEN
  CM2B_USE (fun v ->
    [v "k"; v "s0"; v "xc"; v "s"; v "lev";
     mk_pair(v "ev",mk_pair(v "chi",v "cht"))]) GPS_CLASS_SUBSPACE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `v:cm2b_glk->complex` THEN
  DISCH_THEN(MP_TAC o MATCH_MP STF_CLASS_SPACE_MEMBER) THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Part 4: CMP_FAMILY_STAR.                                                  *)
(* rho is the constant of CMP_LOWER_PRODUCT. For n beyond the bounds of      *)
(* CM2B_LOWER_LARGE and CM2B_UPPER_LARGE the identity (S) applies to the     *)
(* product of the upper companions and to rho times the product of the lower *)
(* ones: these are annihilated test functions (CM2B_COMPANION_TEST_FN,       *)
(* ANN_LOWER_ANNIHILATED, LS_ABOVE, the scalar lemmas), they match           *)
(* (CMP_LOWER_PRODUCT with CM2B_MEMBER_MATCHING) and have elliptic terms     *)
(* only. The scalar then leaves the sum over the classes of each character   *)
(* (STF_UNTWISTED gives the summability of the traces, ORB_XI_MODULUS the    *)
(* modulus of the character, CM2B_CLASS_TRACE_CMUL the scalar on each        *)
(* trace, USUM_COMPLEX_LMUL_ON the sum) and the finite sum over the          *)
(* characters (ORB_FINITE_XI).                                               *)
(* ========================================================================= *)

let CMP_FAMILY_STAR = prove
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
     ==> ?rho. ~(rho = Cx(&0)) /\
               !c0. (!s1 a a' ph1 ph2 f1 f2.
        s SUBSET s1 /\
        cbd_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph1 /\
        cbd_test_fn_above (k,l) h (cbd_ktypes l) Ul s1 ph2 /\
        cbd_test_fn k (cbd_ktypes k) Uk s1 f1 /\
        cbd_test_fn k (cbd_ktypes k) Uk s1 f2 /\
        cbd_annihilated l a md ph1 /\ cbd_annihilated l a md ph2 /\
        cbd_annihilated k a' md f1 /\ cbd_annihilated k a' md f2 /\
        cbd_matching (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) Uk Ul
          s1 (cbd_convolution l ph1 ph2) (cbd_convolution k f1 f2) /\
        cbd_twisted_elliptic_only (k,l) h sg
          (cbd_convolution l ph1 ph2) /\
        cbd_elliptic_only k (cbd_convolution k f1 f2)
        ==> family_sum (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
          (cbd_ktypes l))
              (\W. twisted_conv_trace_on l (group_inv (galois_group (k,l)
                  h) sg) W
                     (cbd_convolution l ph1 ph2)) =
            c0 * vsum (cbd_norm_characters (k,l) h xil)
                  (\xi. family_sum (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                          (\W. conv_trace_on k W
                                 (cbd_convolution k f1 f2))))
                    ==> !M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
                         pa2 pf2 fa2 ff2 ph2' fe2 w0.
     cbd_annihilator_pair (k,l) h s Uk Ul M a /\
     s SUBSET s1 /\
     cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) ph1 /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f1 /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pf1 psl1 fa1 ff1 fs1
       ph1 f1 ph1' fe1 /\
     (!p. p IN s1
          ==> are_matching_local (k,l) h p sg
                (cbd_fibre_tensor (k,l) h p psl1) (fs1 p)) /\
     (!Q. Q IN prime_fibre (k,l) h u
          ==> psl1 Q = cbd_regular_iwahori l Q 0) /\
     fs1 u = (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u 0 x) /\
     cbd_lower_companion (k,l) h sg a s1 pa2 pf2
       (\Q x. if x IN IMAGE (local_at l Q) Ul
              then Cx(&1) else Cx(&0))
       fa2 ff2
       (\p x. if x IN IMAGE (local_at k p) Uk
              then Cx(&1) else Cx(&0))
       (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
       ph2' fe2 /\
     w0 IN prime_fibre (k,l) h u
     ==> ?n0. !(n:num) phn pfn fn ffn phn' fen.
           n0 < n /\
           cbd_pure_test_fn l (cbd_ktypes l) Ul
       (cbd_primes_above (k,l) h s1) phn /\
     cbd_pure_test_fn k (cbd_ktypes k) Uk s1 fn /\
     cbd_lower_companion (k,l) h sg a s1 pa1 pfn (\Q. if Q = w0 then
         cbd_regular_iwahori l w0 n else psl1 Q)
       fa1 ffn (\p. if p = u
            then (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u)
                pow
                        (extension_degree (k,l) h - 1)) *
                            cbd_regular_iwahori k u n x)
            else fs1 p) phn fn phn' fen
           ==> family_sum
               (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
          (cbd_ktypes l))
                 (\W. twisted_conv_trace_on l (group_inv (galois_group
                     (k,l) h) sg) W
                        (cbd_convolution l phn' ph2')) =
               c0 * rho *
               vsum (cbd_norm_characters (k,l) h xil)
                 (\xi. family_sum (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                         (\W. conv_trace_on k W
                                (cbd_convolution k fen fe2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC
   ["cyc";"mdk";"mdl";"hx";"hm";"xinv";"rinf";"lev";"kind"]) THEN
  (* rho: the constant of CMP_LOWER_PRODUCT *)
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul"] CMP_LOWER_PRODUCT THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rho:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prod"))) THEN
  EXISTS_TAC `rho:complex` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `c0:complex` THEN DISCH_THEN(LABEL_TAC "sb") THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC
   ["ap";"ss";"p1l";"p1k";"lc1";"m1";"iw";"fu";"lc2";"w0"]) THEN
  (* the bound n0 *)
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
           "pa1";"pf1";"psl1";"fa1";"ff1";"fs1";"ph1";"f1";"ph1'";"fe1";
           "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2";"w0"] CM2B_LOWER_LARGE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nk:num` (LABEL_TAC "ek")) THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";
           "pa1";"pf1";"psl1";"fa1";"ff1";"fs1";"ph1";"f1";"ph1'";"fe1";
           "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2";"w0"] CM2B_UPPER_LARGE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nl:num` (LABEL_TAC "el")) THEN
  EXISTS_TAC `nk + nl:num` THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CM2B_LABELS_TAC ["nn";"pnl";"pnk";"lcn"]) THEN
  SUBGOAL_THEN `(nk:num) < n /\ nl < n` STRIP_ASSUME_TAC THENL
   [USE_THEN "nn" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  (* elliptic terms only on both sides *)
  CM2B_SPECL_MP "ek" ["n";"phn";"pfn";"fn";"ffn";"phn'";"fen"] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eo1") (LABEL_TAC "eoc")) THEN
  CM2B_SPECL_MP "el" ["n";"phn";"pfn";"fn";"ffn";"phn'";"fen"] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "teo") THEN
  (* the four companions: test functions, annihilated *)
  CM2B_SETUP_TAC THEN
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"a";"s1";"ph1";"f1";
           "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2"] CM2B_LEVEL_UNITS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CM2B_USE (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa1"; v "pfn";
     cm2b_tm `(PSLF:num->(B->bool)->cm2b_gpl->complex) n`;
     v "fa1"; v "ffn";
     cm2b_tm `(FSF:num->(A->bool)->cm2b_gpk->complex) n`;
     v "phn"; v "fn"; v "phn'"; v "fen"]) CM2B_COMPANION_TEST_FN THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CM2B_USE (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa2"; v "pf2";
     cm2b_tm `INDL:(B->bool)->cm2b_gpl->complex`;
     v "fa2"; v "ff2";
     cm2b_tm `INDK:(A->bool)->cm2b_gpk->complex`;
     `cbd_level_unit (l:B ring) Ul pa2`;
     `cbd_level_unit (k:A ring) Uk fa2`;
     v "ph2'"; v "fe2"]) CM2B_COMPANION_TEST_FN THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CM2B_USE (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa1"; v "pfn";
     cm2b_tm `(PSLF:num->(B->bool)->cm2b_gpl->complex) n`;
     v "fa1"; v "ffn";
     cm2b_tm `(FSF:num->(A->bool)->cm2b_gpk->complex) n`;
     v "phn"; v "fn"; v "phn'"; v "fen"; v "md"]) ANN_LOWER_ANNIHILATED THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CM2B_USE (fun v ->
    [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk"; v "Ul"; v "M";
     v "a"; v "s1"; v "pa2"; v "pf2";
     cm2b_tm `INDL:(B->bool)->cm2b_gpl->complex`;
     v "fa2"; v "ff2";
     cm2b_tm `INDK:(A->bool)->cm2b_gpk->complex`;
     `cbd_level_unit (l:B ring) Ul pa2`;
     `cbd_level_unit (k:A ring) Uk fa2`;
     v "ph2'"; v "fe2"; v "md"]) ANN_LOWER_ANNIHILATED THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CM2B_MP ["k";"l";"h";"sg";"Ul";"s";"s1";"phn'"] LS_ABOVE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  CM2B_MP ["k";"l";"h";"sg";"Ul";"s";"s1";"ph2'"] LS_ABOVE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the products match up to rho *)
  CM2B_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"s1";"ph1";"f1";"psl1";
           "fs1";"w0";"n"] CM2B_MEMBER_MATCHING THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mn")] THEN
  USE_THEN "prod" (fun th gl ->
    let v = cm2b_fv gl in
    MP_TAC (BETA_RULE (SPECL
     [v "M"; v "a"; v "s1"; v "w0"; v "n"; v "pa1"; v "pfn";
      cm2b_tm `(PSLF:num->(B->bool)->cm2b_gpl->complex) n`;
      v "fa1"; v "ffn";
      cm2b_tm `(FSF:num->(A->bool)->cm2b_gpk->complex) n`;
      v "phn"; v "fn"; v "phn'"; v "fen";
      v "pa2"; v "pf2"; v "fa2"; v "ff2"; v "ph2'"; v "fe2"] th)) gl) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "iw" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "mt")] THEN
  (* the product of the lower companions is a test function *)
  SUBGOAL_THEN
   `cbd_test_fn (k:A ring) (cbd_ktypes k) Uk s1 (cbd_convolution k fen fe2)`
  (CONJUNCTS_THEN ASSUME_TAC o MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT) THENL
   [MATCH_MP_TAC STF_CONVOLUTION_TEST_FN THEN
    EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the identity (S) for the upper product and rho times the lower one *)
  USE_THEN "sb" (fun th gl ->
    let v = cm2b_fv gl in
    MP_TAC (SPECL
     [v "s1"; `(h:A->B) a`;
      `ring_pow (k:A ring) a (extension_degree (k,l:B ring) h)`;
      v "phn'"; v "ph2'";
      `\gx:cm2b_glk. rho * (fen:cm2b_glk->complex) gx`;
      v "fe2"] th) gl) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CM2B_CONVOLUTION_LMUL] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CM2B_TEST_FN_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      MATCH_MP_TAC CM2B_ANNIHILATED_CMUL THEN ASM_REWRITE_TAC[ETA_AX]];
    DISCH_THEN SUBST1_TAC] THEN
  (* the scalar rho leaves the sums *)
  REWRITE_TAC[CM2B_CONVOLUTION_LMUL] THEN AP_TERM_TAC THEN
  CM2B_MP ["k";"l";"h";"sg";"xil"] ORB_FINITE_XI THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "fx")] THEN
  USE_THEN "fx" (fun fth ->
    CONV_TAC(RAND_CONV(REWR_CONV
      (GSYM(MATCH_MP VSUM_COMPLEX_LMUL fth))))) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `xc:cm2b_adk->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[cbd_norm_characters; IN_ELIM_THM]) THEN
  CM2B_MP ["k";"l";"h";"sg";"xil";"md";"xc"] ORB_XI_MODULUS THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC USUM_COMPLEX_LMUL_ON THEN CONJ_TAC THENL
   [CM2B_USE (fun v ->
      [v "k"; v "alphak"; v "betak"; v "s0k"; v "nuzk"; v "omegak";
       v "xc"; v "md"; v "Uk"; v "s"; v "s1";
       `ring_pow (k:A ring) a (extension_degree (k,l:B ring) h)`;
       v "fen"; v "fe2"]) STF_UNTWISTED THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `W:(cm2b_glk->complex)->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CM2B_CLASS_TRACE_CMUL THEN
    MAP_EVERY EXISTS_TAC
     [`s0k:cm2b_glk->bool`; `xc:cm2b_adk->complex`; `Uk:cm2b_glk->bool`;
      `s:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* flag are restored.                                                        *)
(* ------------------------------------------------------------------------- *)

List.iter remove_type_abbrev
 ["cm2b_adk"; "cm2b_adl"; "cm2b_glk"; "cm2b_gll"; "cm2b_gik"; "cm2b_gil";
  "cm2b_gfk"; "cm2b_gfl"; "cm2b_gpk"; "cm2b_gpl"];;

the_interface := cbd_cmp_family_star_saved_interface;;
type_invention_error := cbd_cmp_family_star_saved_tie;;
