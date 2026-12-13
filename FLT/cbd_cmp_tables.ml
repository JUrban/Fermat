(* ========================================================================= *)
(* Langlands-Tunnell: the separation of tables (CMP_SEP_TABLES).             *)
(*                                                                           *)
(* From the identity of the separation in n (the conclusion of CMP_SEP_N,    *)
(* here a hypothesis) for all pure pairs with a lower companion, the class   *)
(* identity for one table tbl over l: the twisted trace of ph on the class   *)
(* space of tbl is a constant times the sum of the traces of f on the        *)
(* classes over k whose tables lift to tbl.                                  *)
(*                                                                           *)
(* Method:                                                                   *)
(* the pure pair is changed at finitely many primes outside the bad set (a   *)
(* Hecke operator above, its designated partner below) and at infinity       *)
(* (convolution with accepted factors and with their flats above, with the   *)
(* designated partners below); on every class the changed functions act as   *)
(* a monomial in the eigenvalues and characters of the class times the       *)
(* unchanged ones, so the hypothesis gives the identity for all these        *)
(* monomials and, by linearity, for the monomials in the coordinates (the    *)
(* eigenvalues at the primes; the sums and differences of the characters at  *)
(* a factor and at its flat, which are real up to a sign); SEP_TABLES        *)
(* (FLT/cbd_sep.ml) separates the classes with the coordinates of tbl;       *)
(* these are the class of tbl above and the classes over tbl below; the      *)
(* scalars of the companions and of the level units are divided out.         *)
(*                                                                           *)
(* The file uses STF_CONV_OP_VSUM, GPS_LEVEL_LOCAL,                          *)
(* STF_LEVEL_UNIT_PURE_EXTEND, STF_PURE_REPLACE (FLT/cbd_stf_testfn.ml);     *)
(* STF_CONVOLUTION (FLT/cbd_stf_convolution.ml);                             *)
(* CR_ARCH_PARTNER, CR_ARCH_PARTNER_CONV (FLT/cbd_real_partner.ml);          *)
(* GPS_HECKE_REAL, GPS_DOMAIN (FLT/cbd_gps_domain.ml); 4 of its lemmas       *)
(* (FLT/cbd_cmp_family_star.ml); CMP_UPPER_UNSTABLE and 3 of its lemmas      *)
(* (FLT/cbd_cmp_sep_n.ml);                                                   *)
(* CMP_CLASS_ARCH_MULTIPLICATIVE, CMP_CLASS_ARCH_FLAT,                       *)
(* CMP_TABLE_TRIVIAL_KTYPE and 4 of its lemmas                               *)
(* (FLT/cbd_cmp_tables_leaves.ml); CMP_LEVEL_SUPERSET, CMP_LOWER_EXISTS,     *)
(* CMP_ANN_PRIMES_OUTSIDE and 5 of its lemmas (FLT/cbd_cmp_lower.ml);        *)
(* ANN_COMP_CLASS (FLT/cbd_ann_companion.ml); ANN_LOWER_CLASS,               *)
(* ANN_LOWER_SCALAR (FLT/cbd_ann_lower.ml);                                  *)
(* ANN_ARCH_CONVOLUTION_ACCEPTED (FLT/cbd_ann_complex.ml);                   *)
(* ANN_SPHERICAL_ACCEPTED (FLT/cbd_ann_selberg.ml);                          *)
(* LP_PARTNER_HECKE, LP_PARTNER_UNIT (FLT/cbd_lp_partner.ml);                *)
(* LP_POWER_SUM_SPHERICAL_CLASS (FLT/cbd_lp_class.ml); LS_K3, LS_K3_CONV     *)
(* (FLT/cbd_split_k3_join.ml); STF_STABLE (FLT/cbd_stf_action.ml);           *)
(* GPS_CLASS_SUBSPACE, GPS_ARCH_FACTOR_BOUND (FLT/cbd_gps_class.ml);         *)
(* ORB_XI_MODULUS, ORB_FINITE_XI (FLT/cbd_orb_characters.ml).                *)
(*                                                                           *)
(* The six leaf lemmas CMP_CLASS_ARCH_MULTIPLICATIVE, CMP_CLASS_ARCH_FLAT,   *)
(* CMP_TABLE_TRIVIAL_KTYPE (statements of the interface) and                 *)
(* CMPT_FLAT_ACCEPTED, CMPT_PART_FLAT, CMPT_CENTRAL_LOWER are theorems of    *)
(* FLT/cbd_cmp_tables_leaves.ml, which is loaded below.                      *)
(* ========================================================================= *)
(* Pruned for this repository: 83 of the 86 theorems of this file are kept.  *)
let cbd_cmp_tables_saved_tie = !type_invention_error;;
(* The definitions of FLT/cbd_defs.ml. Then unconditional sums and           *)
(* SEP_TABLES.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/exponential_sums.ml";;
type_invention_error := false;;
needs "FLT/cbd_sep.ml";;
(* Test functions, unit factorizations, levels and their local groups.       *)
(* Convolutions of pure tensors and flats.                                   *)
type_invention_error := false;;
needs "FLT/cbd_stf_testfn.ml";;
type_invention_error := false;;
needs "FLT/cbd_stf_convolution.ml";;
(* Domains, coset systems, the calculus of local_at.                         *)
(* GPS_HECKE_REAL, GPS_DOMAIN.                                               *)
type_invention_error := false;;
needs "FLT/cbd_gps_domain.ml";;
(* The designated partner at the place C over R.                             *)
type_invention_error := false;;
needs "FLT/cbd_real_partner.ml";;
(* The lower companion and the separation in n (CMP_UPPER_UNSTABLE).         *)
type_invention_error := false;;
needs "FLT/cbd_cmp_lower.ml";;
type_invention_error := false;;
needs "FLT/cbd_cmp_sep_n.ml";;
(* General lemmas on traces on subspaces of functions (in                    *)
(* FLT/cbd_cmp_family_star.ml) and on double cosets.                         *)
type_invention_error := false;;
needs "FLT/cbd_cmp_family_star.ml";;
type_invention_error := false;;
needs "FLT/localgl2iwahori.ml";;
(* The six leaf lemmas of this file.                                         *)
type_invention_error := false;;
needs "FLT/cbd_cmp_tables_leaves.ml";;
(* STF_STABLE.                                                               *)
type_invention_error := false;;
needs "FLT/cbd_stf_action.ml";;
(* ANN_ARCH_CONVOLUTION_ACCEPTED.                                            *)
type_invention_error := false;;
needs "FLT/cbd_ann_complex.ml";;
(* ANN_SPHERICAL_ACCEPTED.                                                   *)
type_invention_error := false;;
needs "FLT/cbd_ann_selberg.ml";;
(* LS_K3, LS_K3_CONV.                                                        *)
type_invention_error := false;;
needs "FLT/cbd_split_k3_join.ml";;
(* LP_PARTNER_HECKE, LP_PARTNER_UNIT.                                        *)
type_invention_error := false;;
needs "FLT/cbd_lp_partner.ml";;
(* ORB_XI_MODULUS, ORB_FINITE_XI.                                            *)
type_invention_error := false;;
needs "FLT/cbd_orb_characters.ml";;
(* GPS_CLASS_SUBSPACE, GPS_ARCH_FACTOR_BOUND.                                *)
type_invention_error := false;;
needs "FLT/cbd_gps_class.ml";;
(* LP_POWER_SUM_SPHERICAL_CLASS.                                             *)
type_invention_error := false;;
needs "FLT/cbd_lp_class.ml";;
(* ANN_COMP_CLASS.                                                           *)
type_invention_error := false;;
needs "FLT/cbd_ann_companion.ml";;
(* ANN_LOWER_CLASS, ANN_LOWER_SCALAR.                                        *)
type_invention_error := false;;
needs "FLT/cbd_ann_lower.ml";;
type_invention_error := true;;

let cbd_cmp_tables_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* the free variable of a goal with a given name *)
let cmpt_fv ((asl,w):goal) (name:string) =
  try find (fun v -> fst(dest_var v) = name)
           (freesl (w :: map (concl o snd) asl))
  with Failure _ -> failwith ("cmpt_fv: no free variable "^name);;

(* Text abbreviations for the long statements of this file: a macro is a     *)
(* term with free variables, bound to a name; cmpt_stmt names t replaces     *)
(* every free variable of t that has the name and the type of a macro by     *)
(* the macro's term and then quantifies over the variables with the given    *)
(* names, in that order (a name that is not free is passed over). A free     *)
(* variable with the name of a macro and another type is an error. The       *)
(* result is beta-reduced (a macro may be a lambda term).                    *)

let cmpt_macros = ref ([]:(string*term) list);;

let cmpt_macro (n:string) (t:term) =
  cmpt_macros := (n,t) :: filter (fun (n',_) -> not(n' = n)) (!cmpt_macros);;

let cmpt_expand (t:term) =
  let rec once t =
    let fvs = frees t in
    let pairs = mapfilter (fun v ->
      let (n,ty) = dest_var v in
      let m = assoc n (!cmpt_macros) in
      if type_of m = ty then (m,v)
      else failwith "cmpt_expand") fvs in
    let bad = filter (fun v ->
      let (n,ty) = dest_var v in
      can (assoc n) (!cmpt_macros) &&
      not(type_of(assoc n (!cmpt_macros)) = ty)) fvs in
    if not(bad = []) then
      failwith ("cmpt_expand: wrong type for the macro " ^
                fst(dest_var(hd bad)))
    else if pairs = [] then t else once (vsubst pairs t) in
  rand(concl(TOP_DEPTH_CONV BETA_CONV (once t)));;

let cmpt_stmt (names:string list) (t:term) =
  let t' = cmpt_expand t in
  let fvs = frees t' in
  let vars = mapfilter (fun n ->
    find (fun v -> fst(dest_var v) = n) fvs) names in
  list_mk_forall(vars,t');;

(* CMPT_USE f th: MP_TAC of th specialized (with type instantiation) to the  *)
(* terms f v, where v name is the free variable of the goal with that name;  *)
(* CMPT_MP names th: the same for a list of names.                           *)

let CMPT_USE (f:(string->term)->term list) (th:thm) : tactic =
  fun gl -> MP_TAC (ISPECL (f (cmpt_fv gl)) th) gl;;

let CMPT_MP (names:string list) (th:thm) : tactic =
  CMPT_USE (fun v -> map v names) th;;

(* a term with macros, for tactics *)
let cmpt_tm (t:term) = cmpt_expand t;;

(* the components of a term of a product type *)
let cmpt_fst (t:term) = mk_icomb(`FST:C#D->C`,t);;
let cmpt_snd (t:term) = mk_icomb(`SND:C#D->D`,t);;


(* choosing and giving witnesses by the names of variables *)
let CMPT_X_CHOOSE_THEN (n:string) (ttac:thm_tactic) : thm_tactic = fun th ->
  X_CHOOSE_THEN (mk_var(n,type_of(fst(dest_exists(concl th))))) ttac th;;
let CMPT_X_CHOOSE (n:string) : thm_tactic =
  CMPT_X_CHOOSE_THEN n ASSUME_TAC;;
let CMPT_EXISTS (names:string list) : tactic =
  fun gl -> MAP_EVERY (fun n -> EXISTS_TAC (cmpt_fv gl n)) names gl;;

(* renaming of free variables by name; quantifiers over named variables      *)
(* of an expanded term; an implication of two terms with macros              *)
let cmpt_rename (prs:(string*string) list) (t:term) =
  vsubst (mapfilter (fun v ->
    let (n,ty) = dest_var v in (mk_var(assoc n prs,ty),v)) (frees t)) t;;
let cmpt_named (names:string list) (t:term) =
  let fvs = frees t in
  mapfilter (fun n -> find (fun v -> fst(dest_var v) = n) fvs) names;;
let cmpt_exists (names:string list) (t:term) =
  let t' = cmpt_expand t in list_mk_exists(cmpt_named names t',t');;
let cmpt_abs (names:string list) (t:term) =
  let t' = cmpt_expand t in list_mk_abs(cmpt_named names t',t');;
let cmpt_imp (a:term) (b:term) = mk_imp(cmpt_expand a,cmpt_expand b);;
let cmpt_conj (a:term) (b:term) = mk_conj(cmpt_expand a,cmpt_expand b);;
let CMPT_X_CHOOSE_LIST (names:string list) (ttac:thm_tactic) : thm_tactic =
  itlist CMPT_X_CHOOSE_THEN names ttac;;
(* Type abbreviations for the quotations of this file (removed at its end):  *)
(* the adeles, the matrices of GL2 of the adeles, of the infinite adeles and *)
(* of a completion, the tables, over k:A ring (..k) and over l:B ring (..l). *)

new_type_abbrev("cmpt_adk",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("cmpt_adl",
 `:((B->complex)->complex)#((B->bool)->(num->B->bool)#(num->B->bool)->bool)`);;
new_type_abbrev("cmpt_glk",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("cmpt_gll",
 `:(((B->complex)->complex)#
    ((B->bool)->(num->B->bool)#(num->B->bool)->bool))^2^2`);;
new_type_abbrev("cmpt_gik",`:((A->complex)->complex)^2^2`);;
new_type_abbrev("cmpt_gil",`:((B->complex)->complex)^2^2`);;
new_type_abbrev("cmpt_gpk",`:((num->A->bool)#(num->A->bool)->bool)^2^2`);;
new_type_abbrev("cmpt_tbk",
 `:((A->bool)#((A->bool)->complex)#((A->bool)->complex))#
   ((A->real)->complex^2^2->complex)#
   ((((A->complex)->complex)^2^2->complex)->complex)`);;
new_type_abbrev("cmpt_tbl",
 `:((B->bool)#((B->bool)->complex)#((B->bool)->complex))#
   ((B->real)->complex^2^2->complex)#
   ((((B->complex)->complex)^2^2->complex)->complex)`);;
new_type_abbrev("cmpt_gpl",`:((num->B->bool)#(num->B->bool)->bool)^2^2`);;

(* classes (sets of functions on GL2 of the adeles), functions of the        *)
(* classes of the two sides, and the coordinates of the separation: triples  *)
(* (Q,pa,n) of a prime of l, a factor at infinity of l and a tag n.          *)

new_type_abbrev("cmpt_cll",`:(cmpt_gll->complex)->bool`);;
new_type_abbrev("cmpt_clk",`:(cmpt_glk->complex)->bool`);;
new_type_abbrev("cmpt_fnu",`:cmpt_cll->complex`);;
new_type_abbrev("cmpt_fnl",`:(cmpt_adk->complex)->cmpt_clk->complex`);;
new_type_abbrev("cmpt_co",`:(B->bool)#(cmpt_gil->complex)#num`);;

(* Macros (cmpt_stmt): the groups, topologies and class spaces of the two    *)
(* fields k:A ring and l:B ring of a statement.                              *)

cmpt_macro "GLK"
 `group_carrier(general_linear_group(adele_ring (k:A ring))):cmpt_glk->bool`;;
cmpt_macro "GLL"
 `group_carrier(general_linear_group(adele_ring (l:B ring))):cmpt_gll->bool`;;
cmpt_macro "GTOPK"
 `general_linear_topology (adele_ring (k:A ring)) (adele_topology k)
  :(cmpt_glk)topology`;;
cmpt_macro "GTOPL"
 `general_linear_topology (adele_ring (l:B ring)) (adele_topology l)
  :(cmpt_gll)topology`;;
cmpt_macro "GIK"
 `group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))
  :cmpt_gik->bool`;;
cmpt_macro "GIL"
 `group_carrier(general_linear_group(infinite_adele_ring (l:B ring)))
  :cmpt_gil->bool`;;

(* A number field with a slab fundamental domain, a central character with   *)
(* a modulus and a level (the common hypotheses of the statements on class   *)
(* spaces of one field), and the class space of a table.                     *)

cmpt_macro "KONE"
 `number_field (k:A ring) /\ is_slab_fundamental_domain k alpha beta s0 /\
  hecke_character k xc /\ has_modulus k xc md /\ cbd_level k s lev`;;
cmpt_macro "CSK"
 `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k) tb`;;

(* The twist by a map sgi of the field, cut off outside GL2 of the adeles    *)
(* (the operator of cbd_sigma_stable and of CMP_UPPER_UNSTABLE).             *)

cmpt_macro "TWK"
 `\(v:cmpt_glk->complex) (z:cmpt_glk).
     if z IN group_carrier(general_linear_group(adele_ring (k:A ring)))
     then v(sigma_adelic_act k sgi z) else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* The statement of the separation of tables and the macros of the two-field *)
(* statements, taken from it: HC (its hypotheses), HYP (the identity of the  *)
(* separation in n for the constant c1, its inner hypothesis).               *)
(* ------------------------------------------------------------------------- *)

let cmpt_sep_tables_tm =
`!(k:A ring) (l:B ring) h sg u s Uk Ul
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
     ==> !c1. ~(c1 = Cx(&0)) /\
              (!M a s1 pa1 pf1 psl1 fa1 ff1 fs1 ph1 f1 ph1' fe1
                pa2 pf2 fa2 ff2 ph2' fe2.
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
                fs1 u =
                (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
                        (extension_degree (k,l) h - 1)) *
                     cbd_regular_iwahori k u 0 x) /\
                cbd_lower_companion (k,l) h sg a s1 pa2 pf2
                  (\Q x. if x IN IMAGE (local_at l Q) Ul
                         then Cx(&1) else Cx(&0))
                  fa2 ff2
                  (\p x. if x IN IMAGE (local_at k p) Uk
                         then Cx(&1) else Cx(&0))
                  (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2)
                  ph2' fe2
                ==> family_summable
                      (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
                                   (cbd_ktypes l))
                      (\W. twisted_conv_trace_on l
                             (group_inv (galois_group (k,l) h) sg) W
                             (cbd_convolution l ph1' ph2')) /\
                    (!xi. xi IN cbd_norm_characters (k,l) h xil
                          ==> family_summable
                                (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                                (\W. conv_trace_on k W
                                       (cbd_convolution k fe1 fe2))) /\
                    family_sum
                      (cbd_classes l s0l xil Ul (cbd_primes_above (k,l) h s)
                                   (cbd_ktypes l))
                      (\W. twisted_conv_trace_on l
                             (group_inv (galois_group (k,l) h) sg) W
                             (cbd_convolution l ph1' ph2')) =
                    c1 * vsum (cbd_norm_characters (k,l) h xil)
                          (\xi. family_sum
                                  (cbd_classes k s0k xi Uk s (cbd_ktypes k))
                                  (\W. conv_trace_on k W
                                         (cbd_convolution k fe1 fe2))))
              ==> ?c. ~(c = Cx(&0)) /\
                      (!M a tbl ph f.
                cbd_annihilator_pair (k,l) h s Uk Ul M a /\
                ~(cbd_class_space l s0l xil Ul (cbd_primes_above (k,l) h s)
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
                                  (\W. conv_trace_on k W f)))`;;

let (cmpt_hc_tm,cmpt_hyp_tm) =
  let body = snd(strip_forall cmpt_sep_tables_tm) in
  let (hc,rest) = dest_imp body in
  let inner = snd(dest_forall rest) in
  let ant = fst(dest_imp inner) in
  (hc,rand ant);;

cmpt_macro "HC" cmpt_hc_tm;;
cmpt_macro "HYP" cmpt_hyp_tm;;

(* The macros of the two-field statements (free variables as in HC).         *)

cmpt_macro "SL" `cbd_primes_above (k:A ring,l:B ring) h s`;;
cmpt_macro "SL1" `cbd_primes_above (k:A ring,l:B ring) h s1`;;
cmpt_macro "SGI" `group_inv (galois_group (k:A ring,l:B ring) h) sg`;;
cmpt_macro "CLSL"
 `cbd_classes (l:B ring) s0l xil Ul (cbd_primes_above (k:A ring,l) h s)
              (cbd_ktypes l)`;;
cmpt_macro "XIS" `cbd_norm_characters (k:A ring,l:B ring) h xil`;;
cmpt_macro "INDL"
 `\(Q:B->bool) (x:cmpt_gpl).
     if x IN IMAGE (local_at (l:B ring) Q) Ul then Cx(&1) else Cx(&0)`;;
cmpt_macro "INDK"
 `\(p:A->bool) (x:cmpt_gpk).
     if x IN IMAGE (local_at (k:A ring) p) Uk then Cx(&1) else Cx(&0)`;;
cmpt_macro "PART"
 `\pb. if real_infinite_places (k:A ring) = {}
       then cbd_split_arch_partner (k,l:B ring) h sg pb
       else cbd_real_arch_partner (k,l) h sg pb`;;

(* The class space of a table tbv over l (central character xil) and of a    *)
(* table tbw over k (central character xc); the scalar of ANN_LOWER_SCALAR   *)
(* for tbw (with the K-type of weight 0 in the place of its free variable).  *)

cmpt_macro "CSL"
 `cbd_class_space (l:B ring) s0l xil Ul (cbd_primes_above (k:A ring,l) h s)
                  (cbd_ktypes l) tbv`;;
cmpt_macro "CSW"
 `cbd_class_space (k:A ring) s0k xc Uk s (cbd_ktypes k) tbw`;;
cmpt_macro "LSC"
 `cbd_comp_scalar (l:B ring) ((h:A->B) a)
    (formal_base_change (k:A ring,l) h complex_ring (FST (tbw:cmpt_tbk)),
     cbd_weight_type l (&0),
     (\pb. SND(SND tbw)
            (if real_infinite_places k = {}
             then cbd_split_arch_partner (k,l) h sg pb
             else cbd_real_arch_partner (k,l) h sg pb)))`;;

(* The constants of STF_LEVEL_UNIT for the two levels.                       *)

cmpt_macro "LULL"
 `!fa v z. fa IN cbd_arch_algebra (l:B ring) (cbd_ktypes l) /\
           continuous_map (GTOPL,euclidean) v /\
           (!y x. y IN GLL /\ x IN Ul
                  ==> v(ring_matrix_mul (adele_ring l) y x) = v y) /\
           z IN GLL
           ==> conv_op l (cbd_level_unit l Ul fa) v z =
               Cx vl * cbd_arch_conv l fa v z`;;
cmpt_macro "LUKK"
 `!fa v z. fa IN cbd_arch_algebra (k:A ring) (cbd_ktypes k) /\
           continuous_map (GTOPK,euclidean) v /\
           (!y x. y IN GLK /\ x IN Uk
                  ==> v(ring_matrix_mul (adele_ring k) y x) = v y) /\
           z IN GLK
           ==> conv_op k (cbd_level_unit k Uk fa) v z =
               Cx vk * cbd_arch_conv k fa v z`;;


(* The flat of a factor at infinity of l (the adjoint for the pairing of     *)
(* modulus md; the function of CMP_CLASS_ARCH_FLAT), and over k.             *)

cmpt_macro "AFL"
 `\(pa:cmpt_gil->complex) (y:cmpt_gil).
     if y IN group_carrier(general_linear_group(infinite_adele_ring
                                                 (l:B ring)))
     then cnj(pa(group_inv (general_linear_group(infinite_adele_ring l)) y)) *
          Cx(infinite_idele_norm l
               (ring_matrix_det (infinite_adele_ring l) y) rpow (--md))
     else Cx(&0)`;;
cmpt_macro "AFK"
 `\(fa:cmpt_gik->complex) (y:cmpt_gik).
     if y IN group_carrier(general_linear_group(infinite_adele_ring
                                                 (k:A ring)))
     then cnj(fa(group_inv (general_linear_group(infinite_adele_ring k)) y)) *
          Cx(infinite_idele_norm k
               (ring_matrix_det (infinite_adele_ring k) y) rpow (--md))
     else Cx(&0)`;;

(* The common value of the second eigenvalue at a prime Q of l (the central  *)
(* character at the determinant of the Hecke generator), and the prime of k  *)
(* below Q.                                                                  *)

cmpt_macro "ZV"
 `\(Q:B->bool).
     Cx(&(ideal_norm (ring_of_integers (l:B ring)) Q)) *
     (xil:cmpt_adl->complex)
       (ring_matrix_det (adele_ring l) (hecke_generator l Q))`;;
cmpt_macro "PCON"
 `\(Q:B->bool).
     {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\ (h:A->B) x IN Q}`;;
(* ========================================================================= *)
(* Small lemmas on the definitions of FLT/cbd_defs.ml.                       *)
(* ========================================================================= *)

(* Without real places the family of K-types has one element, the trivial    *)
(* one.                                                                      *)

let CBD_KTYPES_NO_REAL = prove
 (`!(k:A ring).
     real_infinite_places k = {}
     ==> cbd_ktypes k = {(\(w:A->real) (m:complex^2^2). Cx(&1))}`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[cbd_ktypes; EXTENSION; IN_IMAGE; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[cbd_weight_type; NOT_IN_EMPTY] THEN MESON_TAC[]);;

(* The K-type of weight 0 is in the family (D12_CASIMIR asks for the K-types *)
(* of both tables).                                                          *)

let CBD_WEIGHT_TYPE_ZERO_IN_KTYPES = prove
 (`!(k:A ring). cbd_weight_type k (&0) IN cbd_ktypes k`,
  GEN_TAC THEN REWRITE_TAC[cbd_ktypes] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
  REWRITE_TAC[IN_INSERT]);;

(* The designated partner of the companion has the companion as its upper    *)
(* member.                                                                   *)

let CBD_LOWER_COMPANION_UPPER = prove
 (`!(k:A ring) (l:B ring) h sg a s pa pf psl fa ff fs ph f ph' fe.
     cbd_lower_companion (k,l) h sg a s pa pf psl fa ff fs ph f ph' fe
     ==> cbd_companion l (h a) (cbd_primes_above (k,l) h s) ph ph'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_lower_companion; cbd_companion; cbd_companion_from] THEN
  STRIP_TAC THEN
  W(fun gl -> let v = cmpt_fv gl in
              MAP_EVERY EXISTS_TAC [v "pa"; v "pf"; v "psl"; v "pj"]) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ========================================================================= *)
(* General lemmas (no prefix).                                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Traces of stable linear operators on a subspace of complex functions      *)
(* (trace_on of FLT/cuttrace.ml, which has no theorem in the tree; the       *)
(* first lemmas, PRODUCT_MODULE_COMPLEX_CLAUSES, TRACE_ON_SUBSPACE_MODULE,   *)
(* TRACE_ON_MODULE_HOMOMORPHISM and TRACE_ON_COMPLEX_LMUL, are in            *)
(* FLT/cbd_cmp_family_star.ml).                                              *)
(* ------------------------------------------------------------------------- *)

let TRACE_ON_ADD = prove
 (`!(W:(B->complex)->bool) (op1:(B->complex)->B->complex) op2 op.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     is_stable_linear_on W op1 /\ is_stable_linear_on W op2 /\
     (!u. u IN W ==> op u = (\x. op1 u x + op2 u x))
     ==> trace_on W op = trace_on W op1 + trace_on W op2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:(B->complex)->bool`; `op2:(B->complex)->B->complex`]
    TRACE_ON_MODULE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`W:(B->complex)->bool`; `op1:(B->complex)->B->complex`]
    TRACE_ON_MODULE_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `W:(B->complex)->bool` TRACE_ON_SUBSPACE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[trace_on] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `M = submodule_generated complex_ring
      (product_module (:B) (\i:B. ring_module complex_ring))
      (W:(B->complex)->bool)` THEN
  REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:(B->complex)->bool` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `module_trace complex_ring M
      (\x. group_mul (FST M) ((op1:(B->complex)->B->complex) x)
                             ((op2:(B->complex)->B->complex) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`complex_ring`;
      `M:(B->complex)group#(complex->(B->complex)->(B->complex))`;
      `op1:(B->complex)->B->complex`; `op2:(B->complex)->B->complex`;
      `b:(B->complex)->bool`] MODULE_TRACE_ADD) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES]]);;

(* A subspace of functions contains the finite sums of its members.          *)

let FUNCTION_SUBSPACE_VSUM = prove
 (`!(W:(B->complex)->bool) (f:K->B->complex) s.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     FINITE s /\ (!j. j IN s ==> f j IN W)
     ==> (\x. vsum s (\j. f j x)) IN W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!j. j IN s ==> (f:K->B->complex) j IN W` THEN
  UNDISCH_TAC `FINITE (s:K->bool)` THEN
  SPEC_TAC(`s:K->bool`,`s:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; FORALL_IN_INSERT] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `s:K->bool`] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(f:K->B->complex) j`; `\x:B. vsum s (\j. (f:K->B->complex) j x)`]) THEN
  ASM_SIMP_TAC[]);;

let IS_STABLE_LINEAR_ON_VSUM = prove
 (`!(W:(B->complex)->bool) (opj:num->(B->complex)->B->complex) m.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!j. j < m ==> is_stable_linear_on W (opj j))
     ==> is_stable_linear_on W (\u x. vsum {j | j < m} (\j. opj j u x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_stable_linear_on] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:B->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`W:(B->complex)->bool`;
      `\j:num. (opj:num->(B->complex)->B->complex) j u`;
      `{j:num | j < m}`] FUNCTION_SUBSPACE_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`u:B->complex`; `v:B->complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:complex`; `u:B->complex`] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

let TRACE_ON_VSUM = prove
 (`!(W:(B->complex)->bool) (opj:num->(B->complex)->B->complex) m op.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     (!j. j < m ==> is_stable_linear_on W (opj j)) /\
     (!u. u IN W ==> op u = (\x. vsum {j | j < m} (\j. opj j u x)))
     ==> trace_on W op = vsum {j | j < m} (\j. trace_on W (opj j))`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`W:(B->complex)->bool`;
      `\u:B->complex. u`; `op:(B->complex)->B->complex`; `Cx(&0)`]
      TRACE_ON_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[is_stable_linear_on; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `{j | j < SUC m} = m INSERT {j | j < m}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM; LT]; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\(u:B->complex) (x:B). vsum {j | j < m}
        (\j. (opj:num->(B->complex)->B->complex) j u x)` o
    check (fun th -> is_forall(concl th) &&
                     fst(dest_var(fst(dest_forall(concl th)))) = "op")) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC TRACE_ON_ADD THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  FIRST
   [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC IS_STABLE_LINEAR_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `u:B->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:B->complex` o
      check (fun th -> is_forall(concl th) &&
               (let b = snd(dest_forall(concl th)) in
                is_imp b && is_eq(snd(dest_imp b))))) THEN
    ASM_SIMP_TAC[]]);;

(* The same for the traces that are 0 unless the operator maps the space to  *)
(* itself (the form of conv_trace_on and twisted_conv_trace_on).             *)

let TRACE_ON_VSUM_GUARDED = prove
 (`!(W:(B->complex)->bool) (opj:num->(B->complex)->B->complex) m op.
     (\x. Cx(&0)) IN W /\
     (!u v. u IN W /\ v IN W ==> (\x. u x + v x) IN W) /\
     (!a u. u IN W ==> (\x. a * u x) IN W) /\
     (!j. j < m ==> is_stable_linear_on W (opj j)) /\
     (!u. u IN W ==> op u = (\x. vsum {j | j < m} (\j. opj j u x)))
     ==> (if !u. u IN W ==> op u IN W then trace_on W op else Cx(&0)) =
         vsum {j | j < m}
           (\j. if !u. u IN W ==> opj j u IN W
                then trace_on W (opj j) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j u. j < m /\ u IN W
          ==> (opj:num->(B->complex)->B->complex) j u IN W`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "is_stable_linear_on")) (concl th))) THEN
    ASM_REWRITE_TAC[is_stable_linear_on] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN W ==> (op:(B->complex)->B->complex) u IN W`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:B->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`W:(B->complex)->bool`;
      `\j:num. (opj:num->(B->complex)->B->complex) j u`;
      `{j:num | j < m}`] FUNCTION_SUBSPACE_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {j | j < m}
      (\j. trace_on W ((opj:num->(B->complex)->B->complex) j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TRACE_ON_VSUM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unordered sums over unions and over a finite union of fibres (the sums of *)
(* families of Multivariate/family_sums.ml).                                 *)
(* The sums over a sum type are USUMS_INL_INR and USUMMABLE_INL_INR of       *)
(* FLT/cbd_cmp_sep_n.ml.                                                     *)
(* ------------------------------------------------------------------------- *)

let USUMMABLE_UNION = prove
 (`!(s:A->bool) t (f:A->real^N).
     family_summable s f /\ family_summable t f
         ==> family_summable (s UNION t) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `B1:real`) (X_CHOOSE_TAC `B2:real`)) THEN
  EXISTS_TAC `B1 + B2:real` THEN X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `u = (u INTER s) UNION (u DIFF s):A->bool` SUBST1_TAC THENL
   [SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTER; FINITE_DIFF] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_INTER; FINITE_DIFF] THEN ASM SET_TAC[]);;

let USUMS_FINITE_SIGMA = prove
 (`!(tt:A->B->bool) (f:A#B->real^N) a k.
     FINITE k /\ (!x. x IN k ==> ((\y. f(x,y)) family_sums (a x)) (tt x))
     ==> (f family_sums (vsum k a)) {(x,y) | x IN k /\ y IN tt x}`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `{(x:A,y:B) | x IN {} /\ y IN tt x} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                  NOT_IN_EMPTY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{}:A#B->bool`; `f:A#B->real^N`] FAMILY_SUMS_FINITE) THEN
    REWRITE_TAC[FINITE_EMPTY; VSUM_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `k:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{(x:A,y:B) | x IN x0 INSERT k /\ y IN tt x} =
    IMAGE (\y. (x0,y)) (tt x0) UNION {(x,y) | x IN k /\ y IN tt x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_IMAGE;
                IN_ELIM_PAIR_THM; IN_INSERT; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN MATCH_MP_TAC USUMS_UNION THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER; IN_IMAGE;
                IN_ELIM_PAIR_THM; NOT_IN_EMPTY; PAIR_EQ] THEN
    ASM_SMT_TAC[];
    MP_TAC(ISPECL [`\y:B. (x0:A,y)`; `(tt:A->B->bool) x0`; `f:A#B->real^N`;
                   `(a:A->real^N) x0`] FAMILY_SUMS_REINDEX) THEN
    REWRITE_TAC[PAIR_EQ] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[o_DEF];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let USUMMABLE_FINITE_SIGMA = prove
 (`!(tt:A->B->bool) (f:A#B->real^N) k.
     FINITE k /\ (!x. x IN k ==> family_summable (tt x) (\y. f(x,y)))
     ==> family_summable {(x,y) | x IN k /\ y IN tt x} f`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `{(x:A,y:B) | x IN {} /\ y IN tt x} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM;
                  NOT_IN_EMPTY];
      SIMP_TAC[FAMILY_SUMMABLE_FINITE; FINITE_EMPTY]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:A`; `k:A->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{(x:A,y:B) | x IN x0 INSERT k /\ y IN tt x} =
    IMAGE (\y. (x0,y)) (tt x0) UNION {(x,y) | x IN k /\ y IN tt x}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_UNION; IN_IMAGE;
                IN_ELIM_PAIR_THM; IN_INSERT; PAIR_EQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC USUMMABLE_UNION THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\y:B. (x0:A,y)`; `(tt:A->B->bool) x0`; `f:A#B->real^N`]
      FAMILY_SUMMABLE_REINDEX) THEN
    REWRITE_TAC[PAIR_EQ] THEN ANTS_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[o_DEF];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let IN_SUM_TYPE_UNION = prove
 (`(!(s:A->bool) (t:B->bool) x.
      INL x IN IMAGE INL s UNION IMAGE INR t <=> x IN s) /\
   (!(s:A->bool) (t:B->bool) y.
      INR y IN IMAGE INL s UNION IMAGE INR t <=> y IN t)`,
  REWRITE_TAC[IN_UNION; IN_IMAGE; injectivity "sum"; distinctness "sum";
              GSYM(distinctness "sum")] THEN
  MESON_TAC[]);;

let USUMMABLE_EQ_ON_SET = prove
 (`!(s:A->bool) (f:A->real^N) f2.
     (!x. x IN s ==> f x = f2 x) /\ family_summable s f
         ==> family_summable s f2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `B1:real`)) THEN
  EXISTS_TAC `B1:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Satake power sums over the complex numbers (satake_pow of             *)
(* FLT/automorphic.ml): the clauses in complex arithmetic, the               *)
(* conjugate of a power sum of a pair (a,b) with cnj a = r * cnj b * a and   *)
(* r^2 * norm(b)^2 = 1 (the reality of the base change eigenvalues: the      *)
(* roots of X^2 - a X + b go to r * cnj b times themselves), and a bound.    *)
(* ------------------------------------------------------------------------- *)

let SATAKE_POW_COMPLEX_CLAUSES = prove
 (`(!a b. satake_pow complex_ring 0 a b = Cx(&2)) /\
   (!a b. satake_pow complex_ring 1 a b = a) /\
   (!n a b. satake_pow complex_ring (n + 2) a b =
            a * satake_pow complex_ring (n + 1) a b -
            b * satake_pow complex_ring n a b)`,
  REWRITE_TAC[satake_pow; COMPLEX_RING_OF_NUM; COMPLEX_RING_SUB;
              COMPLEX_RING_CLAUSES]);;

let SATAKE_POW_CNJ = prove
 (`!r a b.
     cnj a = Cx r * cnj b * a /\ Cx r pow 2 * cnj b * b = Cx(&1)
     ==> !n. cnj(satake_pow complex_ring n a b) =
             (Cx r * cnj b) pow n * satake_pow complex_ring n a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. cnj(satake_pow complex_ring n a b) =
        (Cx r * cnj b) pow n * satake_pow complex_ring n a b /\
        cnj(satake_pow complex_ring (n + 1) a b) =
        (Cx r * cnj b) pow (n + 1) * satake_pow complex_ring (n + 1) a b`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; SATAKE_POW_COMPLEX_CLAUSES; CNJ_CX; complex_pow;
                COMPLEX_POW_1; COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC];
    POP_ASSUM STRIP_ASSUME_TAC THEN
    ASM_REWRITE_TAC[ADD1; ARITH_RULE `(n + 1) + 1 = n + 2`] THEN
    REWRITE_TAC[SATAKE_POW_COMPLEX_CLAUSES; CNJ_SUB; CNJ_MUL] THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1] THEN
    UNDISCH_TAC `Cx r pow 2 * cnj b * b = Cx(&1)` THEN
    CONV_TAC COMPLEX_RING]);;

let SATAKE_POW_NORM_BOUND = prove
 (`!a b n. norm(satake_pow complex_ring n a b) <=
           &2 * (norm a + norm b + &1) pow n`,
  GEN_TAC THEN GEN_TAC THEN
  ABBREV_TAC `c = norm(a:complex) + norm(b:complex) + &1` THEN
  SUBGOAL_THEN `&1 <= c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    MP_TAC(ISPEC `a:complex` NORM_POS_LE) THEN
    MP_TAC(ISPEC `b:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. norm(satake_pow complex_ring n a b) <= &2 * c pow n /\
        norm(satake_pow complex_ring (n + 1) a b) <= &2 * c pow (n + 1)`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; SATAKE_POW_COMPLEX_CLAUSES; COMPLEX_NORM_CX;
                real_pow; REAL_POW_1] THEN
    EXPAND_TAC "c" THEN
    MP_TAC(ISPEC `a:complex` NORM_POS_LE) THEN
    MP_TAC(ISPEC `b:complex` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_REWRITE_TAC[ADD1; ARITH_RULE `(n + 1) + 1 = n + 2`] THEN
  REWRITE_TAC[SATAKE_POW_COMPLEX_CLAUSES] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(a:complex) * (&2 * c pow (n + 1)) +
              norm(b:complex) * (&2 * c pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(x:complex) <= p /\ norm y <= q ==> norm(x - y) <= p + q`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_POW_2] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= &2 * p * (c * c - (x * c + y))
    ==> x * (&2 * (p * c)) + y * (&2 * p) <= &2 * (p * (c * c))`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_LE] THEN EXPAND_TAC "c" THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= x /\ &0 <= y /\ &0 <= x * y /\ &0 <= y * y
    ==> x * (x + y + &1) + y <= (x + y + &1) * (x + y + &1)`) THEN
  SIMP_TAC[NORM_POS_LE; REAL_LE_MUL; REAL_LE_SQUARE]);;

(* The Satake power sum of a pair (a,b) with cnj a = N^(md-1) cnj b a and    *)
(* norm b = N^(1-md): its conjugate, in terms of z = b^f and NQ = N^f, and   *)
(* its norm (the reality and the bound of the base change eigenvalue).       *)

let SATAKE_POW_CNJ_NORM = prove
 (`!N md a b (f:num) NQ z.
     &0 < N /\ norm b = N rpow (&1 - md) /\
     cnj a = Cx(N rpow (md - &1)) * cnj b * a /\
     b pow f = z /\ NQ = N pow f
     ==> cnj(satake_pow complex_ring f a b) =
         (Cx(NQ rpow (md - &1)) * cnj z) * satake_pow complex_ring f a b /\
         norm(satake_pow complex_ring f a b) <=
         &2 * (norm a + N rpow (&1 - md) + &1) pow f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`N rpow (md - &1)`; `a:complex`; `b:complex`]
      SATAKE_POW_CNJ) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_CNJ] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_MUL; GSYM CX_MUL] THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
      REWRITE_TAC[REAL_ARITH `(md - &1) + (&1 - md) = &0`; RPOW_0;
                  COMPLEX_POW_ONE];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SPEC `f:num`) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_POW_MUL; GSYM CNJ_POW; GSYM CX_POW] THEN
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    MP_TAC(SPECL [`a:complex`; `b:complex`; `f:num`]
      SATAKE_POW_NORM_BOUND) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A sum over a system of representatives of left cosets x U inside a set d  *)
(* of a function that is right invariant under U does not depend on the      *)
(* system (the Hecke eigenvalue equation of isotypic_cusp_form_at is stated  *)
(* with "?reps").                                                            *)
(* ------------------------------------------------------------------------- *)

let VSUM_COSET_REPRESENTATIVES = prove
 (`!(G:A group) U d n reps reps' (w:A->complex).
     U subgroup_of G /\ d SUBSET group_carrier G /\
     (!i. i IN 0..n ==> reps i IN d) /\
     (!x. x IN d
          ==> ?i. i IN 0..n /\ left_coset G x U = left_coset G (reps i) U) /\
     (!i. i IN 0..n ==> reps' i IN d) /\
     (!i j. i IN 0..n /\ j IN 0..n /\
            left_coset G (reps' i) U = left_coset G (reps' j) U
            ==> i = j) /\
     (!x b. x IN group_carrier G /\ b IN U ==> w(group_mul G x b) = w x)
     ==> vsum (0..n) (\i. w(reps' i)) = vsum (0..n) (\i. w(reps i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN group_carrier G ==> x IN left_coset G x U) /\
    (!x y:A. y IN left_coset G x U ==> ?b. b IN U /\ y = group_mul G x b)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    ASM_SMT_TAC[GROUP_MUL_RID; IN_SUBGROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p. !i. i IN 0..n
            ==> p i IN 0..n /\
                left_coset G ((reps':num->A) i) U =
                left_coset G ((reps:num->A) (p i)) U`
  (X_CHOOSE_TAC `p:num->num`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 0..n
        ==> (w:A->complex)(reps' i) = w((reps:num->A)((p:num->num) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..n) ((\j. (w:A->complex)((reps:num->A) j)) o (p:num->num))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[o_THM];
    MATCH_MP_TAC VSUM_INJECTION THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Primes above and below in an extension of number fields (with             *)
(* PRIME_FIBRE_MEMBER of FLT/cbd_cmp_lower.ml).                              *)
(* ------------------------------------------------------------------------- *)

let PRIME_FIBRE_OF_CONTRACTION = prove
 (`!(k:A ring) (l:B ring) h P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l})
        ==> prime_ideal (ring_of_integers k)
             {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} /\
            ~({x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} =
              {ring_0 k}) /\
            P IN prime_fibre (k,l) h
                  {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; prime_fibre; IN_ELIM_THM] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The separation of tables (SEP_TABLES of FLT/cbd_sep.ml) for a family      *)
(* indexed by a set su and by the pairs (x,w), x in a finite set sx, w in    *)
(* sk x, with the moment identities in the form of a trace identity:         *)
(*   family_sum over su = c1 * (the sum over sx of the family_sums over sk   *)
(*   x).                                                                     *)
(* The conclusion is the same identity over the fibres of a point v0 of su.  *)
(* ------------------------------------------------------------------------- *)

let USUMS_SEPARATION_SUM_TYPE = prove
 (`!(su:U->bool) (sx:X->bool) (sk:X->W->bool) (cq:P->bool)
    (tu:U->P->complex) (tl:X->W->P->complex) cu cl bd uu c1 v0.
     FINITE sx /\
     (!v p. v IN su /\ p IN cq ==> norm(tu v p) <= bd p) /\
     (!x w p. x IN sx /\ w IN sk x /\ p IN cq ==> norm(tl x w p) <= bd p) /\
     (!v p. v IN su /\ p IN cq ==> cnj(tu v p) = uu p * tu v p) /\
     (!x w p. x IN sx /\ w IN sk x /\ p IN cq
              ==> cnj(tl x w p) = uu p * tl x w p) /\
     (!q0 e. FINITE q0 /\ q0 SUBSET cq
             ==> family_summable su
                 (\v. cu v * cproduct q0 (\p. tu v p pow e p)) /\
                 (!x. x IN sx
                      ==> family_summable (sk x)
                            (\w. cl x w *
                                 cproduct q0 (\p. tl x w p pow e p))) /\
                 family_sum su (\v. cu v * cproduct q0 (\p. tu v p pow e p)) =
                 c1 * vsum sx
                        (\x. family_sum (sk x)
                               (\w. cl x w *
                                    cproduct q0 (\p. tl x w p pow e p)))) /\
     v0 IN su
     ==> (!x. x IN sx
              ==> family_summable
                    {w | w IN sk x /\ !p. p IN cq ==> tl x w p = tu v0 p}
                    (cl x)) /\
         family_sum {v | v IN su /\ !p. p IN cq ==> tu v p = tu v0 p} cu =
         c1 * vsum sx
                (\x. family_sum {w | w IN sk x /\
                               !p. p IN cq ==> tl x w p = tu v0 p}
                          (cl x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`{}:P->bool`; `(\p. 0):P->num`]) THEN
  REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CPRODUCT_CLAUSES;
              COMPLEX_MUL_RID; ETA_AX] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN sx
        ==> family_summable
              {w | w IN (sk:X->W->bool) x /\
                   !p. p IN cq ==> (tl:X->W->P->complex) x w p = tu (v0:U) p}
              ((cl:X->W->complex) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC `(sk:X->W->bool) x` THEN ASM_SIMP_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`cu:U->complex`;
    `\y:X#W. --c1 * (cl:X->W->complex) (FST y) (SND y)`] sum_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:U+X#W->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`tu:U->P->complex`;
    `\y:X#W. (tl:X->W->P->complex) (FST y) (SND y)`] sum_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:U+X#W->P->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`IMAGE (INL:U->U+X#W) su UNION
     IMAGE INR {(x,w) | x IN sx /\ w IN (sk:X->W->bool) x}`;
    `cf:U+X#W->complex`; `cq:P->bool`; `tf:U+X#W->P->complex`;
    `bd:P->real`; `uu:P->complex`] SEP_TABLES) THEN
  REWRITE_TAC[FORALL_SUM_THM; IN_SUM_TYPE_UNION; FORALL_PAIR_THM;
              IN_ELIM_PAIR_THM] THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      if not(is_forall w) then
        MATCH_MP_TAC USUMMABLE_INL_INR THEN ASM_REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC USUMMABLE_FINITE_SIGMA THEN
        ASM_REWRITE_TAC[FST; SND] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN
        ASM_SIMP_TAC[ETA_AX]
      else if fst(dest_var(fst(dest_forall w))) = "q0" then ALL_TAC
      else ASM_SIMP_TAC[] THEN NO_TAC);
    ALL_TAC] THENL
   [MAP_EVERY X_GEN_TAC [`q0:P->bool`; `e:P->num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q0:P->bool`; `e:P->num`] o
      check (fun th -> is_forall(concl th) &&
               fst(dest_var(fst(dest_forall(concl th)))) = "q0")) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "meq" o SYM))) THEN
    MP_TAC(ISPECL
     [`su:U->bool`; `{(x,w) | x IN sx /\ w IN (sk:X->W->bool) x}`;
      `\j. (cf:U+X#W->complex) j *
           cproduct q0 (\p. (tf:U+X#W->P->complex) j p pow (e:P->num) p)`;
      `family_sum su (\v. (cu:U->complex) v *
                    cproduct q0 (\p. (tu:U->P->complex) v p pow e p))`;
      `vsum sx (\x. --c1 * family_sum ((sk:X->W->bool) x)
                 (\w. (cl:X->W->complex) x w *
                      cproduct q0 (\p. (tl:X->W->P->complex) x w p pow
                                       (e:P->num) p)))`]
      USUMS_INL_INR) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC USUMS_USUM THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC USUMS_FINITE_SIGMA THEN ASM_REWRITE_TAC[FST; SND] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
        MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN MATCH_MP_TAC USUMS_USUM THEN
        ASM_SIMP_TAC[]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
      USE_THEN "meq" (SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `v0:U` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{j | j IN IMAGE (INL:U->U+X#W) su UNION
              IMAGE INR {(x,w) | x IN sx /\ w IN (sk:X->W->bool) x} /\
         !p. p IN cq ==> (tf:U+X#W->P->complex) j p = tu (v0:U) p} =
    IMAGE INL {v | v IN su /\ !p. p IN cq ==> (tu:U->P->complex) v p = tu v0 p}
    UNION
    IMAGE INR {(x,w) | x IN sx /\
                       w IN {w | w IN sk x /\
                                 !p. p IN cq
                                     ==> (tl:X->W->P->complex) x w p =
                                         tu v0 p}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_SUM_THM; IN_SUM_TYPE_UNION; IN_ELIM_THM;
                FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    ASM_REWRITE_TAC[FST; SND] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`{v | v IN su /\ !p. p IN cq ==> (tu:U->P->complex) v p = tu (v0:U) p}`;
    `{(x,w) | x IN sx /\
              w IN {w | w IN (sk:X->W->bool) x /\
                        !p. p IN cq
                            ==> (tl:X->W->P->complex) x w p = tu (v0:U) p}}`;
    `cf:U+X#W->complex`;
    `family_sum
        {v | v IN su /\ !p. p IN cq ==> (tu:U->P->complex) v p = tu v0 p}
          (cu:U->complex)`;
    `vsum sx (\x. --c1 *
                  family_sum {w | w IN (sk:X->W->bool) x /\
                            !p. p IN cq
                                ==> (tl:X->W->P->complex) x w p =
                                    tu (v0:U) p}
                       ((cl:X->W->complex) x))`] USUMS_INL_INR) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC USUMS_USUM THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
      EXISTS_TAC `su:U->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC USUMS_FINITE_SIGMA THEN ASM_REWRITE_TAC[FST; SND] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC USUMS_USUM THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`IMAGE INL {v | v IN su /\
                    !p. p IN cq ==> (tu:U->P->complex) v p = tu (v0:U) p}
     UNION
     IMAGE INR {(x,w) | x IN sx /\
                        w IN {w | w IN (sk:X->W->bool) x /\
                                  !p. p IN cq
                                      ==> (tl:X->W->P->complex) x w p =
                                          tu v0 p}}`;
    `cf:U+X#W->complex`] FAMILY_SUMS_UNIQUE) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(fun a -> FIRST_ASSUM(fun b ->
    if concl a = concl b then failwith "same"
    else MP_TAC(MATCH_MP th (CONJ a b))))) THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
  DISCH_THEN(fun th ->
    (fun gl -> ACCEPT_TAC(MATCH_MP
       (COMPLEX_RING `!a b c. a + --c * b = Cx(&0) ==> a = c * b`) th) gl)
    ORELSE
    (fun gl -> ACCEPT_TAC(MATCH_MP
       (COMPLEX_RING `!a b c. Cx(&0) = a + --c * b ==> a = c * b`) th) gl)));;

(* ------------------------------------------------------------------------- *)
(* Identities between unordered sums are linear in the summands, and a class *)
(* of pairs of functions that is closed under linear combinations and        *)
(* contains a class "pure" closed under the multiplication by the functions  *)
(* a1 q, a2 q (b1 q, b2 q) contains the pure pairs times the monomials in    *)
(* the linear combinations al q * a1 q + be q * a2 q.                        *)
(* ------------------------------------------------------------------------- *)

(* A copy of USUMMABLE_ADD of FLT/mf_wpqexp.ml (not in the closure).         *)

let CMPT_USUMMABLE_ADD = prove
 (`!(s:A->bool) (f:A->real^N) f2.
     family_summable s f /\ family_summable s f2
         ==> family_summable s (\x. f x + f2 x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `B1:real`)
   (X_CHOOSE_TAC `B2:real`)) THEN
  EXISTS_TAC `B1 + B2:real` THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum t (\x. norm((f:A->real^N) x)) +
              sum t (\x. norm((f2:A->real^N) x))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_LE THEN
    ASM_REWRITE_TAC[NORM_TRIANGLE];
    MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[]]);;

let USUM_SING = prove
 (`!(f:A->real^N) a. family_sum {a} f = f a`,
  SIMP_TAC[FAMILY_SUM_FINITE; FINITE_SING; VSUM_SING]);;

let USUM_LINEAR_COMBINATION = prove
 (`!(t:Z->bool) cf m1 m2 c d.
     family_summable t (\v. cf v * m1 v) /\ family_summable t (\v. cf v * m2 v)
     ==> family_summable t (\v. cf v * (c * m1 v + d * m2 v)) /\
         family_sum t (\v. cf v * (c * m1 v + d * m2 v)) =
         c * family_sum t (\v. cf v * m1 v) + d *
             family_sum t (\v. cf v * m2 v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\v:Z. (cf:Z->complex) v * (c * m1 v + d * m2 v)) =
    (\v. c * cf v * m1 v + d * cf v * m2 v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CMPT_USUMMABLE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_ADD THEN
    CONJ_TAC THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN MATCH_MP_TAC USUMS_USUM THEN
    ASM_REWRITE_TAC[]]);;

let USUM_IDENTITY_LINEAR = prove
 (`!(su:U->bool) (sx:X->bool) (sk:X->W->bool) cu cl c1 hu ml hu' ml' c d.
     FINITE sx /\
     (family_summable su (\v. cu v * hu v) /\
      (!x. x IN sx ==> family_summable (sk x) (\w. cl x w * ml x w)) /\
      family_sum su (\v. cu v * hu v) =
      c1 * vsum sx (\x. family_sum (sk x) (\w. cl x w * ml x w))) /\
     (family_summable su (\v. cu v * hu' v) /\
      (!x. x IN sx ==> family_summable (sk x) (\w. cl x w * ml' x w)) /\
      family_sum su (\v. cu v * hu' v) =
      c1 * vsum sx (\x. family_sum (sk x) (\w. cl x w * ml' x w)))
     ==> family_summable su (\v. cu v * (c * hu v + d * hu' v)) /\
         (!x. x IN sx
              ==> family_summable (sk x)
                    (\w. cl x w * (c * ml x w + d * ml' x w))) /\
         family_sum su (\v. cu v * (c * hu v + d * hu' v)) =
         c1 * vsum sx
                (\x. family_sum (sk x)
                       (\w. cl x w * (c * ml x w + d * ml' x w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[USUM_LINEAR_COMBINATION] THEN
  ASM_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL] THEN CONV_TAC COMPLEX_RING);;

let CPRODUCT_POW_CLOSURE = prove
 (`!(mom:(U->complex)->(X->W->complex)->bool) pure (cq:Q->bool)
    (a1:Q->U->complex) a2 (b1:Q->X->W->complex) b2 al be.
     (!hu ml hu' ml' c d.
          mom hu ml /\ mom hu' ml'
          ==> mom (\v. c * hu v + d * hu' v)
                  (\x w. c * ml x w + d * ml' x w)) /\
     (!nu nl. pure nu nl ==> mom nu nl) /\
     (!q nu nl. q IN cq /\ pure nu nl
                ==> pure (\v. a1 q v * nu v) (\x w. b1 q x w * nl x w) /\
                    pure (\v. a2 q v * nu v) (\x w. b2 q x w * nl x w))
     ==> !q0. FINITE q0
              ==> q0 SUBSET cq
                  ==> !e nu nl.
                        pure nu nl
                        ==> mom (\v. cproduct q0
                                       (\q. (al q * a1 q v + be q * a2 q v)
                                            pow e q) * nu v)
                                (\x w. cproduct q0
                                         (\q. (al q * b1 q x w +
                                               be q * b2 q x w) pow e q) *
                                       nl x w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lin")
   (CONJUNCTS_THEN2 (LABEL_TAC "pm") (LABEL_TAC "step"))) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_LID; ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`q1:Q`; `q0:Q->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN X_GEN_TAC `e:Q->num` THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SPEC_TAC(`(e:Q->num) q1`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[complex_pow; COMPLEX_MUL_LID]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ihn") THEN
  MAP_EVERY X_GEN_TAC [`nu:U->complex`; `nl:X->W->complex`] THEN
  DISCH_TAC THEN
  USE_THEN "step" (MP_TAC o SPECL
   [`q1:Q`; `nu:U->complex`; `nl:X->W->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th1 -> USE_THEN "ihn" (fun ih ->
       ASSUME_TAC(BETA_RULE(MATCH_MP ih th1))))
   (fun th2 -> USE_THEN "ihn" (fun ih ->
       ASSUME_TAC(BETA_RULE(MATCH_MP ih th2))))) THEN
  USE_THEN "lin" (fun lin ->
    FIRST_X_ASSUM(fun m2 -> FIRST_X_ASSUM(fun m1 ->
      MP_TAC(BETA_RULE(SPECL [`(al:Q->complex) q1`; `(be:Q->complex) q1`]
               (MATCH_MP lin (CONJ m1 m2))))))) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; complex_pow] THEN REPEAT GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

(* A common factor of the summands of finitely many unordered sums.          *)

let USUM_COMMON_FACTOR = prove
 (`!(sx:X->bool) (sk:X->W->bool) (kl:X->W->complex) (tr:W->complex) d.
     FINITE sx /\ ~(d = Cx(&0)) /\
     (!x. x IN sx ==> family_summable (sk x) (\w. kl x w * tr w)) /\
     (!x w. x IN sx /\ w IN sk x ==> kl x w * tr w = d * tr w)
     ==> (!x. x IN sx ==> family_summable (sk x) tr) /\
         vsum sx (\x. family_sum (sk x) (\w. kl x w * tr w)) =
         d * vsum sx (\x. family_sum (sk x) tr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN sx ==> family_summable ((sk:X->W->bool) x) (tr:W->complex)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC USUMMABLE_EQ_ON_SET THEN
    EXISTS_TAC `\w:W. inv d * (kl:X->W->complex) x w * tr w` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:W` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN UNDISCH_TAC `~(d = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC USUMMABLE_COMPLEX_LMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `family_sum ((sk:X->W->bool) x) (\w. d * (tr:W->complex) w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
    MATCH_MP_TAC USUMS_USUM THEN ASM_SIMP_TAC[]]);;

(* Unordered sums of finite sums of functions.                               *)

let USUM_VSUM_FINITE = prove
 (`!(s:A->bool) (t:B->bool) (f:B->A->complex).
     FINITE t /\ (!j. j IN t ==> family_summable s (f j))
     ==> family_summable s (\x. vsum t (\j. f j x)) /\
         family_sum s (\x. vsum t (\j. f j x)) =
             vsum t (\j. family_sum s (f j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `!j:B. j IN t ==> family_summable (s:A->bool) ((f:B->A->complex) j)` THEN
    UNDISCH_TAC `FINITE(t:B->bool)` THEN
    SPEC_TAC(`t:B->bool`,`t:B->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[VSUM_CLAUSES; FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; NORM_0; SUM_0] THEN
      MESON_TAC[REAL_LE_REFL];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC CMPT_USUMMABLE_ADD THEN
      ASM_SIMP_TAC[ETA_AX]];
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC USUMS_VSUM THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC USUMS_USUM THEN ASM_SIMP_TAC[]]);;

(* The primes of a number field that contain a nonzero integer.              *)

let NUMBER_FIELD_FINITE_PRIMES_OF_ELEMENT = prove
 (`!(k:A ring) a.
     number_field k /\ a IN ring_carrier(ring_of_integers k) /\
     ~(a = ring_0 k)
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ a IN P}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(dedekind_valuation (ring_of_integers k,k) I P (a:A) = &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_VALUATION_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_SING]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `a:A`]
    NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* SECTION B: class spaces of one field.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* conv_op of a continuous function with compact support is additive and     *)
(* homogeneous on continuous functions (CM2B_CONV_OP_LINEAR of               *)
(* FLT/cbd_cmp_family_star.ml).                                              *)
(* ------------------------------------------------------------------------- *)

(* On a class space conv_op of a test function is a stable linear operator   *)
(* (STF_STABLE).                                                             *)

let CMPT_CONV_OP_STABLE_LINEAR = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"f"]
  `KONE /\ cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f
   ==> is_stable_linear_on CSK (conv_op k f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_stable_linear_on] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT) THEN
  SUBGOAL_THEN
   (cmpt_tm `!w:cmpt_glk->complex. w IN CSK
               ==> continuous_map (GTOPK,euclidean) w`)
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP CBD_CLASS_SPACE_INVARIANT) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:cmpt_glk->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC STF_STABLE THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`u:cmpt_glk->complex`; `v:cmpt_glk->complex`] THEN
    STRIP_TAC THEN
    CMPT_USE (fun v -> [v "k"; v "f"; v "u"; v "v"; `Cx(&0)`])
      CM2B_CONV_OP_LINEAR THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`c:complex`; `u:cmpt_glk->complex`] THEN
    DISCH_TAC THEN
    CMPT_USE (fun v -> [v "k"; v "f"; v "u"; v "u"; v "c"])
      CM2B_CONV_OP_LINEAR THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]]);;

(* A class space is a subspace (GPS_CLASS_SUBSPACE, in the form of the       *)
(* trace lemmas).                                                            *)

let CMPT_CLASS_SUBSPACE = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb"]
  `KONE
   ==> (\x:cmpt_glk. Cx(&0)) IN CSK /\
       (!u v. u IN CSK /\ v IN CSK ==> (\x. u x + v x) IN CSK) /\
       (!a u. u IN CSK ==> (\x. a * u x) IN CSK)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CMPT_MP ["k";"s0";"xc";"s";"lev";"tb"] GPS_CLASS_SUBSPACE THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* If the operators of two test functions differ by a scalar on a class      *)
(* space, so do their traces.                                                *)

let CMPT_CONV_TRACE_SCALAR = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"s2";
             "f";"f'";"c"]
  `KONE /\ cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f /\
   cbd_test_fn k (cbd_ktypes k) lev s2 f' /\
   (!u. u IN CSK ==> conv_op k f' u = (\x. c * conv_op k f u x))
   ==> conv_trace_on k CSK f' = c * conv_trace_on k CSK f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb"]
    CMPT_CLASS_SUBSPACE THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"f"]
    CMPT_CONV_OP_STABLE_LINEAR THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s2";"f'"]
    CMPT_CONV_OP_STABLE_LINEAR THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [is_stable_linear_on] th)
    with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[conv_trace_on] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRACE_ON_COMPLEX_LMUL THEN REPEAT CONJ_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* The trace of a finite sum of test functions on a class space.             *)

let CMPT_CONV_TRACE_VSUM = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"m";"fj"]
  `KONE /\
   (!j. j < m ==> cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1
                    ((fj:num->cmpt_glk->complex) j))
   ==> conv_trace_on k CSK (\x. vsum {j | j < m} (\j. fj j x)) =
       vsum {j | j < m} (\j. conv_trace_on k CSK (fj j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb"]
    CMPT_CLASS_SUBSPACE THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[conv_trace_on] THEN
  MP_TAC(ISPECL
   [cmpt_tm `CSK:(cmpt_glk->complex)->bool`;
    `\j. conv_op (k:A ring) ((fj:num->cmpt_glk->complex) j)`; `m:num`;
    `conv_op (k:A ring)
       (\x. vsum {j | j < m} (\j. (fj:num->cmpt_glk->complex) j x))`]
    TRACE_ON_VSUM_GUARDED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPT_CONV_OP_STABLE_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:cmpt_glk->complex` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CBD_CLASS_SPACE_INVARIANT) THEN
  MATCH_MP_TAC STF_CONV_OP_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC STF_TEST_FN_CONTINUOUS_COMPACT THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_ktypes (k:A ring)`; `lev:cmpt_glk->bool`;
    `s1:(A->bool)->bool`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted operators. conv_op reads its argument on GL2 of the adeles    *)
(* only, so the twisted operator of f is conv_op k f after the twist cut off *)
(* outside GL2 (the twist of cbd_sigma_stable; CMPN_CONV_OP_EQ_ON and        *)
(* CMPN_TWISTED_CONV_OP of FLT/cbd_cmp_sep_n.ml); on a class space that the  *)
(* cut-off twist maps to itself it is a stable linear operator.              *)
(* ------------------------------------------------------------------------- *)

let CMPT_TWIST_LINEAR = prove
 (cmpt_stmt ["k";"sgi";"u";"v";"c"]
  `(TWK:(cmpt_glk->complex)->cmpt_glk->complex) (\x. u x + v x) =
   (\x. TWK u x + TWK v x) /\
   TWK (\x. c * u x) = (\x. c * TWK u x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `x:cmpt_glk` THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RZERO]);;

let CMPT_TWISTED_CONV_OP_STABLE_LINEAR = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"f";
             "sgi"]
  `KONE /\ cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f /\
   (!v. v IN CSK ==> TWK v IN CSK)
   ==> is_stable_linear_on CSK (twisted_conv_op k sgi f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"f"]
    CMPT_CONV_OP_STABLE_LINEAR THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[is_stable_linear_on] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `u:cmpt_glk->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CMPN_TWISTED_CONV_OP];
    MAP_EVERY X_GEN_TAC [`u:cmpt_glk->complex`; `v:cmpt_glk->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[CMPN_TWISTED_CONV_OP] THEN
    MP_TAC(ISPECL [`k:A ring`; `sgi:A->A`; `u:cmpt_glk->complex`;
                   `v:cmpt_glk->complex`; `Cx(&0)`] CMPT_TWIST_LINEAR) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC th THEN ASM_SIMP_TAC[] THEN NO_TAC);
    MAP_EVERY X_GEN_TAC [`c:complex`; `u:cmpt_glk->complex`] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[CMPN_TWISTED_CONV_OP] THEN
    MP_TAC(ISPECL [`k:A ring`; `sgi:A->A`; `u:cmpt_glk->complex`;
                   `u:cmpt_glk->complex`; `c:complex`] CMPT_TWIST_LINEAR) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC th THEN ASM_SIMP_TAC[] THEN NO_TAC)]);;

(* Twisted traces: scalar multiples. (On a class space that the cut-off      *)
(* twist does not map to itself the twisted traces of test functions are 0   *)
(* in the application: CMP_UPPER_UNSTABLE; here a hypothesis.)               *)

let CMPT_TWISTED_TRACE_SCALAR = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"s2";
             "f";"f'";"c";"sgi"]
  `KONE /\ cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f /\
   cbd_test_fn k (cbd_ktypes k) lev s2 f' /\
   (~(!v. v IN CSK ==> TWK v IN CSK)
    ==> twisted_conv_trace_on k sgi CSK f = Cx(&0) /\
        twisted_conv_trace_on k sgi CSK f' = Cx(&0)) /\
   (!u. u IN CSK ==> conv_op k f' u = (\x. c * conv_op k f u x))
   ==> twisted_conv_trace_on k sgi CSK f' =
       c * twisted_conv_trace_on k sgi CSK f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC (cmpt_tm `!v:cmpt_glk->complex. v IN CSK ==> TWK v IN CSK`)
  THENL [ALL_TAC; ASM_SIMP_TAC[COMPLEX_MUL_RZERO]] THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb"]
    CMPT_CLASS_SUBSPACE THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"f";"sgi"]
    CMPT_TWISTED_CONV_OP_STABLE_LINEAR THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s2";"f'";"sgi"]
    CMPT_TWISTED_CONV_OP_STABLE_LINEAR THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  EVERY_ASSUM(fun th ->
    try STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [is_stable_linear_on] th)
    with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[twisted_conv_trace_on] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TRACE_ON_COMPLEX_LMUL THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `u:cmpt_glk->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CMPN_TWISTED_CONV_OP]);;

(* Twisted traces: finite sums of test functions.                            *)

let CMPT_TWISTED_TRACE_VSUM = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";"m";"fj";
             "sgi"]
  `KONE /\
   (!j. j < m ==> cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1
                    ((fj:num->cmpt_glk->complex) j)) /\
   (~(!v. v IN CSK ==> TWK v IN CSK)
    ==> twisted_conv_trace_on k sgi CSK
          (\x. vsum {j | j < m} (\j. fj j x)) = Cx(&0) /\
        (!j. j < m ==> twisted_conv_trace_on k sgi CSK (fj j) = Cx(&0)))
   ==> twisted_conv_trace_on k sgi CSK (\x. vsum {j | j < m} (\j. fj j x)) =
       vsum {j | j < m} (\j. twisted_conv_trace_on k sgi CSK (fj j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC (cmpt_tm `!v:cmpt_glk->complex. v IN CSK ==> TWK v IN CSK`)
  THENL
   [ALL_TAC;
    ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_VEC_0]] THEN
  CMPT_MP ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb"]
    CMPT_CLASS_SUBSPACE THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[twisted_conv_trace_on] THEN
  MP_TAC(ISPECL
   [cmpt_tm `CSK:(cmpt_glk->complex)->bool`;
    `\j. twisted_conv_op (k:A ring) sgi ((fj:num->cmpt_glk->complex) j)`;
    `m:num`;
    `twisted_conv_op (k:A ring) sgi
       (\x. vsum {j | j < m} (\j. (fj:num->cmpt_glk->complex) j x))`]
    TRACE_ON_VSUM_GUARDED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPT_TWISTED_CONV_OP_STABLE_LINEAR THEN
    MAP_EVERY EXISTS_TAC
     [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:cmpt_glk->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CMPN_TWISTED_CONV_OP] THEN
  SUBGOAL_THEN
   (cmpt_tm `(TWK:(cmpt_glk->complex)->cmpt_glk->complex) u IN CSK`)
  MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CBD_CLASS_SPACE_INVARIANT) THEN
  MATCH_MP_TAC STF_CONV_OP_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC STF_TEST_FN_CONTINUOUS_COMPACT THEN
  MAP_EVERY EXISTS_TAC
   [`cbd_ktypes (k:A ring)`; `lev:cmpt_glk->bool`;
    `s1:(A->bool)->bool`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A nonzero member of two class spaces: the two tables have the same        *)
(* eigenvalues outside the bad set (the Hecke sums over two systems of       *)
(* representatives agree: VSUM_COSET_REPRESENTATIVES; the scalar clause) and *)
(* the same character on the algebra.                                        *)
(* ------------------------------------------------------------------------- *)

let CMP_CLASS_TABLE_UNIQUE = prove
 (`!(k:A ring) alpha beta s0 xi U s N a b chi ch N' a' b' chi' ch' f.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xi /\ cbd_level k s U /\
     f IN cbd_class_space k s0 xi U s (cbd_ktypes k) ((N,a,b),chi,ch) /\
     f IN cbd_class_space k s0 xi U s (cbd_ktypes k) ((N',a',b'),chi',ch') /\
     ~(f = (\g. Cx(&0)))
     ==> (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN s)
              ==> a' P = a P /\ b' P = b P) /\
         (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k) ==> ch' fa = ch fa)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at; FST] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?g0:cmpt_glk. ~((f:cmpt_glk->complex) g0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:cmpt_glk->complex) = (\g. Cx(&0)))` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:cmpt_glk) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:cmpt_glk->complex) g0 = Cx(&0))` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [cbd_level]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `fa:cmpt_gik->complex` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `fa:cmpt_gik->complex` o
      check (fun th -> is_forall(concl th) &&
               fst(dest_var(fst(dest_forall(concl th)))) = "fa"))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN DISCH_THEN(MP_TAC o SPEC `g0:cmpt_glk`) THEN
    ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN MESON_TAC[]] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ideal_norm (ring_of_integers (k:A ring)) P = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
    MATCH_MP_TAC IDEAL_NORM_POS THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`P:A->bool`; `g0:cmpt_glk`] o
      check (fun th -> is_forall(concl th) &&
               fst(dest_var(fst(dest_forall(concl th)))) = "P" &&
               is_forall(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; COMPLEX_EQ_MUL_RCANCEL;
                    COMPLEX_INV_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    MESON_TAC[]] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
    check (fun th -> is_forall(concl th) &&
             fst(dest_var(fst(dest_forall(concl th)))) = "P" &&
             is_imp(snd(dest_forall(concl th))) &&
             is_exists(rand(snd(dest_forall(concl th))))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:num->cmpt_glk` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `r2:num->cmpt_glk` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):(cmpt_glk)group`;
    `U:cmpt_glk->bool`;
    `group_setmul (general_linear_group(adele_ring (k:A ring)))
       (right_coset (general_linear_group(adele_ring k)) U
          (hecke_generator k P)) (U:cmpt_glk->bool)`;
    `ideal_norm (ring_of_integers (k:A ring)) P`;
    `r1:num->cmpt_glk`; `r2:num->cmpt_glk`;
    `\x:cmpt_glk. (f:cmpt_glk->complex)
                  (ring_matrix_mul (adele_ring (k:A ring)) g0 x)`]
   VSUM_COSET_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN MESON_TAC[]] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [MATCH_MP_TAC DOUBLE_COSET_SUBSET THEN
    ASM_SIMP_TAC[HECKE_GENERATOR];
    ALL_TAC] THEN
  REWRITE_TAC[STFC_GL_MUL] THEN
  MAP_EVERY X_GEN_TAC [`x:cmpt_glk`; `y:cmpt_glk`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(y:cmpt_glk) IN group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_ASSOC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC th THEN ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_MUL_IN] THEN
    NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The product of two companions on a class space. If f' acts as cs times f  *)
(* and f2' as cs times the level unit of fa2 (vk = the constant of           *)
(* STF_LEVEL_UNIT for the level), then the convolution of f' and f2' acts as *)
(* cs^2 * vk * ch fa2 times f; so do the traces (and the terms of the        *)
(* identity of the separation in n).                                         *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "LUK"
 `!fa v z. fa IN cbd_arch_algebra (k:A ring) (cbd_ktypes k) /\
           continuous_map (GTOPK,euclidean) v /\
           (!y x. y IN GLK /\ x IN lev
                  ==> v(ring_matrix_mul (adele_ring k) y x) = v y) /\
           z IN GLK
           ==> conv_op k (cbd_level_unit k lev fa) v z =
               Cx vk * cbd_arch_conv k fa v z`;;

let CMPT_COMPANION_PRODUCT_ACTION = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";
             "f";"f'";"f2'";"fa2";"vk";"cs";"v"]
  `KONE /\
   cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f' /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f2' /\
   fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\ LUK /\
   (!u. u IN CSK ==> conv_op k f' u = (\x. cs * conv_op k f u x)) /\
   (!u. u IN CSK
        ==> conv_op k f2' u =
            (\x. cs * conv_op k (cbd_level_unit k lev fa2) u x)) /\
   v IN CSK
   ==> conv_op k (cbd_convolution k f' f2') v =
       (\x. (cs pow 2 * Cx vk * SND(SND (tb:cmpt_tbk)) fa2) *
            conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBD_CLASS_SPACE_INVARIANT o
    check (fun th -> is_var(rand(rator(concl th))))) THEN
  CMPT_USE (fun w -> [w "k"; w "s0"; w "xc"; w "lev"; w "s";
      `cbd_ktypes (k:A ring)`; cmpt_fst(w "tb");
      cmpt_fst(cmpt_snd(w "tb")); cmpt_snd(cmpt_snd(w "tb")); w "v"])
    STF_CLASS_SPACE_MEMBER THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o SPEC `fa2:cmpt_gik->complex` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `conv_op (k:A ring) f2' v =
    (\x:cmpt_glk. (cs * Cx vk * SND(SND (tb:cmpt_tbk)) fa2) * v x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:cmpt_glk` THEN
    ASM_CASES_TAC
     `(x:cmpt_glk) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
    THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[conv_op] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if fst(dest_const(fst(strip_comb(concl th)))) = "cbd_test_fn"
    then ASSUME_TAC(MATCH_MP STF_TEST_FN_CONTINUOUS_COMPACT th)
    else failwith "")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f':cmpt_glk->complex`; `f2':cmpt_glk->complex`;
    `v:cmpt_glk->complex`] STF_CONVOLUTION_CONV_OP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f':cmpt_glk->complex`; `v:cmpt_glk->complex`;
    `v:cmpt_glk->complex`;
    `cs * Cx vk * SND(SND (tb:cmpt_tbk)) (fa2:cmpt_gik->complex)`]
   CM2B_CONV_OP_LINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let CMPT_COMPANION_PRODUCT_TRACE = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";
             "f";"f'";"f2'";"fa2";"vk";"cs"]
  `KONE /\
   cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f' /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f2' /\
   cbd_test_fn k (cbd_ktypes k) lev s1 (cbd_convolution k f' f2') /\
   fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\ LUK /\
   (!u. u IN CSK ==> conv_op k f' u = (\x. cs * conv_op k f u x)) /\
   (!u. u IN CSK
        ==> conv_op k f2' u =
            (\x. cs * conv_op k (cbd_level_unit k lev fa2) u x))
   ==> conv_trace_on k CSK (cbd_convolution k f' f2') =
       (cs pow 2 * Cx vk * SND(SND (tb:cmpt_tbk)) fa2) *
       conv_trace_on k CSK f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CMPT_CONV_TRACE_SCALAR THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`;
    `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:cmpt_glk->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CMPT_COMPANION_PRODUCT_ACTION THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `s0:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
    `md:real`; `lev:cmpt_glk->bool`; `s:(A->bool)->bool`;
    `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[]);;

let CMPT_COMPANION_PRODUCT_TWISTED_TRACE = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";
             "f";"f'";"f2'";"fa2";"vk";"cs";"sgi"]
  `KONE /\
   cbd_test_fn (k:A ring) (cbd_ktypes k) lev s1 f /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f' /\
   cbd_test_fn k (cbd_ktypes k) lev s1 f2' /\
   cbd_test_fn k (cbd_ktypes k) lev s1 (cbd_convolution k f' f2') /\
   fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\ LUK /\
   (~(!v. v IN CSK ==> TWK v IN CSK)
    ==> twisted_conv_trace_on k sgi CSK f = Cx(&0) /\
        twisted_conv_trace_on k sgi CSK (cbd_convolution k f' f2') =
        Cx(&0)) /\
   (!u. u IN CSK ==> conv_op k f' u = (\x. cs * conv_op k f u x)) /\
   (!u. u IN CSK
        ==> conv_op k f2' u =
            (\x. cs * conv_op k (cbd_level_unit k lev fa2) u x))
   ==> twisted_conv_trace_on k sgi CSK (cbd_convolution k f' f2') =
       (cs pow 2 * Cx vk * SND(SND (tb:cmpt_tbk)) fa2) *
       twisted_conv_trace_on k sgi CSK f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CMPT_TWISTED_TRACE_SCALAR THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `md:real`; `s1:(A->bool)->bool`;
    `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:cmpt_glk->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC CMPT_COMPANION_PRODUCT_ACTION THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `s0:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
    `md:real`; `lev:cmpt_glk->bool`; `s:(A->bool)->bool`;
    `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The chosen table of a member of cbd_classes (the coordinates of a class   *)
(* are read from it: by CMP_CLASS_TABLE_UNIQUE they do not depend on the     *)
(* choice), and class spaces of tables that agree where the class space      *)
(* reads them.                                                               *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "TABM"
 `\(cv:(cmpt_glk->complex)->bool).
     @tb:cmpt_tbk. FST(SND tb) IN cbd_ktypes (k:A ring) /\
                   cv = cbd_class_space k s0 xc lev s (cbd_ktypes k) tb`;;

let CMPT_CLASS_CHOICE = prove
 (cmpt_stmt ["k";"s0";"xc";"lev";"s";"cv"]
  `cv IN cbd_classes (k:A ring) s0 xc lev s (cbd_ktypes k)
   ==> FST(SND(TABM cv)) IN cbd_ktypes k /\
       cv = cbd_class_space k s0 xc lev s (cbd_ktypes k) (TABM cv) /\
       ~(cv SUBSET {(\z. Cx(&0))})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
   (X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
     (X_CHOOSE_THEN `chv:(cmpt_gik->complex)->complex`
       STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  GEN_REWRITE_TAC I [CONJ_ASSOC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  CONV_TAC SELECT_CONV THEN
  EXISTS_TAC
   `(ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)),
    (chi:(A->real)->complex^2^2->complex),
    (chv:(cmpt_gik->complex)->complex)` THEN
  ASM_REWRITE_TAC[FST; SND]);;

let CMPT_CLASS_SPACE_EQ = prove
 (`!(k:A ring) s0 xc lev s chis N a b N' a' b' chi chv chv'.
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s)
          ==> a' P = a P /\ b' P = b P) /\
     (!fa. fa IN cbd_arch_algebra k chis ==> chv' fa = chv fa)
     ==> cbd_class_space k s0 xc lev s chis ((N',a',b'),chi,chv') =
         cbd_class_space k s0 xc lev s chis ((N,a,b),chi,chv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[cbd_class_space; production_pins_of; isotypic_cusp_form_at;
              FST] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The second eigenvalue of a nonzero class space at a prime outside the     *)
(* bad set: the scalar clause of the cusp forms and the central character    *)
(* give  b P = N(P) * xc(det(hecke_generator k P)).                          *)
(* ------------------------------------------------------------------------- *)

let CMPT_CENTRAL_SCALAR = prove
 (`!(k:A ring) alpha beta s0 xc lev s N a b chi chv P.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s lev /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) ((N,a,b),chi,chv) SUBSET
       {(\z. Cx(&0))}) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s)
     ==> b P =
         Cx(&(ideal_norm (ring_of_integers k) P)) *
         xc(ring_matrix_det (adele_ring k) (hecke_generator k P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?f:cmpt_glk->complex.
       f IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
              ((N,a,b),chi,chv) /\
       ~(f = (\z. Cx(&0)))`
  MP_TAC THENL
   [UNDISCH_TAC
     `~(cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
          ((N,a,b),chi,chv) SUBSET {(\z:cmpt_glk. Cx(&0))})` THEN
    REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP];
    ALL_TAC] THEN
  REWRITE_TAC[cbd_class_space; IN_ELIM_THM; production_pins_of;
              isotypic_cusp_form_at; adelic_cusp_form; automorphic_function;
              FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:cmpt_glk->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?g0:cmpt_glk. ~((f:cmpt_glk->complex) g0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:cmpt_glk->complex) = (\z. Cx(&0)))` THEN
    ASM_REWRITE_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g0:cmpt_glk) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((f:cmpt_glk->complex) g0 = Cx(&0))` THEN
    REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
    MATCH_MP_TAC IDEAL_NORM_POS THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P)`;
    `g0:cmpt_glk`] o
   check (fun th -> is_forall(concl th) &&
            fst(dest_var(fst(dest_forall(concl th)))) = "a" &&
            is_forall(snd(dest_forall(concl th))))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`P:A->bool`; `g0:cmpt_glk`] o
   check (fun th -> is_forall(concl th) &&
            fst(dest_var(fst(dest_forall(concl th)))) = "P" &&
            is_forall(snd(dest_forall(concl th))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `~((f:cmpt_glk->complex) g0 = Cx(&0))` THEN
  UNDISCH_TAC
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))` THEN
  SPEC_TAC(`(f:cmpt_glk->complex) g0`,`y:complex`) THEN
  SPEC_TAC(`Cx(&(ideal_norm (ring_of_integers (k:A ring)) P))`,
           `n:complex`) THEN
  SPEC_TAC(`(xc:cmpt_adk->complex)
             (ring_matrix_det (adele_ring (k:A ring)) (hecke_generator k P))`,
           `x:complex`) THEN
  SPEC_TAC(`(b:(A->bool)->complex) P`,`bp:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let CMPT_CENTRAL_UPPER = prove
 (`!(k:A ring) alpha beta s0 xc lev s (tb:cmpt_tbk) P.
     number_field k /\ is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s lev /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) tb SUBSET
       {(\z. Cx(&0))}) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s)
     ==> SND(SND(FST tb)) P =
         Cx(&(ideal_norm (ring_of_integers k) P)) *
         xc(ring_matrix_det (adele_ring k) (hecke_generator k P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `alpha:real`; `beta:real`; `s0:cmpt_glk->bool`;
    `xc:cmpt_adk->complex`; `lev:cmpt_glk->bool`; `s:(A->bool)->bool`;
    `FST(FST(tb:cmpt_tbk))`; `FST(SND(FST(tb:cmpt_tbk)))`;
    `SND(SND(FST(tb:cmpt_tbk)))`; `FST(SND(tb:cmpt_tbk))`;
    `SND(SND(tb:cmpt_tbk))`; `P:A->bool`] CMPT_CENTRAL_SCALAR) THEN
  ASM_REWRITE_TAC[PAIR]);;

(* ========================================================================= *)
(* SECTION C: pairs over the two fields.                                     *)
(* ========================================================================= *)

let cmpt_hcv =
  ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"alphak";"betak";"s0k";"nuzk";
   "omegak";"alphal";"betal";"s0l";"nuzl";"omegal";"xil";"md"];;

let cmpt_hcv_short = ["k";"l";"h";"sg";"u";"s";"Uk";"Ul"];;

(* What the common hypotheses give at once.                                  *)

let CMPT_HC_FACTS = prove
 (cmpt_stmt cmpt_hcv
  `HC ==> number_field (k:A ring) /\ number_field (l:B ring) /\
          ring_homomorphism (k,l) h /\
          is_slab_fundamental_domain k alphak betak s0k /\
          is_slab_fundamental_domain l alphal betal s0l /\
          cbd_level k s Uk /\ cbd_level l SL Ul /\ u IN s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_cyclic_extension; cbd_measure_data;
              cbd_comparison_levels] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* A level and the test functions over the primes above a larger set.        *)

let CMPT_LEVEL_OVER = prove
 (`!(k:A ring) s lev s1 f.
     cbd_level k s lev /\ s SUBSET s1 /\
     cbd_pure_test_fn k (cbd_ktypes k) lev s1 f
     ==> cbd_level k s1 lev`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_pure_test_fn] THEN STRIP_TAC THEN
  MATCH_MP_TAC CMP_LEVEL_SUPERSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
  ASM_REWRITE_TAC[]);;

(* The upper term: on a class V of cbd_classes with a table tbv the twisted  *)
(* trace of the product of the two companions is scal^2 * vl * ch(pa2)       *)
(* times the twisted trace of the pure function (ANN_COMP_CLASS twice;       *)
(* CMP_UPPER_UNSTABLE where the twist moves V).                              *)

let CMPT_UPPER_TERM = prove
 (cmpt_stmt (cmpt_hcv @
    ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";"f";"ph'";"fy";
     "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2";"vl";"tbv"])
  `HC /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 ph /\
   cbd_lower_companion (k,l) h sg a s1 pa pf psl fa fq fs ph f ph' fy /\
   cbd_test_fn l (cbd_ktypes l) Ul SL1 ph' /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 (cbd_level_unit l Ul pa2) /\
   cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL fa2 ff2 INDK
     (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2 /\
   cbd_test_fn l (cbd_ktypes l) Ul SL1 ph2' /\
   pa2 IN cbd_arch_algebra l (cbd_ktypes l) /\ LULL /\ CSL IN CLSL
   ==> twisted_conv_trace_on l SGI CSL (cbd_convolution l ph' ph2') =
       (cbd_comp_scalar l (h a) tbv pow 2 * Cx vl *
        SND(SND (tbv:cmpt_tbl)) pa2) *
       twisted_conv_trace_on l SGI CSL ph`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`)
   (STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_annihilator_pair]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_annihilator_element] o
    check (fun th -> type_of(rand(concl th)) = `:B`)) THEN
  EVERY_ASSUM(fun th ->
    try ASSUME_TAC(MATCH_MP CBD_LOWER_COMPANION_UPPER th)
    with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN (cmpt_tm `cbd_level (l:B ring) SL1 Ul`) ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] CMPT_LEVEL_OVER) THEN
    MAP_EVERY EXISTS_TAC
     [cmpt_tm `SL:(B->bool)->bool`; `ph:cmpt_gll->complex`] THEN
    ASM_SIMP_TAC[CBD_PRIMES_ABOVE_MONO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm `cbd_test_fn (l:B ring) (cbd_ktypes l) Ul SL1 ph /\
             cbd_test_fn l (cbd_ktypes l) Ul SL1
               (cbd_convolution l ph' ph2')`)
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN] THEN
    CMPT_USE (fun v -> [v "l"; v "xil"; v "Ul"; cmpt_tm `SL1:(B->bool)->bool`;
                        v "ph'"; v "ph2'"]) STF_CONVOLUTION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] CMPT_COMPANION_PRODUCT_TWISTED_TRACE) THEN
  MAP_EVERY EXISTS_TAC
   [`alphal:real`; `betal:real`; `md:real`;
    cmpt_tm `SL1:(B->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk";
          v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
          cmpt_tm `CSL:(cmpt_gll->complex)->bool`;
          cmpt_tm `SL1:(B->bool)->bool`; v "ph"]) CMP_UPPER_UNSTABLE;
      CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s"; v "Uk";
          v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
          cmpt_tm `CSL:(cmpt_gll->complex)->bool`;
          cmpt_tm `SL1:(B->bool)->bool`;
          `cbd_convolution (l:B ring) ph' ph2'`]) CMP_UPPER_UNSTABLE] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:cmpt_gll->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`]
      (INST_TYPE [`:B`,`:A`] ANN_COMP_CLASS)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CMPT_USE (fun v -> [v "Ul"; cmpt_tm `SL:(B->bool)->bool`;
        v "Ml"; v "xil"; v "md"; cmpt_tm `SL1:(B->bool)->bool`;
        v "ph"; v "ph'"; v "alphal"; v "betal"; v "s0l"; v "tbv"; v "w"])) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    X_GEN_TAC `w:cmpt_gll->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`]
      (INST_TYPE [`:B`,`:A`] ANN_COMP_CLASS)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CMPT_USE (fun v -> [v "Ul"; cmpt_tm `SL:(B->bool)->bool`;
        v "Ml"; v "xil"; v "md"; cmpt_tm `SL1:(B->bool)->bool`;
        `cbd_level_unit (l:B ring) Ul pa2`; v "ph2'"; v "alphal";
        v "betal"; v "s0l"; v "tbv"; v "w"])) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

(* The members of cbd_norm_characters are Hecke characters of the modulus    *)
(* of xil (ORB_XI_MODULUS).                                                  *)

let CMPT_NORM_CHARACTER = prove
 (cmpt_stmt (cmpt_hcv @ ["xc"])
  `HC /\ xc IN XIS ==> hecke_character (k:A ring) xc /\ has_modulus k xc md`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o
      GEN_REWRITE_RULE RAND_CONV [cbd_norm_characters]) THEN
    SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC ORB_XI_MODULUS THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `h:A->B`; `sg:B->B`; `xil:cmpt_adl->complex`] THEN
    ASM_REWRITE_TAC[]]);;

(* The lower term for a scalar cs by which the two lower companions act on   *)
(* the class of a table tbw (central character xc of XIS).                   *)

let CMPT_LOWER_TERM_GEN = prove
 (cmpt_stmt (cmpt_hcv @
    ["s1";"f";"fy";"fa2";"fe2";"vk";"xc";"tbw";"cs"])
  `HC /\ s SUBSET s1 /\
   cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f /\
   cbd_test_fn k (cbd_ktypes k) Uk s1 fy /\
   cbd_test_fn k (cbd_ktypes k) Uk s1 fe2 /\
   fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\ LUKK /\
   (xc:cmpt_adk->complex) IN XIS /\
   (!w. w IN CSW ==> conv_op k fy w = (\x. cs * conv_op k f w x)) /\
   (!w. w IN CSW
        ==> conv_op k fe2 w =
            (\x. cs * conv_op k (cbd_level_unit k Uk fa2) w x))
   ==> conv_trace_on k CSW (cbd_convolution k fy fe2) =
       (cs pow 2 * Cx vk * SND(SND (tbw:cmpt_tbk)) fa2) *
       conv_trace_on k CSW f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `cbd_level (k:A ring) s1 Uk` ASSUME_TAC THENL
   [MATCH_MP_TAC CMPT_LEVEL_OVER THEN
    MAP_EVERY EXISTS_TAC [`s:(A->bool)->bool`; `f:cmpt_glk->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cbd_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f /\
    cbd_test_fn k (cbd_ktypes k) Uk s1 (cbd_convolution k fy fe2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN] THEN
    CMPT_MP ["k";"xc";"Uk";"s1";"fy";"fe2"] STF_CONVOLUTION THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CMPT_COMPANION_PRODUCT_TRACE THEN
  MAP_EVERY EXISTS_TAC
   [`alphak:real`; `betak:real`; `md:real`; `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The lower term on EVERY class over k (ANN_LOWER_SCALAR): the scalar       *)
(* LSC of the formal lift of its table.                                      *)

let cmpt_lower_vars =
  ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";"f";"ph'";"fy";
   "pa2";"pf2";"fa2";"ff2";"ph2'";"fe2";"vk";"xc";"tbw"];;

let CMPT_LOWER_TERM = prove
 (cmpt_stmt (cmpt_hcv @ cmpt_lower_vars)
  `HC /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 ph /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
   cbd_lower_companion (k,l) h sg a s1 pa pf psl fa fq fs ph f ph' fy /\
   cbd_test_fn k (cbd_ktypes k) Uk s1 fy /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 (cbd_level_unit l Ul pa2) /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (cbd_level_unit k Uk fa2) /\
   cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL fa2 ff2 INDK
     (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2 /\
   cbd_test_fn k (cbd_ktypes k) Uk s1 fe2 /\
   fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\ LUKK /\
   (xc:cmpt_adk->complex) IN XIS
   ==> conv_trace_on k CSW (cbd_convolution k fy fe2) =
       (LSC pow 2 * Cx vk * SND(SND (tbw:cmpt_tbk)) fa2) *
       conv_trace_on k CSW f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC CMPT_LOWER_TERM_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `Ul:cmpt_gll->bool`;
    `alphak:real`; `betak:real`; `nuzk:(cmpt_adk)measure_space`;
    `omegak:cmpt_adk->bool`; `alphal:real`; `betal:real`;
    `s0l:cmpt_gll->bool`; `nuzl:(cmpt_adl)measure_space`;
    `omegal:cmpt_adl->bool`; `xil:cmpt_adl->complex`; `md:real`;
    `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `w:cmpt_glk->complex` THEN DISCH_TAC THENL
   [CMPT_USE (fun v -> map v (cmpt_hcv_short @
       ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";"f";"ph'";"fy";
        "alphak";"betak";"s0k";"xc";"md";"tbw"]) @
       [`cbd_weight_type (l:B ring) (&0)`; v "w"]) ANN_LOWER_SCALAR;
    CMPT_USE (fun v -> map v (cmpt_hcv_short @ ["M";"a";"s1";"pa2";"pf2"]) @
       [cmpt_tm `INDL:(B->bool)->cmpt_gpl->complex`; v "fa2"; v "ff2";
        cmpt_tm `INDK:(A->bool)->cmpt_gpk->complex`;
        `cbd_level_unit (l:B ring) Ul pa2`;
        `cbd_level_unit (k:A ring) Uk fa2`; v "ph2'"; v "fe2";
        v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "tbw";
        `cbd_weight_type (l:B ring) (&0)`; v "w"]) ANN_LOWER_SCALAR] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* The lower term on a class whose table tbw lifts to a table tbv of a       *)
(* nonzero class space over l (ANN_LOWER_CLASS): the scalar of tbv.          *)

let CMPT_LOWER_TERM_OVER = prove
 (cmpt_stmt (cmpt_hcv @ cmpt_lower_vars @ ["tbv"])
  `HC /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 ph /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
   cbd_lower_companion (k,l) h sg a s1 pa pf psl fa fq fs ph f ph' fy /\
   cbd_test_fn k (cbd_ktypes k) Uk s1 fy /\
   cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 (cbd_level_unit l Ul pa2) /\
   cbd_pure_test_fn k (cbd_ktypes k) Uk s1 (cbd_level_unit k Uk fa2) /\
   cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL fa2 ff2 INDK
     (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk fa2) ph2' fe2 /\
   cbd_test_fn k (cbd_ktypes k) Uk s1 fe2 /\
   fa2 IN cbd_arch_algebra k (cbd_ktypes k) /\ LUKK /\
   (xc:cmpt_adk->complex) IN XIS /\
   ~(CSL SUBSET {(\z:cmpt_gll. Cx(&0))}) /\
   cbd_table_lift (k,l) h sg (cbd_ktypes k) (cbd_ktypes l) SL tbw tbv
   ==> conv_trace_on k CSW (cbd_convolution k fy fe2) =
       (cbd_comp_scalar l (h a) tbv pow 2 * Cx vk *
        SND(SND (tbw:cmpt_tbk)) fa2) *
       conv_trace_on k CSW f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC CMPT_LOWER_TERM_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `h:A->B`; `sg:B->B`; `u:A->bool`; `Ul:cmpt_gll->bool`;
    `alphak:real`; `betak:real`; `nuzk:(cmpt_adk)measure_space`;
    `omegak:cmpt_adk->bool`; `alphal:real`; `betal:real`;
    `s0l:cmpt_gll->bool`; `nuzl:(cmpt_adl)measure_space`;
    `omegal:cmpt_adl->bool`; `xil:cmpt_adl->complex`; `md:real`;
    `s1:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  X_GEN_TAC `w:cmpt_glk->complex` THEN DISCH_TAC THENL
   [CMPT_USE (fun v -> map v (cmpt_hcv_short @
       ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";"f";"ph'";"fy";
        "alphak";"betak";"s0k";"xc";"md";"alphal";"betal";"s0l";"xil";"md";
        "tbw";"tbv";"w"])) ANN_LOWER_CLASS;
    CMPT_USE (fun v -> map v (cmpt_hcv_short @ ["M";"a";"s1";"pa2";"pf2"]) @
       [cmpt_tm `INDL:(B->bool)->cmpt_gpl->complex`; v "fa2"; v "ff2";
        cmpt_tm `INDK:(A->bool)->cmpt_gpk->complex`;
        `cbd_level_unit (l:B ring) Ul pa2`;
        `cbd_level_unit (k:A ring) Uk fa2`; v "ph2'"; v "fe2"] @
       map v ["alphak";"betak";"s0k";"xc";"md";"alphal";"betal";"s0l";
              "xil";"md";"tbw";"tbv";"w"]) ANN_LOWER_CLASS] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The six leaf lemmas CMP_CLASS_ARCH_MULTIPLICATIVE, CMP_CLASS_ARCH_FLAT,   *)
(* CMP_TABLE_TRIVIAL_KTYPE, CMPT_FLAT_ACCEPTED, CMPT_PART_FLAT,              *)
(* CMPT_CENTRAL_LOWER are theorems of FLT/cbd_cmp_tables_leaves.ml (there    *)
(* written out, without the abbreviations of this file).                     *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Admissible pairs. ADM: a pure pair over s1 (a set containing s and the    *)
(* primes of a) with its data: an accepted factor over l and its designated  *)
(* partner, matching components at the primes of s1, the Iwahori units at u, *)
(* spherical components with designated partners at the primes outside s.    *)
(* Such a pair has a lower companion (CMP_LOWER_EXISTS), and the identity of *)
(* the separation in n applies to it and the pair of the level units.        *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "ADM"
 `s SUBSET s1 /\
  cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul
    (cbd_primes_above (k:A ring,l) h s1) ph /\
  cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
  is_unit_factorization l (cbd_primes_above (k,l) h s1) ph pa pf psl /\
  is_unit_factorization k s1 f fa fq fs /\
  pa IN cbd_arch_accepted l /\
  cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
  (!p. p IN s1
       ==> are_matching_local (k,l) h p sg
             (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
  (!Q. Q IN prime_fibre (k,l) h u ==> psl Q = cbd_regular_iwahori l Q 0) /\
  fs u =
  (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
          (extension_degree (k,l) h - 1)) *
       cbd_regular_iwahori k u 0 x) /\
  (!p. p IN s1 /\ ~(p IN s)
       ==> (!Q. Q IN prime_fibre (k,l) h p
                ==> psl Q IN cbd_local_spherical l Q) /\
           cbd_local_partner (k,l) h sg p
             (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
  (!p. p IN cbd_ann_primes k a ==> p IN s1)`;;

let cmpt_admv = ["s1";"ph";"f";"pa";"pf";"psl";"fa";"fq";"fs"];;

(* The chosen tables of the classes of both sides, the sets of classes over  *)
(* k, and the factors by which the terms of the identity differ from the     *)
(* traces of the pure functions (CMPT_UPPER_TERM, CMPT_LOWER_TERM).          *)

cmpt_macro "TABL"
 `\(cv:(cmpt_gll->complex)->bool).
     @tb:cmpt_tbl. FST(SND tb) IN cbd_ktypes (l:B ring) /\
                   cv = cbd_class_space l s0l xil Ul
                          (cbd_primes_above (k:A ring,l) h s)
                          (cbd_ktypes l) tb`;;
cmpt_macro "TABK"
 `\(xc:cmpt_adk->complex) (cy:(cmpt_glk->complex)->bool).
     @tb:cmpt_tbk. FST(SND tb) IN cbd_ktypes (k:A ring) /\
                   cy = cbd_class_space k s0k xc Uk s (cbd_ktypes k) tb`;;
cmpt_macro "CLSK"
 `\(xc:cmpt_adk->complex). cbd_classes (k:A ring) s0k xc Uk s (cbd_ktypes k)`;;
cmpt_macro "LSCF"
 `\(tbw:cmpt_tbk).
     cbd_comp_scalar (l:B ring) ((h:A->B) a)
       (formal_base_change (k:A ring,l) h complex_ring (FST tbw),
        cbd_weight_type l (&0),
        (\pb. SND(SND tbw)
               (if real_infinite_places k = {}
                then cbd_split_arch_partner (k,l) h sg pb
                else cbd_real_arch_partner (k,l) h sg pb)))`;;
cmpt_macro "KU"
 `\(cv:(cmpt_gll->complex)->bool).
     cbd_comp_scalar (l:B ring) ((h:A->B) a)
       ((TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv) pow 2 *
     Cx vl * SND(SND(TABL cv)) pa2`;;
cmpt_macro "KL"
 `\(xc:cmpt_adk->complex) (cy:(cmpt_glk->complex)->bool).
     (LSCF:cmpt_tbk->complex)
       ((TABK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->cmpt_tbk)
        xc cy) pow 2 *
     Cx vk *
     SND(SND(TABK xc cy))
      ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2)`;;

(* The designated partner at infinity (LS_K3, CR_ARCH_PARTNER) in one form.  *)

let CMPT_ARCH_PARTNER = prove
 (cmpt_stmt ["k";"l";"h";"sg";"pa"]
  `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
   real_infinite_places l = {} /\ cbd_arch_kind (k,l) h /\
   pa IN cbd_arch_accepted l
   ==> cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa (PART pa) /\
       PART pa IN cbd_arch_algebra k (cbd_ktypes k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_arch_kind] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                  `pa:cmpt_gil->complex`] LS_K3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
    SUBGOAL_THEN `~(real_infinite_places (k:A ring) = {})` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [cbd_arch_accepted]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                  `pa:cmpt_gil->complex`] CR_ARCH_PARTNER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]]]);;

(* A prime above a prime outside s is not above s.                           *)

let CMPT_PRIME_ABOVE_OUTSIDE = prove
 (`!(k:A ring) (l:B ring) h s p Q.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     (!q. q IN s ==> prime_ideal (ring_of_integers k) q /\
                     ~(q = {ring_0 k})) /\
     prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
     ~(p IN s) /\ Q IN prime_fibre (k,l) h p
     ==> ~(Q IN cbd_primes_above (k,l) h s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->bool` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:A->bool` STRIP_ASSUME_TAC) MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `Q:B->bool`]
    PRIME_FIBRE_MEMBER) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:A->bool`; `Q:B->bool`]
    PRIME_FIBRE_MEMBER) THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

(* The indicators of the local groups of the two levels at a prime outside   *)
(* s are the units, and the units are designated partners (GPS_LEVEL_LOCAL,  *)
(* LP_PARTNER_UNIT).                                                         *)

let CMPT_UNIT_PARTNER = prove
 (cmpt_stmt (cmpt_hcv @ ["p"])
  `HC /\ prime_ideal (ring_of_integers (k:A ring)) p /\
   ~(p = {ring_0 k}) /\ ~(p IN s)
   ==> (!Q. Q IN prime_fibre (k,l:B ring) h p
            ==> INDL Q IN cbd_local_spherical l Q) /\
       cbd_local_partner (k,l) h sg p
         (cbd_fibre_tensor (k,l) h p INDL) (INDK p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
        ==> ramification_index
              (ring_of_integers k,ring_of_integers l) h Q = 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_comparison_levels] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "cbd_comparison_levels")) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
        ==> IMAGE (local_at l Q) Ul = local_integral_set l Q`
  ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC GPS_LEVEL_LOCAL THEN
    EXISTS_TAC (cmpt_tm `SL:(B->bool)->bool`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] PRIME_FIBRE_MEMBER) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC CMPT_PRIME_ABOVE_OUTSIDE THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (local_at (k:A ring) p) Uk = local_integral_set k p`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GPS_LEVEL_LOCAL THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
    LP_PARTNER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm `cbd_fibre_tensor (k:A ring,l:B ring) h p INDL =
             cbd_fibre_tensor (k,l) h p
               (\Q x. if x IN local_integral_set l Q
                      then Cx(&1) else Cx(&0))`)
  SUBST1_TAC THENL
   [MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

(* The primes above a finite set of nonzero primes.                          *)

let CMPT_PRIMES_ABOVE_FINITE = prove
 (`!(k:A ring) (l:B ring) h s1.
     number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
     FINITE s1 /\
     (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\
                      ~(p = {ring_0 k}))
     ==> FINITE(cbd_primes_above (k,l) h s1) /\
         (!Q. Q IN cbd_primes_above (k,l) h s1
              ==> prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[cbd_primes_above] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; SIMPLE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_PRIME_FIBRE THEN ASM_SIMP_TAC[RING_OF_INTEGERS];
    REWRITE_TAC[IN_UNIONS; SIMPLE_IMAGE; EXISTS_IN_IMAGE] THEN
    X_GEN_TAC `Q:B->bool` THEN
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `Q:B->bool`] PRIME_FIBRE_MEMBER) THEN
    ASM_SIMP_TAC[]]);;

(* The pair of the level units of an accepted factor pa2 and its designated  *)
(* partner over s1, with a lower companion (CMP_LOWER_EXISTS).               *)

let CMPT_LEVEL_UNIT_PAIR = prove
 (cmpt_stmt (cmpt_hcv @ ["M";"a";"s1";"pa2"])
  `HC /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   s SUBSET s1 /\ FINITE s1 /\
   (!p. p IN s1 ==> prime_ideal (ring_of_integers k) p /\
                    ~(p = {ring_0 k})) /\
   (!p. p IN cbd_ann_primes k a ==> p IN s1) /\
   pa2 IN cbd_arch_accepted l
   ==> PART pa2 IN cbd_arch_algebra k (cbd_ktypes k) /\
       cbd_pure_test_fn l (cbd_ktypes l) Ul SL1 (cbd_level_unit l Ul pa2) /\
       cbd_pure_test_fn k (cbd_ktypes k) Uk s1
         (cbd_level_unit k Uk (PART pa2)) /\
       ?pf2 ff2 ph2' fe2.
          cbd_lower_companion (k,l) h sg a s1 pa2 pf2 INDL (PART pa2) ff2 INDK
            (cbd_level_unit l Ul pa2) (cbd_level_unit k Uk (PART pa2))
            ph2' fe2 /\
          cbd_test_fn l (cbd_ktypes l) Ul SL1 ph2' /\
          cbd_test_fn k (cbd_ktypes k) Uk s1 fe2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [cbd_arch_accepted]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  CMPT_MP ["k";"l";"h";"sg";"pa2"] CMPT_ARCH_PARTNER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s1:(A->bool)->bool`]
    CMPT_PRIMES_ABOVE_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; cmpt_tm `SL:(B->bool)->bool`; `Ul:cmpt_gll->bool`;
    cmpt_tm `SL1:(B->bool)->bool`; `pa2:cmpt_gil->complex`]
   (INST_TYPE [`:B`,`:A`] STF_LEVEL_UNIT_PURE_EXTEND)) THEN
  ASM_SIMP_TAC[CBD_PRIMES_ABOVE_MONO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CMPT_X_CHOOSE "pf2")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `Uk:cmpt_glk->bool`;
    `s1:(A->bool)->bool`;
    cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`]
   STF_LEVEL_UNIT_PURE_EXTEND) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CMPT_X_CHOOSE "ff2")) THEN
  CMPT_USE (fun v ->
     map v ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";"pa2";"pf2"] @
     [cmpt_tm `INDL:(B->bool)->cmpt_gpl->complex`;
      cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
      v "ff2"; cmpt_tm `INDK:(A->bool)->cmpt_gpk->complex`;
      `cbd_level_unit (l:B ring) Ul pa2`;
      cmpt_tm `cbd_level_unit (k:A ring) Uk
                 ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2)`])
    CMP_LOWER_EXISTS THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"p"]
      CMP_ANN_PRIMES_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CMPT_MP (cmpt_hcv @ ["p"]) CMPT_UNIT_PARTNER THEN
    ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:A->bool) IN cbd_ann_primes (k:A ring) a` THEN
    REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph2':cmpt_gll->complex`
   (X_CHOOSE_THEN `fe2:cmpt_glk->complex` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CMPT_EXISTS ["pf2";"ff2";"ph2'";"fe2"] THEN
  ASM_REWRITE_TAC[]);;

(* The identity of the separation in n for an admissible pair, in terms of   *)
(* the traces of the pair itself: the terms of the two companions' products  *)
(* are the traces of the pair times the factors KU and KL of the classes     *)
(* (CMPT_UPPER_TERM, CMPT_LOWER_TERM).                                       *)

let CMPT_ADM_IDENTITY = prove
 (cmpt_stmt (cmpt_hcv @ ["c1";"M";"a"] @ cmpt_admv @ ["pa2";"vl";"vk"])
  `HC /\ HYP /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   ADM /\ pa2 IN cbd_arch_accepted l /\ LULL /\ LUKK
   ==> family_summable (CLSL:((cmpt_gll->complex)->bool)->bool)
         (\cv. (KU:((cmpt_gll->complex)->bool)->complex) cv *
               twisted_conv_trace_on l SGI cv ph) /\
       (!xc. (xc:cmpt_adk->complex) IN XIS
             ==> family_summable (CLSK xc)
                   (\cy. KL xc cy * conv_trace_on k cy f)) /\
       family_sum CLSL (\cv. KU cv * twisted_conv_trace_on l SGI cv ph) =
       c1 * vsum XIS
              (\xc. family_sum (CLSK xc)
               (\cy. KL xc cy * conv_trace_on k cy f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";"pa";"pf";"psl";
           "fa";"fq";"fs";"ph";"f"] CMP_LOWER_EXISTS THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"p"]
      CMP_ANN_PRIMES_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph':cmpt_gll->complex`
   (X_CHOOSE_THEN `fy:cmpt_glk->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\
    (!p. p IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) p /\
                     ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f` THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CMPT_MP (cmpt_hcv @ ["M";"a";"s1";"pa2"]) CMPT_LEVEL_UNIT_PAIR THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(CMPT_X_CHOOSE_THEN "pf2" (CMPT_X_CHOOSE_THEN "ff2"
   (CMPT_X_CHOOSE_THEN "ph2'" (CMPT_X_CHOOSE_THEN "fe2"
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(pa2:cmpt_gil->complex) IN cbd_arch_algebra (l:B ring)
                                            (cbd_ktypes l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(pa2:cmpt_gil->complex) IN cbd_arch_accepted (l:B ring)` THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!cv. cv IN (CLSL:((cmpt_gll->complex)->bool)->bool)
           ==> twisted_conv_trace_on (l:B ring) SGI cv
                 (cbd_convolution l (ph':cmpt_gll->complex) ph2') =
               (KU:((cmpt_gll->complex)->bool)->complex) cv *
               twisted_conv_trace_on l SGI cv ph`)
  ASSUME_TAC THENL
   [X_GEN_TAC `cv:(cmpt_gll->complex)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `s0l:cmpt_gll->bool`; `xil:cmpt_adl->complex`;
      `Ul:cmpt_gll->bool`; cmpt_tm `SL:(B->bool)->bool`;
      `cv:(cmpt_gll->complex)->bool`]
     (INST_TYPE [`:B`,`:A`] CMPT_CLASS_CHOICE)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM o CONJUNCT1)) THEN
    CMPT_USE (fun v ->
       map v (cmpt_hcv @ ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";
                          "f";"ph'";"fy";"pa2";"pf2"]) @
       [cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
        v "ff2"; v "ph2'"; v "fe2"; v "vl";
        cmpt_tm `(TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv`])
      CMPT_UPPER_TERM THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!xc cy. (xc:cmpt_adk->complex) IN XIS /\
              cy IN
              (CLSK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->bool)
              xc
              ==> conv_trace_on (k:A ring) cy
                    (cbd_convolution k (fy:cmpt_glk->complex) fe2) =
                  (KL:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->
                      complex)
                  xc cy * conv_trace_on k cy f`)
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`xc:cmpt_adk->complex`; `cy:(cmpt_glk->complex)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0k:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
      `Uk:cmpt_glk->bool`; `s:(A->bool)->bool`;
      `cy:(cmpt_glk->complex)->bool`] CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM o CONJUNCT1)) THEN
    CMPT_USE (fun v ->
       map v (cmpt_hcv @ ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";
                          "f";"ph'";"fy";"pa2";"pf2"]) @
       [cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
        v "ff2"; v "ph2'"; v "fe2"; v "vk"; v "xc";
        cmpt_tm `(TABK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->
                       cmpt_tbk) xc cy`])
      CMPT_LOWER_TERM THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  W(fun gl -> let v = cmpt_fv gl in
    FIRST_X_ASSUM(MP_TAC o SPECL
     (map v ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";"f";"ph'";"fy";
             "pa2";"pf2"] @
      [cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
       v "ff2"; v "ph2'"; v "fe2"]) o
     check (fun th -> is_forall(concl th) &&
              fst(dest_var(fst(dest_forall(concl th)))) = "M"))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC USUMMABLE_EQ_ON_SET THEN
    EXISTS_TAC
     (cmpt_tm `\cv. twisted_conv_trace_on (l:B ring) SGI cv
                      (cbd_convolution l (ph':cmpt_gll->complex) ph2')`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC USUMMABLE_EQ_ON_SET THEN
    EXISTS_TAC
     `\cy. conv_trace_on (k:A ring) cy
             (cbd_convolution k (fy:cmpt_glk->complex) fe2)` THEN
    ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS
     (cmpt_tm `family_sum (CLSL:((cmpt_gll->complex)->bool)->bool)
                (\cv. twisted_conv_trace_on (l:B ring) SGI cv
                       (cbd_convolution l (ph':cmpt_gll->complex) ph2'))`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Modifications of an admissible pair. ADM0: the clauses of ADM without the *)
(* one on the primes of a. The pair extends by units to a larger set of      *)
(* primes; its components are replaced at primes outside s and at infinity   *)
(* (STF_PURE_REPLACE on both sides).                                         *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "ADM0"
 `s SUBSET s1 /\
  cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul
    (cbd_primes_above (k:A ring,l) h s1) ph /\
  cbd_pure_test_fn k (cbd_ktypes k) Uk s1 f /\
  is_unit_factorization l (cbd_primes_above (k,l) h s1) ph pa pf psl /\
  is_unit_factorization k s1 f fa fq fs /\
  pa IN cbd_arch_accepted l /\
  cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa /\
  (!p. p IN s1
       ==> are_matching_local (k,l) h p sg
             (cbd_fibre_tensor (k,l) h p psl) (fs p)) /\
  (!Q. Q IN prime_fibre (k,l) h u ==> psl Q = cbd_regular_iwahori l Q 0) /\
  fs u =
  (\x. Cx(measure_value (local_haar k u) (cbd_iwahori k u) pow
          (extension_degree (k,l) h - 1)) *
       cbd_regular_iwahori k u 0 x) /\
  (!p. p IN s1 /\ ~(p IN s)
       ==> (!Q. Q IN prime_fibre (k,l) h p
                ==> psl Q IN cbd_local_spherical l Q) /\
           cbd_local_partner (k,l) h sg p
             (cbd_fibre_tensor (k,l) h p psl) (fs p))`;;

(* The convolution at infinity of a factor that vanishes on the group.       *)

let CMPT_ARCH_CONVOLUTION_ZERO = prove
 (`!(k:A ring) fa fb.
     number_field k /\
     (!y. y IN group_carrier(general_linear_group(infinite_adele_ring k))
          ==> fa y = Cx(&0))
     ==> !x. cbd_arch_convolution k fa fb x = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[cbd_arch_convolution] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP STFC_HAAR_ARCH) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [rand(rator(lhand w)); rand(lhand w)]
       MEASURE_INTEGRAL_ZERO_ON)) THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO]);;

(* The convolution of two accepted factors of l is accepted, and its         *)
(* designated partner is the convolution of the partners (both kinds).       *)

let CMPT_PART_CONV = prove
 (cmpt_stmt ["k";"l";"h";"sg";"pa";"pb"]
  `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\ number_field l /\
   real_infinite_places l = {} /\ cbd_arch_kind (k,l) h /\
   pa IN cbd_arch_accepted l /\ pb IN cbd_arch_accepted l
   ==> cbd_arch_convolution l pa pb IN cbd_arch_accepted l /\
       PART (cbd_arch_convolution l pa pb) =
       cbd_arch_convolution k (PART pa) (PART pb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:B`,`:A`] ANN_ARCH_CONVOLUTION_ACCEPTED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((pa:cmpt_gil->complex) IN cbd_arch_algebra (l:B ring) (cbd_ktypes l) /\
     arch_bi_invariant l pa) /\
    ((pb:cmpt_gil->complex) IN cbd_arch_algebra l (cbd_ktypes l) /\
     arch_bi_invariant l pb)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(pa:cmpt_gil->complex) IN cbd_arch_accepted (l:B ring)`;
      `(pb:cmpt_gil->complex) IN cbd_arch_accepted (l:B ring)`] THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `cbd_arch_kind (k:A ring,l:B ring) h` THEN
  REWRITE_TAC[cbd_arch_kind] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                  `pa:cmpt_gil->complex`; `pb:cmpt_gil->complex`]
      LS_K3_CONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
    SUBGOAL_THEN `~(real_infinite_places (k:A ring) = {})` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`;
                  `pa:cmpt_gil->complex`; `pb:cmpt_gil->complex`]
      CR_ARCH_PARTNER_CONV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]]]);;

(* The extension by units: the same pair over a larger set of primes.        *)

let CMPT_ADM_EXTEND = prove
 (cmpt_stmt (cmpt_hcv @ cmpt_admv @ ["s2"])
   (cmpt_imp
     `HC /\ ADM0 /\ FINITE (s2:(A->bool)->bool) /\ s1 SUBSET s2 /\
      (!p. p IN s2 ==> prime_ideal (ring_of_integers (k:A ring)) p /\
                       ~(p = {ring_0 k}))`
     (cmpt_exists ["psl2";"fs2"]
       (cmpt_rename ["s1","s2"; "psl","psl2"; "fs","fs2"]
         (cmpt_tm `ADM0:bool`)))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\
    (!p. p IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) p /\
                     ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f` THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A->bool) IN s1` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s2:(A->bool)->bool`]
    CMPT_PRIMES_ABOVE_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `?psl2:(B->bool)->cmpt_gpl->complex.
         (!Q. Q IN SL1 ==> psl2 Q = psl Q) /\
         (!Q. ~(Q IN SL1)
              ==> psl2 Q = (\x. if x IN local_integral_set (l:B ring) Q
                                then Cx(&1) else Cx(&0)))`)
   (X_CHOOSE_THEN `psl2:(B->bool)->cmpt_gpl->complex` STRIP_ASSUME_TAC)
  THENL
   [EXISTS_TAC
     (cmpt_tm
       `\Q. if Q IN SL1 then (psl:(B->bool)->cmpt_gpl->complex) Q
            else (\x. if x IN local_integral_set (l:B ring) Q
                      then Cx(&1) else Cx(&0))`) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?fs2:(A->bool)->cmpt_gpk->complex.
       (!p. p IN s1 ==> fs2 p = fs p) /\
       (!p. ~(p IN s1)
            ==> fs2 p = (\x. if x IN local_integral_set (k:A ring) p
                             then Cx(&1) else Cx(&0)))`
   (X_CHOOSE_THEN `fs2:(A->bool)->cmpt_gpk->complex` STRIP_ASSUME_TAC)
  THENL
   [EXISTS_TAC
     `\p. if p IN s1 then (fs:(A->bool)->cmpt_gpk->complex) p
          else (\x. if x IN local_integral_set (k:A ring) p
                    then Cx(&1) else Cx(&0))` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`psl2:(B->bool)->cmpt_gpl->complex`;
    `fs2:(A->bool)->cmpt_gpk->complex`] THEN
  SUBGOAL_THEN
   (cmpt_tm `!p Q. p IN s1 /\ Q IN prime_fibre (k:A ring,l:B ring) h p
                   ==> Q IN SL1`)
  (LABEL_TAC "in1") THENL
   [REWRITE_TAC[cbd_primes_above] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm `!p Q. p IN s2 /\ ~(p IN s1) /\
                   Q IN prime_fibre (k:A ring,l:B ring) h p
                   ==> ~(Q IN SL1)`)
  (LABEL_TAC "out1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s1:(A->bool)->bool`;
                   `p:A->bool`; `Q:B->bool`] CMPT_PRIME_ABOVE_OUTSIDE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN s1
        ==> cbd_fibre_tensor (k:A ring,l:B ring) h p psl2 =
            cbd_fibre_tensor (k,l) h p psl`
  (LABEL_TAC "t1") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN s2 /\ ~(p IN s1)
        ==> (!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
                 ==> psl2 Q IN cbd_local_spherical l Q) /\
            cbd_local_partner (k,l) h sg p
              (cbd_fibre_tensor (k,l) h p psl2) (fs2 p)`
  (LABEL_TAC "u2") THENL
   [X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`]
      LP_PARTNER_UNIT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
        GEN_REWRITE_RULE I [cbd_comparison_levels] o
        check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                         "cbd_comparison_levels")) THEN
      ASM_SMT_TAC[SUBSET];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `cbd_fibre_tensor (k:A ring,l:B ring) h p psl2 =
      cbd_fibre_tensor (k,l) h p
        (\Q x. if x IN local_integral_set l Q then Cx(&1) else Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN X_GEN_TAC `Q:B->bool` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(psl2:(B->bool)->cmpt_gpl->complex) Q =
        (\x. if x IN local_integral_set (l:B ring) Q
             then Cx(&1) else Cx(&0))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
      SUBGOAL_THEN
       `(fs2:(A->bool)->cmpt_gpk->complex) p =
        (\x. if x IN local_integral_set (k:A ring) p
             then Cx(&1) else Cx(&0))`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `s1:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC STF_PURE_TEST_FN_EXTEND THEN
    EXISTS_TAC (cmpt_tm `SL1:(B->bool)->bool`) THEN
    ASM_SIMP_TAC[CBD_PRIMES_ABOVE_MONO];
    MATCH_MP_TAC STF_PURE_TEST_FN_EXTEND THEN
    EXISTS_TAC `s1:(A->bool)->bool` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC STF_UNIT_FACT_EXTEND THEN
    MAP_EVERY EXISTS_TAC
     [cmpt_tm `SL1:(B->bool)->bool`; `psl:(B->bool)->cmpt_gpl->complex`] THEN
    ASM_SIMP_TAC[CBD_PRIMES_ABOVE_MONO];
    MATCH_MP_TAC STF_UNIT_FACT_EXTEND THEN
    MAP_EVERY EXISTS_TAC
     [`s1:(A->bool)->bool`; `fs:(A->bool)->cmpt_gpk->complex`] THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:A->bool) IN s1` THENL
     [ASM_SIMP_TAC[];
      REMOVE_THEN "u2" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[]];
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN (cmpt_tm `(Q:B->bool) IN SL1`) ASSUME_TAC THENL
     [USE_THEN "in1" MATCH_MP_TAC THEN EXISTS_TAC `u:A->bool` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:A->bool) IN s1` THENL
     [SUBGOAL_THEN
       `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
            ==> (psl2:(B->bool)->cmpt_gpl->complex) Q = psl Q`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      REMOVE_THEN "u2" (MP_TAC o SPEC `p:A->bool`) THEN
      ASM_REWRITE_TAC[]]]);;

(* The partner of an accepted factor is the designated one; both factors     *)
(* are in the algebras.                                                      *)

let CMPT_ADM_PARTNER = prove
 (cmpt_stmt ["k";"l";"h";"sg";"pa";"fa"]
  `cbd_cyclic_extension (k:A ring,l:B ring) h sg /\
   real_infinite_places l = {} /\ cbd_arch_kind (k,l) h /\
   pa IN cbd_arch_accepted l /\
   cbd_arch_partner (k,l) h sg (cbd_ktypes k) pa fa
   ==> fa = PART pa /\ fa IN cbd_arch_algebra k (cbd_ktypes k) /\
       pa IN cbd_arch_algebra l (cbd_ktypes l) /\ arch_bi_invariant l pa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [cbd_arch_accepted]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  CMPT_MP ["k";"l";"h";"sg";"pa"] CMPT_ARCH_PARTNER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm `(fa:cmpt_gik->complex) = PART (pa:cmpt_gil->complex)`)
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC CBD_ARCH_PARTNER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `cbd_ktypes (k:A ring)`;
      `pa:cmpt_gil->complex`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* The replacement of components: new factors at infinity (accepted, with    *)
(* its partner) and new components at the primes, equal to the old ones or   *)
(* spherical outside s, zero-preserving, with the clauses of ADM0 on the     *)
(* components: a pure pair with these data exists (STF_PURE_REPLACE).        *)

let cmpt_adm0_new =
  cmpt_rename ["ph","ph1"; "f","f1"; "pa","pa1"; "pf","pf1"; "psl","psl1";
               "fa","fa1"; "fq","ff1"; "fs","fs1"] (cmpt_tm `ADM0:bool`);;

let CMPT_ADM_REPLACE = prove
 (cmpt_stmt (cmpt_hcv @ cmpt_admv @ ["pa1";"fa1";"psl1";"fs1"])
   (mk_imp(mk_conj(cmpt_tm
     `HC /\ ADM0 /\ pa1 IN cbd_arch_accepted (l:B ring) /\
      cbd_arch_partner (k:A ring,l) h sg (cbd_ktypes k) pa1 fa1 /\
      ((!x. x IN GIL ==> pa x = Cx(&0))
       ==> (!x. x IN GIL ==> pa1 x = Cx(&0))) /\
      ((!x. x IN GIK ==> fa x = Cx(&0))
       ==> (!x. x IN GIK ==> fa1 x = Cx(&0))) /\
      (!Q. Q IN SL1
           ==> psl1 Q = psl Q \/
               ~(Q IN SL) /\ psl1 Q IN cbd_local_spherical l Q /\
               ((!x. x IN group_carrier
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers l) Q)))
                     ==> psl Q x = Cx(&0))
                ==> (!x. x IN group_carrier
                                (general_linear_group
                                  (fraction_ring
                                    (adic_completion_ring
                                       (ring_of_integers l) Q)))
                         ==> psl1 Q x = Cx(&0)))) /\
      (!p. p IN s1
           ==> fs1 p = fs p \/
               ~(p IN s) /\ fs1 p IN cbd_local_spherical k p /\
               ((!x. x IN group_carrier
                            (general_linear_group
                              (fraction_ring
                                (adic_completion_ring
                                   (ring_of_integers k) p)))
                     ==> fs p x = Cx(&0))
                ==> (!x. x IN group_carrier
                                (general_linear_group
                                  (fraction_ring
                                    (adic_completion_ring
                                       (ring_of_integers k) p)))
                         ==> fs1 p x = Cx(&0))))`,
     list_mk_conj(snd(chop_list 7 (conjuncts cmpt_adm0_new)))),
    cmpt_exists ["ph1";"f1";"pf1";"ff1"] cmpt_adm0_new)),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP ["k";"l";"h";"sg";"pa1";"fa1"] CMPT_ADM_PARTNER THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`l:B ring`; cmpt_tm `SL:(B->bool)->bool`; `Ul:cmpt_gll->bool`;
    cmpt_tm `SL1:(B->bool)->bool`; `ph:cmpt_gll->complex`;
    `pa:cmpt_gil->complex`] STF_PURE_REPLACE) THEN
  DISCH_THEN(CMPT_USE (fun v ->
    [v "pf"; v "psl"; v "pa1"; v "psl1"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph1:cmpt_gll->complex`
   (CMPT_X_CHOOSE_THEN "pf1" STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:(A->bool)->bool`; `Uk:cmpt_glk->bool`;
    `s1:(A->bool)->bool`; `f:cmpt_glk->complex`;
    `fa:cmpt_gik->complex`] STF_PURE_REPLACE) THEN
  DISCH_THEN(CMPT_USE (fun v ->
    [v "fq"; v "fs"; v "fa1"; v "fs1"])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:cmpt_glk->complex`
   (CMPT_X_CHOOSE_THEN "ff1" STRIP_ASSUME_TAC)) THEN
  CMPT_EXISTS ["ph1";"f1";"pf1";"ff1"] THEN ASM_REWRITE_TAC[]);;

(* The values of the formal base change of a triple.                         *)

let CMPT_FORMAL_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) h ev Q.
     FST(SND(formal_base_change (k,l) h complex_ring ev)) Q =
     satake_pow complex_ring
       (residue_degree (ring_of_integers k,ring_of_integers l) h Q)
       (FST(SND ev) {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q})
       (SND(SND ev)
          {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q}) /\
     SND(SND(formal_base_change (k,l) h complex_ring ev)) Q =
     SND(SND ev) {x | x IN ring_carrier(ring_of_integers k) /\ h x IN Q} pow
     residue_degree (ring_of_integers k,ring_of_integers l) h Q`,
  REWRITE_TAC[FORALL_PAIR_THM; formal_base_change; FST; SND;
              COMPLEX_RING_POW]);;

(* The Hecke step at a prime Q0 of l above a prime p of s1 outside s: the    *)
(* component at Q0 is convolved with the first power sum, the component at   *)
(* p with the power sum of the residue degree (LP_PARTNER_HECKE); the traces *)
(* are multiplied by the eigenvalue of the class at Q0 and by the value of   *)
(* the formal base change at Q0 (LP_POWER_SUM_SPHERICAL_CLASS).              *)

cmpt_macro "HQ0"
 `hecke_convolution
    (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) Q0)))
    (local_integral_set l Q0) complex_ring
    ((psl:(B->bool)->cmpt_gpl->complex) Q0) (cbd_hecke_power_sum l Q0 1)`;;
cmpt_macro "HP0"
 `hecke_convolution
    (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)))
    (local_integral_set k p) complex_ring
    ((fs:(A->bool)->cmpt_gpk->complex) p)
    (cbd_hecke_power_sum k p
       (residue_degree (ring_of_integers k,ring_of_integers (l:B ring)) h
                       Q0))`;;
cmpt_macro "PSL1"
 `\q:B->bool. if q = Q0 then (HQ0:cmpt_gpl->complex)
              else (psl:(B->bool)->cmpt_gpl->complex) q`;;
cmpt_macro "FS1"
 `\q:A->bool. if q = p then (HP0:cmpt_gpk->complex)
              else (fs:(A->bool)->cmpt_gpk->complex) q`;;

(* the clause of ADM0 on the primes outside s, among the assumptions *)
let cmpt_is_c11 th =
  let t = concl th in
  is_forall t &&
  (let b = snd(dest_forall t) in
   is_imp b && is_conj(lhand b) && is_neg(rand(lhand b)));;

let CMPT_HECKE_STEP = prove
 (cmpt_stmt (cmpt_hcv @ cmpt_admv @ ["Q0";"p"])
   (cmpt_imp
     `HC /\ ADM0 /\ Q0 IN prime_fibre (k:A ring,l:B ring) h p /\
      p IN s1 /\ ~(p IN s)`
     (cmpt_exists ["ph1";"f1";"pf1";"psl1";"ff1";"fs1"]
       (cmpt_conj
         (cmpt_rename ["ph","ph1"; "f","f1"; "pf","pf1"; "psl","psl1";
                       "fq","ff1"; "fs","fs1"] (cmpt_tm `ADM0:bool`))
         `(!cv. cv IN (CLSL:((cmpt_gll->complex)->bool)->bool)
                ==> twisted_conv_trace_on (l:B ring) SGI cv ph1 =
                    FST(SND(FST((TABL:((cmpt_gll->complex)->bool)->cmpt_tbl)
                                cv))) Q0 *
                    twisted_conv_trace_on l SGI cv ph) /\
          (!xc cy.
              (xc:cmpt_adk->complex) IN XIS /\
              cy IN
              (CLSK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->bool)
              xc
              ==> conv_trace_on (k:A ring) cy f1 =
                  FST(SND(formal_base_change (k,l:B ring) h complex_ring
                    (FST((TABK:(cmpt_adk->complex)->
                                ((cmpt_glk->complex)->bool)->cmpt_tbk)
                         xc cy)))) Q0 *
                  conv_trace_on k cy f)`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\
    (!q. q IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) q /\
                     ~(q = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f` THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) p /\ ~(p = {ring_0 k}) /\
    (u:A->bool) IN s1 /\ ~(u = p)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `Q0:B->bool`] PRIME_FIBRE_MEMBER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN (cmpt_tm `~((Q0:B->bool) IN SL) /\ Q0 IN SL1`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CMPT_PRIME_ABOVE_OUTSIDE THEN
      EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN
      REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
      REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:A->bool` o check cmpt_is_c11) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `(psl:(B->bool)->cmpt_gpl->complex) Q0 IN cbd_local_spherical l Q0 /\
    (fs:(A->bool)->cmpt_gpk->complex) p IN cbd_local_spherical (k:A ring) p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `cbd_local_partner (k:A ring,l:B ring) h sg p
        (cbd_fibre_tensor (k,l) h p psl) (fs p)` THEN
    REWRITE_TAC[cbd_local_partner] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre (k:A ring,l:B ring) h p
        ==> ramification_index
              (ring_of_integers k,ring_of_integers l) h Q = 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [cbd_comparison_levels] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "cbd_comparison_levels")) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `sg:B->B`; `p:A->bool`;
                `Q0:B->bool`; `1`; `psl:(B->bool)->cmpt_gpl->complex`;
                `(fs:(A->bool)->cmpt_gpk->complex) p`] LP_PARTNER_HECKE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `(\Q. if Q = Q0
           then hecke_convolution
                  (general_linear_group
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers (l:B ring)) Q)))
                  (local_integral_set l Q) complex_ring
                  ((psl:(B->bool)->cmpt_gpl->complex) Q)
                  (cbd_hecke_power_sum l Q 1)
           else psl Q) = PSL1`)
   (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `Q:B->bool` THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_local_partner] o
    check (fun th -> is_abs(rand(rand(rator(concl th)))))) THEN
  SUBGOAL_THEN
   `!q Q. q IN s1 /\ ~(q = p) /\ Q IN prime_fibre (k:A ring,l:B ring) h q
          ==> ~(Q = Q0)`
  (LABEL_TAC "k1") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:A->bool`;
                   `Q:B->bool`] PRIME_FIBRE_MEMBER) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!q. q IN s1 /\ ~(q = p)
          ==> cbd_fibre_tensor (k:A ring,l:B ring) h q PSL1 =
              cbd_fibre_tensor (k,l) h q psl`)
  (LABEL_TAC "k2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBD_FIBRE_TENSOR_EQ THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CMPT_USE (fun v -> map v (cmpt_hcv @ cmpt_admv) @
     [v "pa"; v "fa"; cmpt_tm `PSL1:(B->bool)->cmpt_gpl->complex`;
      cmpt_tm `FS1:(A->bool)->cmpt_gpk->complex`]) CMPT_ADM_REPLACE THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(Q:B->bool) = Q0` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[HECKE_CONVOLUTION_LZERO;
                   STF_LOCAL_INTEGRAL_SET_SUBGROUP];
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(q:A->bool) = p` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[HECKE_CONVOLUTION_LZERO;
                   STF_LOCAL_INTEGRAL_SET_SUBGROUP];
      X_GEN_TAC `q:A->bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(q:A->bool) = p` THENL
       [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~((Q:B->bool) = Q0)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `(q:A->bool) = p` THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[];
        SUBGOAL_THEN
         `!Q. Q IN prime_fibre (k:A ring,l:B ring) h q ==> ~(Q = Q0)`
        ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph1:cmpt_gll->complex`
   (X_CHOOSE_THEN `f1:cmpt_glk->complex`
     (CMPT_X_CHOOSE_THEN "pf1" (CMPT_X_CHOOSE_THEN "ff1"
        STRIP_ASSUME_TAC)))) THEN
  CMPT_EXISTS ["ph1";"f1";"pf1"] THEN
  EXISTS_TAC (cmpt_tm `PSL1:(B->bool)->cmpt_gpl->complex`) THEN
  CMPT_EXISTS ["ff1"] THEN
  EXISTS_TAC (cmpt_tm `FS1:(A->bool)->cmpt_gpk->complex`) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `cbd_test_fn (l:B ring) (cbd_ktypes l) Ul SL1 ph /\
      cbd_test_fn l (cbd_ktypes l) Ul SL1 ph1 /\
      cbd_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f /\
      cbd_test_fn k (cbd_ktypes k) Uk s1 f1`)
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `cv:(cmpt_gll->complex)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `s0l:cmpt_gll->bool`; `xil:cmpt_adl->complex`;
      `Ul:cmpt_gll->bool`; cmpt_tm `SL:(B->bool)->bool`;
      `cv:(cmpt_gll->complex)->bool`] CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM o CONJUNCT1)) THEN
    CMPT_USE (fun v ->
      [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul";
       cmpt_tm `SL:(B->bool)->bool`;
       cmpt_tm `(TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv`;
       cmpt_tm `SL1:(B->bool)->bool`; cmpt_tm `SL1:(B->bool)->bool`;
       v "ph"; v "ph1";
       cmpt_tm `FST(SND(FST((TABL:((cmpt_gll->complex)->bool)->cmpt_tbl)
                            cv))) (Q0:B->bool)`;
       cmpt_tm `SGI:B->B`]) CMPT_TWISTED_TRACE_SCALAR THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s";
            v "Uk"; v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
            v "cv"; cmpt_tm `SL1:(B->bool)->bool`; v "ph"])
          CMP_UPPER_UNSTABLE;
        CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s";
            v "Uk"; v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
            v "cv"; cmpt_tm `SL1:(B->bool)->bool`; v "ph1"])
          CMP_UPPER_UNSTABLE] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:cmpt_gll->complex` THEN DISCH_TAC THEN
      W(fun gl -> let v = cmpt_fv gl in
        let tb = cmpt_tm
          `(TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv` in
        MP_TAC(ISPECL
         [v "l"; v "Q0"; `1`; v "alphal"; v "betal"; v "s0l"; v "xil";
          v "md"; v "Ul"; cmpt_tm `SL:(B->bool)->bool`;
          cmpt_fst(cmpt_fst tb); cmpt_fst(cmpt_snd(cmpt_fst tb));
          cmpt_snd(cmpt_snd(cmpt_fst tb)); cmpt_fst(cmpt_snd tb);
          cmpt_snd(cmpt_snd tb); cmpt_tm `SL1:(B->bool)->bool`;
          v "ph"; v "pa"; v "pf"; v "psl"; v "ph1"; v "pf1"; v "w"]
         LP_POWER_SUM_SPHERICAL_CLASS)) THEN
      ASM_REWRITE_TAC[PAIR; SATAKE_POW_COMPLEX_CLAUSES] THEN
      DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC
     [`xc:cmpt_adk->complex`; `cy:(cmpt_glk->complex)->bool`] THEN
    STRIP_TAC THEN
    CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0k:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
      `Uk:cmpt_glk->bool`; `s:(A->bool)->bool`;
      `cy:(cmpt_glk->complex)->bool`] CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM o CONJUNCT1)) THEN
    CMPT_USE (fun v ->
      [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "Uk";
       v "s";
       cmpt_tm `(TABK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->
                      cmpt_tbk) xc cy`;
       v "s1"; v "s1"; v "f"; v "f1";
       cmpt_tm `FST(SND(formal_base_change (k:A ring,l:B ring) h
                  complex_ring
                  (FST((TABK:(cmpt_adk->complex)->
                             ((cmpt_glk->complex)->bool)->cmpt_tbk)
                       xc cy)))) (Q0:B->bool)`])
      CMPT_CONV_TRACE_SCALAR THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `w:cmpt_glk->complex` THEN DISCH_TAC THEN
    W(fun gl -> let v = cmpt_fv gl in
      let tb = cmpt_tm
        `(TABK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->cmpt_tbk)
         xc cy` in
      MP_TAC(ISPECL
       [v "k"; v "p";
        `residue_degree (ring_of_integers (k:A ring),
                         ring_of_integers (l:B ring)) h Q0`;
        v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "Uk"; v "s";
        cmpt_fst(cmpt_fst tb); cmpt_fst(cmpt_snd(cmpt_fst tb));
        cmpt_snd(cmpt_snd(cmpt_fst tb)); cmpt_fst(cmpt_snd tb);
        cmpt_snd(cmpt_snd tb); v "s1";
        v "f"; v "fa"; v "fq"; v "fs"; v "f1"; v "ff1"; v "w"]
       LP_POWER_SUM_SPHERICAL_CLASS)) THEN
    ASM_REWRITE_TAC[PAIR; CMPT_FORMAL_BASE_CHANGE] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* The step at infinity on one field: if the factor at infinity of a pure    *)
(* function is convolved with fb (same components at the primes), then the   *)
(* function acts on a nonzero class space by the character at fb times the   *)
(* old action (STF_CLASS_ARCH_FACTOR, CMP_CLASS_ARCH_MULTIPLICATIVE).        *)

let CMPT_ARCH_ACTION = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"md";"lev";"s";"tb";"s1";
             "f";"fa";"fq";"fs";"f1";"fb";"ff1";"v"]
  `KONE /\ ~(CSK SUBSET {(\z:cmpt_glk. Cx(&0))}) /\
   is_unit_factorization (k:A ring) s1 f fa fq fs /\
   is_unit_factorization k s1 f1 (cbd_arch_convolution k fa fb) ff1 fs /\
   fa IN cbd_arch_algebra k (cbd_ktypes k) /\
   fb IN cbd_arch_algebra k (cbd_ktypes k) /\
   cbd_arch_convolution k fa fb IN cbd_arch_algebra k (cbd_ktypes k) /\
   v IN CSK
   ==> conv_op k f1 v = (\x. SND(SND (tb:cmpt_tbk)) fb * conv_op k f v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CMPT_USE (fun w -> [w "k"; w "s0"; w "xc"; w "lev"; w "s";
      cmpt_fst(w "tb"); cmpt_fst(cmpt_snd(w "tb"));
      cmpt_snd(cmpt_snd(w "tb")); w "s1"; w "fs"; w "v"])
    STF_CLASS_ARCH_FACTOR THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:cmpt_glk->complex`) THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`f:cmpt_glk->complex`; `fa:cmpt_gik->complex`;
                  `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                      complex`] th) THEN
    MP_TAC(SPECL [`f1:cmpt_glk->complex`;
                  `cbd_arch_convolution (k:A ring) fa fb`;
                  `ff1:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->
                       complex`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CMPT_USE (fun w -> [w "k"; w "alpha"; w "beta"; w "s0"; w "xc"; w "lev";
      w "s"; cmpt_fst(w "tb"); cmpt_fst(cmpt_snd(w "tb"));
      cmpt_snd(cmpt_snd(w "tb")); w "fa"; w "fb"])
    CMP_CLASS_ARCH_MULTIPLICATIVE THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:cmpt_glk` THEN
  ASM_CASES_TAC
   `(x:cmpt_glk) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  THENL
   [ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[conv_op; COMPLEX_MUL_RZERO]]);;

(* The step at infinity: the factor over l is convolved with an accepted     *)
(* factor pb, the factor over k with the designated partner of pb            *)
(* (CMPT_PART_CONV); the traces are multiplied by the characters of the      *)
(* classes at pb and at the partner of pb.                                   *)

let CMPT_ARCH_STEP = prove
 (cmpt_stmt (cmpt_hcv @ cmpt_admv @ ["pb"])
   (cmpt_imp
     `HC /\ ADM0 /\ pb IN cbd_arch_accepted (l:B ring)`
     (cmpt_exists ["ph1";"f1";"pa1";"pf1";"fa1";"ff1"]
       (cmpt_conj
         (cmpt_rename ["ph","ph1"; "f","f1"; "pa","pa1"; "pf","pf1";
                       "fa","fa1"; "fq","ff1"] (cmpt_tm `ADM0:bool`))
         `(!cv. cv IN (CLSL:((cmpt_gll->complex)->bool)->bool)
                ==> twisted_conv_trace_on (l:B ring) SGI cv ph1 =
                    SND(SND((TABL:((cmpt_gll->complex)->bool)->cmpt_tbl)
                            cv)) pb *
                    twisted_conv_trace_on l SGI cv ph) /\
          (!xc cy.
              (xc:cmpt_adk->complex) IN XIS /\
              cy IN
              (CLSK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->bool)
              xc
              ==> conv_trace_on (k:A ring) cy f1 =
                  SND(SND((TABK:(cmpt_adk->complex)->
                                ((cmpt_glk->complex)->bool)->cmpt_tbk)
                          xc cy))
                   ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pb) *
                  conv_trace_on k cy f)`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP ["k";"l";"h";"sg";"pa";"fa"] CMPT_ADM_PARTNER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  CMPT_MP ["k";"l";"h";"sg";"pa";"pb"] CMPT_PART_CONV THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((pb:cmpt_gil->complex) IN cbd_arch_algebra (l:B ring) (cbd_ktypes l) /\
     arch_bi_invariant l pb) /\
    (cbd_arch_convolution l pa pb IN cbd_arch_algebra l (cbd_ktypes l) /\
     arch_bi_invariant l (cbd_arch_convolution l pa pb))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(pb:cmpt_gil->complex) IN cbd_arch_accepted (l:B ring)`;
      `cbd_arch_convolution (l:B ring) pa pb IN cbd_arch_accepted l`] THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg";
      `cbd_arch_convolution (l:B ring) pa pb`]) CMPT_ARCH_PARTNER THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CMPT_MP ["k";"l";"h";"sg";"pb"] CMPT_ARCH_PARTNER THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  CMPT_USE (fun v -> map v (cmpt_hcv @ cmpt_admv) @
     [`cbd_arch_convolution (l:B ring) pa pb`;
      cmpt_tm `cbd_arch_convolution (k:A ring) fa
                 ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pb)`;
      v "psl"; v "fs"]) CMPT_ADM_REPLACE THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[CMPT_ARCH_CONVOLUTION_ZERO]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph1:cmpt_gll->complex`
   (X_CHOOSE_THEN `f1:cmpt_glk->complex`
     (CMPT_X_CHOOSE_THEN "pf1" (CMPT_X_CHOOSE_THEN "ff1"
        STRIP_ASSUME_TAC)))) THEN
  CMPT_EXISTS ["ph1";"f1"] THEN
  EXISTS_TAC `cbd_arch_convolution (l:B ring) pa pb` THEN
  CMPT_EXISTS ["pf1"] THEN
  EXISTS_TAC
   (cmpt_tm `cbd_arch_convolution (k:A ring) fa
               ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pb)`) THEN
  CMPT_EXISTS ["ff1"] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `cbd_test_fn (l:B ring) (cbd_ktypes l) Ul SL1 ph /\
      cbd_test_fn l (cbd_ktypes l) Ul SL1 ph1 /\
      cbd_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f /\
      cbd_test_fn k (cbd_ktypes k) Uk s1 f1`)
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[STF_PURE_IMP_TEST_FN]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `cv:(cmpt_gll->complex)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:B ring`; `s0l:cmpt_gll->bool`; `xil:cmpt_adl->complex`;
      `Ul:cmpt_gll->bool`; cmpt_tm `SL:(B->bool)->bool`;
      `cv:(cmpt_gll->complex)->bool`] CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    CMPT_USE (fun v ->
      [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul";
       cmpt_tm `SL:(B->bool)->bool`;
       cmpt_tm `(TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv`;
       cmpt_tm `SL1:(B->bool)->bool`; cmpt_tm `SL1:(B->bool)->bool`;
       v "ph"; v "ph1";
       cmpt_tm `SND(SND((TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv))
                 (pb:cmpt_gil->complex)`;
       cmpt_tm `SGI:B->B`]) CMPT_TWISTED_TRACE_SCALAR THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s";
            v "Uk"; v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
            v "cv"; cmpt_tm `SL1:(B->bool)->bool`; v "ph"])
          CMP_UPPER_UNSTABLE;
        CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s";
            v "Uk"; v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
            v "cv"; cmpt_tm `SL1:(B->bool)->bool`; v "ph1"])
          CMP_UPPER_UNSTABLE] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:cmpt_gll->complex` THEN DISCH_TAC THEN
      CMPT_USE (fun v ->
        [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul";
         cmpt_tm `SL:(B->bool)->bool`;
         cmpt_tm `(TABL:((cmpt_gll->complex)->bool)->cmpt_tbl) cv`;
         cmpt_tm `SL1:(B->bool)->bool`; v "ph"; v "pa"; v "pf"; v "psl";
         v "ph1"; v "pb"; v "pf1"; v "w"]) CMPT_ARCH_ACTION THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC
     [`xc:cmpt_adk->complex`; `cy:(cmpt_glk->complex)->bool`] THEN
    STRIP_TAC THEN
    CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0k:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
      `Uk:cmpt_glk->bool`; `s:(A->bool)->bool`;
      `cy:(cmpt_glk->complex)->bool`] CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    CMPT_USE (fun v ->
      [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "Uk";
       v "s";
       cmpt_tm `(TABK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->
                      cmpt_tbk) xc cy`;
       v "s1"; v "s1"; v "f"; v "f1";
       cmpt_tm `SND(SND((TABK:(cmpt_adk->complex)->
                              ((cmpt_glk->complex)->bool)->cmpt_tbk)
                        xc cy))
                 ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pb)`])
      CMPT_CONV_TRACE_SCALAR THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `w:cmpt_glk->complex` THEN DISCH_TAC THEN
    CMPT_USE (fun v ->
      [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "Uk";
       v "s";
       cmpt_tm `(TABK:(cmpt_adk->complex)->((cmpt_glk->complex)->bool)->
                      cmpt_tbk) xc cy`;
       v "s1"; v "f"; v "fa"; v "fq"; v "fs"; v "f1";
       cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pb`;
       v "ff1"; v "w"]) CMPT_ARCH_ACTION THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Pure pairs of functions of the classes, and the identity of the           *)
(* separation in n as a predicate. PUR hu ml: hu and ml are the twisted      *)
(* traces and the traces of an admissible pair (over some set of primes).    *)
(* MOM hu ml: the identity for the families KU * hu and KL * ml (KU, KL the  *)
(* factors of the pair of the level units of pa2). A pure pair satisfies     *)
(* the identity (CMPT_ADM_IDENTITY); the identity is linear; pure pairs are  *)
(* closed under the multiplication by the eigenvalues at a prime of l        *)
(* outside the primes above s and by the characters at an accepted factor.   *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "PUR"
 (cmpt_abs ["hu";"ml"]
   (cmpt_exists ["s1";"ph";"f";"pa";"pf";"psl";"fa";"fq";"fs"]
     `ADM /\
      (!cv. cv IN CLSL
            ==> (hu:cmpt_fnu) cv =
                twisted_conv_trace_on (l:B ring) SGI cv ph) /\
      (!xc cy. xc IN XIS /\ cy IN CLSK xc
               ==> (ml:cmpt_fnl) xc cy = conv_trace_on (k:A ring) cy f)`));;

cmpt_macro "MOM"
 `\(hu:cmpt_fnu) (ml:cmpt_fnl).
     family_summable CLSL (\cv. KU cv * hu cv) /\
     (!xc. xc IN XIS ==> family_summable (CLSK xc) (\cy. KL xc cy * ml xc cy))
         /\
     family_sum CLSL (\cv. KU cv * hu cv) =
     c1 * vsum XIS (\xc. family_sum (CLSK xc) (\cy. KL xc cy * ml xc cy))`;;

let CMPT_PURE_MOM = prove
 (cmpt_stmt (cmpt_hcv @ ["c1";"M";"a";"pa2";"vl";"vk"])
  `HC /\ HYP /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   pa2 IN cbd_arch_accepted l /\ LULL /\ LUKK
   ==> !hu ml. (PUR:cmpt_fnu->cmpt_fnl->bool) hu ml
               ==> (MOM:cmpt_fnu->cmpt_fnl->bool) hu ml`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`hu:cmpt_fnu`; `ml:cmpt_fnl`] THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST
    ["s1";"ph";"f";"pa";"pf";"psl";"fa";"fq";"fs"] STRIP_ASSUME_TAC) THEN
  CMPT_MP (cmpt_hcv @ ["c1";"M";"a"] @ cmpt_admv @ ["pa2";"vl";"vk"])
    CMPT_ADM_IDENTITY THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC USUMMABLE_EQ_ON_SET THEN
    EXISTS_TAC
     (cmpt_tm `\cv. (KU:cmpt_fnu) cv *
                    twisted_conv_trace_on (l:B ring) SGI cv ph`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC USUMMABLE_EQ_ON_SET THEN
    EXISTS_TAC
     (cmpt_tm `\cy. (KL:cmpt_fnl) xc cy * conv_trace_on (k:A ring) cy f`) THEN
    ASM_SIMP_TAC[];
    TRANS_TAC EQ_TRANS
     (cmpt_tm `family_sum (CLSL:cmpt_cll->bool)
                (\cv. (KU:cmpt_fnu) cv *
                      twisted_conv_trace_on (l:B ring) SGI cv ph)`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]]);;

let CMPT_MOM_LINEAR = prove
 (cmpt_stmt (cmpt_hcv @ ["c1";"a";"pa2";"vl";"vk"])
  `HC ==> !hu ml hu' ml' c d.
             (MOM:cmpt_fnu->cmpt_fnl->bool) hu ml /\ MOM hu' ml'
             ==> MOM (\v. c * hu v + d * hu' v)
                     (\x w. c * ml x w + d * ml' x w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  W(fun gl -> let v = cmpt_fv gl in
    MP_TAC(ISPECL
     [cmpt_tm `CLSL:cmpt_cll->bool`;
      cmpt_tm `XIS:(cmpt_adk->complex)->bool`;
      cmpt_tm `CLSK:(cmpt_adk->complex)->cmpt_clk->bool`;
      cmpt_tm `KU:cmpt_fnu`; cmpt_tm `KL:cmpt_fnl`; v "c1"; v "hu"; v "ml";
      v "hu'"; v "ml'"; v "c"; v "d"] USUM_IDENTITY_LINEAR)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> STRIP_TAC THEN MATCH_MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ORB_FINITE_XI THEN
  EXISTS_TAC `sg:B->B` THEN ASM_REWRITE_TAC[]);;

let CMPT_PURE_HECKE = prove
 (cmpt_stmt (cmpt_hcv @ ["a";"Q0"])
  `HC /\ prime_ideal (ring_of_integers (l:B ring)) Q0 /\
   ~(Q0 = {ring_0 l}) /\ ~(Q0 IN SL)
   ==> !hu ml.
          (PUR:cmpt_fnu->cmpt_fnl->bool) hu ml
          ==> PUR (\cv. FST(SND(FST((TABL:cmpt_cll->cmpt_tbl) cv))) Q0 *
                        hu cv)
                  (\xc cy.
                      FST(SND(formal_base_change (k:A ring,l) h complex_ring
                        (FST((TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk)
                             xc cy)))) Q0 *
                      ml xc cy)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  MAP_EVERY X_GEN_TAC [`hu:cmpt_fnu`; `ml:cmpt_fnl`] THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST
    ["s1";"ph";"f";"pa";"pf";"psl";"fa";"fq";"fs"] STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\
    (!q. q IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) q /\
                     ~(q = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f` THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q0:B->bool`]
    PRIME_FIBRE_OF_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `p = {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
             (h:A->B) x IN Q0}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((p:A->bool) IN s) /\ p IN p INSERT s1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
    UNDISCH_TAC (cmpt_tm `~((Q0:B->bool) IN SL)`) THEN
    REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  CMPT_USE (fun v -> map v (cmpt_hcv @ cmpt_admv) @
     [`(p:A->bool) INSERT s1`]) CMPT_ADM_EXTEND THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT] THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST ["psl2";"fs2"] STRIP_ASSUME_TAC) THEN
  CMPT_USE (fun v -> map v cmpt_hcv @
     [`(p:A->bool) INSERT s1`; v "ph"; v "f"; v "pa"; v "pf"; v "psl2";
      v "fa"; v "fq"; v "fs2"; v "Q0"; v "p"]) CMPT_HECKE_STEP THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST
    ["ph1";"f1";"pf1";"psl1";"ff1";"fs1"] STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(p:A->bool) INSERT s1` THEN
  CMPT_EXISTS ["ph1";"f1";"pa";"pf1";"psl1";"fa";"ff1";"fs1"] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[IN_INSERT]);;

let CMPT_PURE_ARCH = prove
 (cmpt_stmt (cmpt_hcv @ ["a";"pb"])
  `HC /\ pb IN cbd_arch_accepted (l:B ring)
   ==> !hu ml.
          (PUR:cmpt_fnu->cmpt_fnl->bool) hu ml
          ==> PUR (\cv. SND(SND((TABL:cmpt_cll->cmpt_tbl) cv)) pb * hu cv)
                  (\xc cy.
                      SND(SND((TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk)
                              xc cy))
                       ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pb) *
                      ml xc cy)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`hu:cmpt_fnu`; `ml:cmpt_fnl`] THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST
    ["s1";"ph";"f";"pa";"pf";"psl";"fa";"fq";"fs"] STRIP_ASSUME_TAC) THEN
  CMPT_MP (cmpt_hcv @ cmpt_admv @ ["pb"]) CMPT_ARCH_STEP THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST
    ["ph1";"f1";"pa1";"pf1";"fa1";"ff1"] STRIP_ASSUME_TAC) THEN
  CMPT_EXISTS ["s1";"ph1";"f1";"pa1";"pf1";"psl";"fa1";"ff1";"fs"] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates of the separation: triples q = (Q,pa,n). n = 0: a prime   *)
(* Q of l outside the primes above s; upper coordinate the eigenvalue a(Q)   *)
(* of the class, lower coordinate the value at Q of the formal base change.  *)
(* n = 1, 2: an accepted factor pa of l; coordinates ch(pa) + ch(flat pa)    *)
(* and ch(pa) - ch(flat pa) above, the same at the designated partners       *)
(* below. They are the combinations AL q * A1 q + BE q * A2 q of functions   *)
(* by which pure pairs can be multiplied; so the identity of the separation  *)
(* holds for a pure pair times any monomial in the coordinates               *)
(* (CPRODUCT_POW_CLOSURE).                                                   *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "A1"
 `\(q:cmpt_co) (cv:cmpt_cll).
     if SND(SND q) = 0
     then FST(SND(FST((TABL:cmpt_cll->cmpt_tbl) cv))) (FST q)
     else SND(SND(TABL cv)) (FST(SND q))`;;
cmpt_macro "A2"
 `\(q:cmpt_co) (cv:cmpt_cll).
     if SND(SND q) = 0
     then FST(SND(FST((TABL:cmpt_cll->cmpt_tbl) cv))) (FST q)
     else SND(SND(TABL cv))
           ((AFL:(cmpt_gil->complex)->cmpt_gil->complex) (FST(SND q)))`;;
cmpt_macro "B1"
 `\(q:cmpt_co) (xc:cmpt_adk->complex) (cy:cmpt_clk).
     if SND(SND q) = 0
     then FST(SND(formal_base_change (k:A ring,l:B ring) h complex_ring
            (FST((TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy))))
          (FST q)
     else SND(SND(TABK xc cy))
           ((PART:(cmpt_gil->complex)->cmpt_gik->complex) (FST(SND q)))`;;
cmpt_macro "B2"
 `\(q:cmpt_co) (xc:cmpt_adk->complex) (cy:cmpt_clk).
     if SND(SND q) = 0
     then FST(SND(formal_base_change (k:A ring,l:B ring) h complex_ring
            (FST((TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy))))
          (FST q)
     else SND(SND(TABK xc cy))
           ((PART:(cmpt_gil->complex)->cmpt_gik->complex)
            ((AFL:(cmpt_gil->complex)->cmpt_gil->complex) (FST(SND q))))`;;
cmpt_macro "AL" `\(q:cmpt_co). Cx(&1)`;;
cmpt_macro "BE"
 `\(q:cmpt_co). if SND(SND q) = 0 then Cx(&0)
                else if SND(SND q) = 1 then Cx(&1) else --Cx(&1)`;;
cmpt_macro "CQ"
 `{q:cmpt_co |
    SND(SND q) = 0 /\ prime_ideal (ring_of_integers (l:B ring)) (FST q) /\
    ~(FST q = {ring_0 l}) /\ ~(FST q IN SL) \/
    (SND(SND q) = 1 \/ SND(SND q) = 2) /\
    FST(SND q) IN cbd_arch_accepted l}`;;
cmpt_macro "TUP"
 `\(cv:cmpt_cll) (q:cmpt_co).
     (AL:cmpt_co->complex) q * (A1:cmpt_co->cmpt_fnu) q cv +
     (BE:cmpt_co->complex) q * (A2:cmpt_co->cmpt_fnu) q cv`;;
cmpt_macro "TLO"
 `\(xc:cmpt_adk->complex) (cy:cmpt_clk) (q:cmpt_co).
     (AL:cmpt_co->complex) q * (B1:cmpt_co->cmpt_fnl) q xc cy +
     (BE:cmpt_co->complex) q * (B2:cmpt_co->cmpt_fnl) q xc cy`;;

let CMPT_MOMENTS = prove
 (cmpt_stmt (cmpt_hcv @ ["c1";"M";"a";"pa2";"vl";"vk";"q0";"e"])
  `HC /\ HYP /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   pa2 IN cbd_arch_accepted l /\ LULL /\ LUKK /\
   FINITE (q0:cmpt_co->bool) /\ q0 SUBSET CQ
   ==> !nu nl.
         (PUR:cmpt_fnu->cmpt_fnl->bool) nu nl
         ==> (MOM:cmpt_fnu->cmpt_fnl->bool)
               (\v. cproduct q0
                      (\q. (TUP:cmpt_cll->cmpt_co->complex) v q pow e q) *
                    nu v)
               (\x w.
                   cproduct q0
                    (\q. (TLO:(cmpt_adk->complex)->cmpt_clk->cmpt_co->
                              complex) x w q pow e q) * nl x w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`nu:cmpt_fnu`; `nl:cmpt_fnl`] THEN DISCH_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  MP_TAC(ISPECL
   [cmpt_tm `MOM:cmpt_fnu->cmpt_fnl->bool`;
    cmpt_tm `PUR:cmpt_fnu->cmpt_fnl->bool`;
    cmpt_tm `CQ:cmpt_co->bool`;
    cmpt_tm `A1:cmpt_co->cmpt_fnu`; cmpt_tm `A2:cmpt_co->cmpt_fnu`;
    cmpt_tm `B1:cmpt_co->cmpt_fnl`; cmpt_tm `B2:cmpt_co->cmpt_fnl`;
    cmpt_tm `AL:cmpt_co->complex`; cmpt_tm `BE:cmpt_co->complex`]
   CPRODUCT_POW_CLOSURE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [CMPT_MP (cmpt_hcv @ ["c1";"a";"pa2";"vl";"vk"]) CMPT_MOM_LINEAR THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [CMPT_MP (cmpt_hcv @ ["c1";"M";"a";"pa2";"vl";"vk"]) CMPT_PURE_MOM THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`q:cmpt_co`; `hu:cmpt_fnu`; `ml:cmpt_fnl`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o REWRITE_RULE[IN_ELIM_THM])
      ASSUME_TAC) THEN
    STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      CMPT_USE (fun v -> map v (cmpt_hcv @ ["a"]) @ [`FST(q:cmpt_co)`])
        CMPT_PURE_HECKE THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`hu:cmpt_fnu`; `ml:cmpt_fnl`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [CMPT_USE (fun v -> map v (cmpt_hcv @ ["a"]) @
         [`FST(SND(q:cmpt_co))`]) CMPT_PURE_ARCH;
      CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "md";
         `FST(SND(q:cmpt_co))`]) CMPT_FLAT_ACCEPTED THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      CMPT_USE (fun v -> map v (cmpt_hcv @ ["a"]) @
         [cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
                   (FST(SND(q:cmpt_co)))`]) CMPT_PURE_ARCH;
      CMPT_USE (fun v -> map v (cmpt_hcv @ ["a"]) @
         [`FST(SND(q:cmpt_co))`]) CMPT_PURE_ARCH;
      CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "md";
         `FST(SND(q:cmpt_co))`]) CMPT_FLAT_ACCEPTED THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      CMPT_USE (fun v -> map v (cmpt_hcv @ ["a"]) @
         [cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
                   (FST(SND(q:cmpt_co)))`]) CMPT_PURE_ARCH] THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o SPECL [`hu:cmpt_fnu`; `ml:cmpt_fnl`]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q0:cmpt_co->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`e:cmpt_co->num`; `nu:cmpt_fnu`; `nl:cmpt_fnl`]) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* SECTION D: the hypotheses of the separation and the assembly.             *)
(* ========================================================================= *)

(* The bound of the characters at a factor at infinity, uniform in the       *)
(* classes (the constant of GPS_ARCH_FACTOR_BOUND, by choice).               *)

let cmpt_bound_tm (th:thm) =
  let (v,b) = dest_exists(rand(concl th)) in mk_select(v,b);;

cmpt_macro "BDK"
 (mk_abs(`fa:cmpt_gik->complex`,
    cmpt_bound_tm (ISPECL [`k:A ring`; `md:real`; `fa:cmpt_gik->complex`]
                     GPS_ARCH_FACTOR_BOUND)));;
cmpt_macro "BDL"
 (mk_abs(`fa:cmpt_gil->complex`,
    cmpt_bound_tm (ISPECL [`l:B ring`; `md:real`; `fa:cmpt_gil->complex`]
                     GPS_ARCH_FACTOR_BOUND)));;

let CMPT_ARCH_BOUND = prove
 (cmpt_stmt ["k";"md";"fa"]
  `number_field (k:A ring) /\ fa IN cbd_arch_algebra k (cbd_ktypes k)
   ==> !alpha beta s0 xd U s ev chi chv.
          is_slab_fundamental_domain k alpha beta s0 /\
          hecke_character k xd /\ has_modulus k xd md /\ cbd_level k s U /\
          ~(cbd_class_space k s0 xd U s (cbd_ktypes k) (ev,chi,chv) SUBSET
            {(\z. Cx(&0))})
          ==> norm(chv fa) <= (BDK:(cmpt_gik->complex)->real) fa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `md:real`; `fa:cmpt_gik->complex`]
    GPS_ARCH_FACTOR_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SELECT_RULE));;

(* The reality factors and the bounds of the coordinates.                    *)

cmpt_macro "UUQ"
 `\(q:cmpt_co).
     if SND(SND q) = 0
     then Cx(&(ideal_norm (ring_of_integers (l:B ring)) (FST q)) rpow
             (md - &1)) *
          cnj((ZV:(B->bool)->complex) (FST q))
     else if SND(SND q) = 1 then Cx(&1) else --Cx(&1)`;;
cmpt_macro "BDQ"
 `\(q:cmpt_co).
     if SND(SND q) = 0
     then abs((&(ideal_norm (ring_of_integers (l:B ring)) (FST q)) + &1) *
              &(ideal_norm (ring_of_integers l) (FST q)) rpow (--md / &2)) +
          abs(&2 *
              (((&(ideal_norm (ring_of_integers (k:A ring))
                     ((PCON:(B->bool)->A->bool) (FST q))) + &1) *
                &(ideal_norm (ring_of_integers k) (PCON (FST q))) rpow
                (--md / &2)) +
               &(ideal_norm (ring_of_integers k) (PCON (FST q))) rpow
               (&1 - md) + &1) pow
              residue_degree (ring_of_integers k,ring_of_integers l) h
                             (FST q))
     else abs((BDL:(cmpt_gil->complex)->real) (FST(SND q))) +
          abs(BDL ((AFL:(cmpt_gil->complex)->cmpt_gil->complex)
                   (FST(SND q)))) +
          abs((BDK:(cmpt_gik->complex)->real)
              ((PART:(cmpt_gil->complex)->cmpt_gik->complex) (FST(SND q)))) +
          abs(BDK (PART (AFL (FST(SND q)))))`;;

(* The upper coordinates: bounds (GPS_HECKE_REAL, GPS_ARCH_FACTOR_BOUND)     *)
(* and reality (the common central value at a prime; CMP_CLASS_ARCH_FLAT).   *)

let cmpt_norm_add_upper_tac : tactic =
  FIRST
   [MATCH_MP_TAC(NORM_ARITH
     `norm(c:complex) <= b1 /\ norm(c':complex) <= b2
      ==> norm(c + --c') <= abs b1 + abs b2 + abs b3 + abs b4`);
    MATCH_MP_TAC(NORM_ARITH
     `norm(c:complex) <= b1 /\ norm(c':complex) <= b2
      ==> norm(c + c') <= abs b1 + abs b2 + abs b3 + abs b4`)];;

let cmpt_norm_add_lower_tac : tactic =
  FIRST
   [MATCH_MP_TAC(NORM_ARITH
     `norm(c:complex) <= b3 /\ norm(c':complex) <= b4
      ==> norm(c + --c') <= abs b1 + abs b2 + abs b3 + abs b4`);
    MATCH_MP_TAC(NORM_ARITH
     `norm(c:complex) <= b3 /\ norm(c':complex) <= b4
      ==> norm(c + c') <= abs b1 + abs b2 + abs b3 + abs b4`)];;

let cmpt_cnj_sum_tac : tactic =
  FIRST
   [MATCH_ACCEPT_TAC(COMPLEX_RING `!c. cnj c + c = c + cnj c`);
    MATCH_ACCEPT_TAC(COMPLEX_RING `!c. cnj c + --c = --(c + --cnj c)`)];;

let CMPT_COORD_UPPER = prove
 (cmpt_stmt (cmpt_hcv @ ["cv";"q"])
  `HC /\ cv IN (CLSL:cmpt_cll->bool) /\ (q:cmpt_co) IN CQ
   ==> norm((TUP:cmpt_cll->cmpt_co->complex) cv q) <=
       (BDQ:cmpt_co->real) q /\
       cnj(TUP cv q) = (UUQ:cmpt_co->complex) q * TUP cv q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  MP_TAC(ISPECL
   [`l:B ring`; `s0l:cmpt_gll->bool`; `xil:cmpt_adl->complex`;
    `Ul:cmpt_gll->bool`; cmpt_tm `SL:(B->bool)->bool`; `cv:cmpt_cll`]
   CMPT_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  UNDISCH_TAC (cmpt_tm `(q:cmpt_co) IN CQ`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    W(fun gl -> let v = cmpt_fv gl in
      let tb = cmpt_tm `(TABL:cmpt_cll->cmpt_tbl) cv` in
      MP_TAC(ISPECL
       [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul";
        cmpt_tm `SL:(B->bool)->bool`;
        cmpt_fst(cmpt_fst tb); cmpt_fst(cmpt_snd(cmpt_fst tb));
        cmpt_snd(cmpt_snd(cmpt_fst tb)); cmpt_fst(cmpt_snd tb);
        cmpt_snd(cmpt_snd tb); `FST(q:cmpt_co)`] GPS_HECKE_REAL) THEN
      MP_TAC(ISPECL
       [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "Ul";
        cmpt_tm `SL:(B->bool)->bool`; tb; `FST(q:cmpt_co)`]
       CMPT_CENTRAL_UPPER)) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b + abs c`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC]];
    ALL_TAC; ALL_TAC] THEN
  (SUBGOAL_THEN
    `FST(SND(q:cmpt_co)) IN cbd_arch_algebra (l:B ring) (cbd_ktypes l)`
   ASSUME_TAC THENL
    [UNDISCH_TAC `FST(SND(q:cmpt_co)) IN cbd_arch_accepted (l:B ring)` THEN
     REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
     ALL_TAC] THEN
   CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "md";
      `FST(SND(q:cmpt_co))`]) CMPT_FLAT_ACCEPTED THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_arch_accepted] THEN
   REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
   W(fun gl -> let v = cmpt_fv gl in
     let tb = cmpt_tm `(TABL:cmpt_cll->cmpt_tbl) cv` in
     let comps =
       [cmpt_fst tb; cmpt_fst(cmpt_snd tb); cmpt_snd(cmpt_snd tb)] in
     let pa = `FST(SND(q:cmpt_co))` in
     let afl = cmpt_tm
       `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
        (FST(SND(q:cmpt_co)))` in
     let cls = [v "alphal"; v "betal"; v "s0l"; v "xil"; v "Ul";
                cmpt_tm `SL:(B->bool)->bool`] @ comps in
     let bound fa =
       MP_TAC(ISPECL [v "l"; v "md"; fa] CMPT_ARCH_BOUND) THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o ISPECL cls)] THEN
       ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC in
     bound pa THEN bound afl THEN
     MP_TAC(ISPECL
      ([v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul";
        cmpt_tm `SL:(B->bool)->bool`] @ comps @ [pa])
      CMP_CLASS_ARCH_FLAT)) THEN
   ASM_REWRITE_TAC[PAIR; ARITH_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LNEG] THEN
   DISCH_TAC THEN CONJ_TAC THENL
    [cmpt_norm_add_upper_tac THEN ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[CNJ_ADD; CNJ_NEG; CNJ_CNJ] THEN cmpt_cnj_sum_tac]));;

(* The lower coordinates: the values of the formal base change at a prime    *)
(* (SATAKE_POW_CNJ_NORM with the central values of the class over k) and     *)
(* the characters at the designated partners (the partner of the flat is     *)
(* the flat of the partner).                                                 *)

let CMPT_COORD_LOWER = prove
 (cmpt_stmt (cmpt_hcv @ ["xc";"cy";"q"])
  `HC /\ (xc:cmpt_adk->complex) IN XIS /\
   cy IN (CLSK:(cmpt_adk->complex)->cmpt_clk->bool) xc /\ (q:cmpt_co) IN CQ
   ==> norm((TLO:(cmpt_adk->complex)->cmpt_clk->cmpt_co->complex) xc cy q) <=
       (BDQ:cmpt_co->real) q /\
       cnj(TLO xc cy q) = (UUQ:cmpt_co->complex) q * TLO xc cy q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0k:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
    `Uk:cmpt_glk->bool`; `s:(A->bool)->bool`; `cy:cmpt_clk`]
   CMPT_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  UNDISCH_TAC (cmpt_tm `(q:cmpt_co) IN CQ`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID;
                    CMPT_FORMAL_BASE_CHANGE] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `FST(q:cmpt_co)`]
      PRIME_FIBRE_OF_CONTRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `p = {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
               (h:A->B) x IN FST(q:cmpt_co)}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `~((p:A->bool) IN s) /\
      &0 < &(ideal_norm (ring_of_integers (k:A ring)) p)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC (cmpt_tm `~(FST(q:cmpt_co) IN SL)`) THEN
        REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        REWRITE_TAC[REAL_OF_NUM_LT] THEN
        MATCH_MP_TAC(ARITH_RULE `1 <= n ==> 0 < n`) THEN
        MATCH_MP_TAC IDEAL_NORM_POS THEN
        MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
        ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    W(fun gl -> let v = cmpt_fv gl in
      let tb = cmpt_tm
        `(TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy` in
      MP_TAC(ISPECL
       [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "Uk";
        v "s"; cmpt_fst(cmpt_fst tb); cmpt_fst(cmpt_snd(cmpt_fst tb));
        cmpt_snd(cmpt_snd(cmpt_fst tb)); cmpt_fst(cmpt_snd tb);
        cmpt_snd(cmpt_snd tb); v "p"] GPS_HECKE_REAL) THEN
      MP_TAC(ISPECL (map v cmpt_hcv @ [v "xc"; tb; `FST(q:cmpt_co)`])
        CMPT_CENTRAL_LOWER)) THEN
    ASM_REWRITE_TAC[PAIR] THEN STRIP_TAC THEN STRIP_TAC THEN
    W(fun gl -> let v = cmpt_fv gl in
      let tb = cmpt_tm
        `(TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy` in
      MP_TAC(ISPECL
       [`&(ideal_norm (ring_of_integers (k:A ring)) p)`; v "md";
        mk_comb(cmpt_fst(cmpt_snd(cmpt_fst tb)),v "p");
        mk_comb(cmpt_snd(cmpt_snd(cmpt_fst tb)),v "p");
        `residue_degree (ring_of_integers (k:A ring),
                         ring_of_integers (l:B ring)) h (FST(q:cmpt_co))`;
        `&(ideal_norm (ring_of_integers (l:B ring)) (FST(q:cmpt_co)))`;
        cmpt_tm `(ZV:(B->bool)->complex) (FST(q:cmpt_co))`]
       SATAKE_POW_CNJ_NORM)) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_POW] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
      (REAL_ARITH `x <= y ==> y <= c ==> x <= abs b + abs c`) th)) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH
       `&0 <= x /\ &0 <= y ==> &0 <= x + y + &1`) THEN
      SIMP_TAC[NORM_POS_LE; RPOW_POS_LE; REAL_POS];
      MATCH_MP_TAC(REAL_ARITH `x <= y ==> x + z + &1 <= y + z + &1`) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC; ALL_TAC] THEN
  (SUBGOAL_THEN
    `FST(SND(q:cmpt_co)) IN cbd_arch_algebra (l:B ring) (cbd_ktypes l) /\
     arch_bi_invariant l (FST(SND q))`
   STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `FST(SND(q:cmpt_co)) IN cbd_arch_accepted (l:B ring)` THEN
     REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
     ALL_TAC] THEN
   CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "md";
      `FST(SND(q:cmpt_co))`]) CMPT_FLAT_ACCEPTED THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
   GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_arch_accepted] THEN
   REWRITE_TAC[IN_ELIM_THM] THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
   CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "md";
      `FST(SND(q:cmpt_co))`]) CMPT_PART_FLAT THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
   CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg";
      `FST(SND(q:cmpt_co))`]) CMPT_ARCH_PARTNER THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
   CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg";
      cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
               (FST(SND(q:cmpt_co)))`]) CMPT_ARCH_PARTNER THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
   W(fun gl -> let v = cmpt_fv gl in
     let tb = cmpt_tm
       `(TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy` in
     let comps =
       [cmpt_fst tb; cmpt_fst(cmpt_snd tb); cmpt_snd(cmpt_snd tb)] in
     let ppa = cmpt_tm
       `(PART:(cmpt_gil->complex)->cmpt_gik->complex)
        (FST(SND(q:cmpt_co)))` in
     let pafl = cmpt_tm
       `(PART:(cmpt_gil->complex)->cmpt_gik->complex)
        ((AFL:(cmpt_gil->complex)->cmpt_gil->complex)
         (FST(SND(q:cmpt_co))))` in
     let cls = [v "alphak"; v "betak"; v "s0k"; v "xc"; v "Uk"; v "s"] @
               comps in
     let bound fa =
       MP_TAC(ISPECL [v "k"; v "md"; fa] CMPT_ARCH_BOUND) THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o ISPECL cls)] THEN
       ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC in
     bound ppa THEN bound pafl THEN
     MP_TAC(ISPECL
      ([v "k"; v "alphak"; v "betak"; v "s0k"; v "xc"; v "md"; v "Uk";
        v "s"] @ comps @ [ppa]) CMP_CLASS_ARCH_FLAT)) THEN
   ASM_REWRITE_TAC[PAIR; ARITH_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LNEG] THEN
   DISCH_TAC THEN CONJ_TAC THENL
    [cmpt_norm_add_lower_tac THEN ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[CNJ_ADD; CNJ_NEG; CNJ_CNJ] THEN cmpt_cnj_sum_tac]));;

(* ------------------------------------------------------------------------- *)
(* The fibres of the coordinates. One field: the chosen table of the class   *)
(* space of a table has its eigenvalues outside the bad set and its          *)
(* character on the algebra (CMP_CLASS_TABLE_UNIQUE); two tables with        *)
(* K-types in the family (no real places), nonzero class spaces, the same    *)
(* first eigenvalues outside the bad set and the same character on the       *)
(* accepted factors, not identically zero there, have the same class space   *)
(* (the central values; ANN_SPHERICAL_ACCEPTED).                             *)
(* ------------------------------------------------------------------------- *)

let CMPT_TABL_VALUES = prove
 (cmpt_stmt ["k";"alpha";"beta";"s0";"xc";"lev";"s";"N0";"a0";"b0";"chi0";
             "ch0"]
  `number_field (k:A ring) /\ is_slab_fundamental_domain k alpha beta s0 /\
   hecke_character k xc /\ cbd_level k s lev /\
   chi0 IN cbd_ktypes k /\
   ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) ((N0,a0,b0),chi0,ch0)
     SUBSET {(\z. Cx(&0))})
   ==> (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN s)
            ==> FST(SND(FST((TABM:cmpt_clk->cmpt_tbk)
                  (cbd_class_space k s0 xc lev s (cbd_ktypes k)
                     ((N0,a0,b0),chi0,ch0))))) P = a0 P /\
                SND(SND(FST(TABM
                  (cbd_class_space k s0 xc lev s (cbd_ktypes k)
                     ((N0,a0,b0),chi0,ch0))))) P = b0 P) /\
       (!fa. fa IN cbd_arch_algebra k (cbd_ktypes k)
             ==> SND(SND(TABM
                   (cbd_class_space k s0 xc lev s (cbd_ktypes k)
                      ((N0,a0,b0),chi0,ch0)))) fa = ch0 fa)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
    `lev:cmpt_glk->bool`; `s:(A->bool)->bool`;
    `cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
       ((N0,a0,b0),chi0,ch0)`] CMPT_CLASS_CHOICE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`(N0:A->bool,a0:(A->bool)->complex,b0:(A->bool)->complex)`;
      `chi0:(A->real)->complex^2^2->complex`;
      `ch0:(cmpt_gik->complex)->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SPEC_TAC
   (cmpt_tm `(TABM:cmpt_clk->cmpt_tbk)
              (cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
                 ((N0,a0,b0),chi0,ch0))`,`tb:cmpt_tbk`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`N1:A->bool`; `a1:(A->bool)->complex`; `b1:(A->bool)->complex`;
    `chi1:(A->real)->complex^2^2->complex`;
    `ch1:(cmpt_gik->complex)->complex`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?f:cmpt_glk->complex.
       f IN cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
              ((N0,a0,b0),chi0,ch0) /\
       ~(f = (\z. Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `~(cbd_class_space (k:A ring) s0 xc lev s (cbd_ktypes k)
          ((N0,a0,b0),chi0,ch0) SUBSET {(\z:cmpt_glk. Cx(&0))})` THEN
    REWRITE_TAC[SUBSET; IN_SING; NOT_FORALL_THM; NOT_IMP];
    ALL_TAC] THEN
  MATCH_MP_TAC CMP_CLASS_TABLE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`alpha:real`; `beta:real`; `s0:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
    `lev:cmpt_glk->bool`; `N0:A->bool`;
    `chi0:(A->real)->complex^2^2->complex`; `N1:A->bool`;
    `chi1:(A->real)->complex^2^2->complex`; `f:cmpt_glk->complex`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]);;

let CMPT_CLASS_SPACE_SAME = prove
 (`!(k:A ring) alpha beta s0 xc lev s N a b chi chv N0 a0 b0 chi0 ch0.
     number_field k /\ real_infinite_places k = {} /\
     is_slab_fundamental_domain k alpha beta s0 /\
     hecke_character k xc /\ cbd_level k s lev /\
     chi IN cbd_ktypes k /\ chi0 IN cbd_ktypes k /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) ((N,a,b),chi,chv) SUBSET
       {(\z. Cx(&0))}) /\
     ~(cbd_class_space k s0 xc lev s (cbd_ktypes k) ((N0,a0,b0),chi0,ch0)
       SUBSET {(\z. Cx(&0))}) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN s)
          ==> a P = a0 P) /\
     (?fa. fa IN cbd_arch_accepted k /\ ~(ch0 fa = Cx(&0))) /\
     (!fa. fa IN cbd_arch_accepted k ==> chv fa = ch0 fa)
     ==> cbd_class_space k s0 xc lev s (cbd_ktypes k) ((N,a,b),chi,chv) =
         cbd_class_space k s0 xc lev s (cbd_ktypes k) ((N0,a0,b0),chi0,ch0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(chi:(A->real)->complex^2^2->complex) = chi0` SUBST_ALL_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(chi:(A->real)->complex^2^2->complex) IN cbd_ktypes (k:A ring)`;
      `(chi0:(A->real)->complex^2^2->complex) IN cbd_ktypes (k:A ring)`] THEN
    ASM_SIMP_TAC[CBD_KTYPES_NO_REAL; IN_SING];
    ALL_TAC] THEN
  MATCH_MP_TAC CMPT_CLASS_SPACE_EQ THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:cmpt_glk->bool`;
      `xc:cmpt_adk->complex`; `lev:cmpt_glk->bool`; `s:(A->bool)->bool`;
      `((N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex),
        (chi0:(A->real)->complex^2^2->complex),
        (chv:(cmpt_gik->complex)->complex))`; `P:A->bool`]
     CMPT_CENTRAL_UPPER) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `alpha:real`; `beta:real`; `s0:cmpt_glk->bool`;
      `xc:cmpt_adk->complex`; `lev:cmpt_glk->bool`; `s:(A->bool)->bool`;
      `((N0:A->bool,a0:(A->bool)->complex,b0:(A->bool)->complex),
        (chi0:(A->real)->complex^2^2->complex),
        (ch0:(cmpt_gik->complex)->complex))`; `P:A->bool`]
     CMPT_CENTRAL_UPPER) THEN
    ASM_REWRITE_TAC[FST; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `xc:cmpt_adk->complex`; `xc:cmpt_adk->complex`;
    `(N0:A->bool,a0:(A->bool)->complex,b0:(A->bool)->complex)`;
    `chi0:(A->real)->complex^2^2->complex`;
    `ch0:(cmpt_gik->complex)->complex`;
    `(N:A->bool,a:(A->bool)->complex,b:(A->bool)->complex)`;
    `chi0:(A->real)->complex^2^2->complex`;
    `chv:(cmpt_gik->complex)->complex`] ANN_SPHERICAL_ACCEPTED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]]] THEN
  REWRITE_TAC[cbd_cuspidal] THEN
  MAP_EVERY EXISTS_TAC [`lev:cmpt_glk->bool`; `s:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`alpha':real`; `beta':real`; `s0':cmpt_glk->bool`] THEN
  DISCH_TAC THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL
     [`k:A ring`; `alpha':real`; `beta':real`; `s0':cmpt_glk->bool`;
      `alpha:real`; `beta:real`; `s0:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
      `lev:cmpt_glk->bool`; `s:(A->bool)->bool`; `cbd_ktypes (k:A ring)`;
      rand(lhand(rand w))] GPS_DOMAIN)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* The upper fibre. CST: the class space of the given table (evl,chil,chl)   *)
(* of l. It is a class (CMP_TABLE_TRIVIAL_KTYPE); its chosen table has the   *)
(* eigenvalues of evl outside the primes above s and the character chl on    *)
(* the algebra; a class with the coordinates of CST is CST.                  *)

cmpt_macro "CST"
 `cbd_class_space (l:B ring) s0l xil Ul (cbd_primes_above (k:A ring,l) h s)
    (cbd_ktypes l)
    ((evl:(B->bool)#((B->bool)->complex)#((B->bool)->complex)),
     (chil:(B->real)->complex^2^2->complex),
     (chl:(cmpt_gil->complex)->complex))`;;

let cmpt_is_coord th =
  let t = concl th in
  is_forall t && type_of(fst(dest_forall t)) = `:cmpt_co`;;

let CMPT_FIBRE_UPPER = prove
 (cmpt_stmt (cmpt_hcv @ ["evl";"chil";"chl"])
  `HC /\ ~(CST SUBSET {(\z:cmpt_gll. Cx(&0))}) /\
   cbd_table_spherical (l:B ring) (cbd_ktypes l) (evl,chil,chl)
   ==> CST IN (CLSL:cmpt_cll->bool) /\
       (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
            ~(Q IN SL)
            ==> FST(SND(FST((TABL:cmpt_cll->cmpt_tbl) CST))) Q =
                FST(SND evl) Q) /\
       (!fa. fa IN cbd_arch_algebra l (cbd_ktypes l)
             ==> SND(SND(TABL CST)) fa = chl fa) /\
       (!cv. cv IN CLSL /\
             (!q. q IN CQ
                  ==> (TUP:cmpt_cll->cmpt_co->complex) cv q = TUP CST q)
             ==> cv = CST)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_USE (fun v -> [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil";
      v "Ul"; cmpt_tm `SL:(B->bool)->bool`; v "evl"; v "chil"; v "chl"])
    CMP_TABLE_TRIVIAL_KTYPE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o SYM)] THEN
  CMPT_USE (fun v -> [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil";
      v "Ul"; cmpt_tm `SL:(B->bool)->bool`; cmpt_fst(v "evl");
      cmpt_fst(cmpt_snd(v "evl")); cmpt_snd(cmpt_snd(v "evl"));
      `cbd_weight_type (l:B ring) (&0)`; v "chl"]) CMPT_TABL_VALUES THEN
  ASM_REWRITE_TAC[PAIR; CBD_WEIGHT_TYPE_ZERO_IN_KTYPES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`evl:(B->bool)#((B->bool)->complex)#((B->bool)->complex)`;
      `cbd_weight_type (l:B ring) (&0)`;
      `chl:(cmpt_gil->complex)->complex`] THEN
    ASM_REWRITE_TAC[CBD_WEIGHT_TYPE_ZERO_IN_KTYPES];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `cv:cmpt_cll` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `s0l:cmpt_gll->bool`; `xil:cmpt_adl->complex`;
    `Ul:cmpt_gll->bool`; cmpt_tm `SL:(B->bool)->bool`; `cv:cmpt_cll`]
   CMPT_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
  W(fun gl -> let v = cmpt_fv gl in
    let tb = cmpt_tm `(TABL:cmpt_cll->cmpt_tbl) cv` in
    MP_TAC(ISPECL
     [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "Ul";
      cmpt_tm `SL:(B->bool)->bool`;
      cmpt_fst(cmpt_fst tb); cmpt_fst(cmpt_snd(cmpt_fst tb));
      cmpt_snd(cmpt_snd(cmpt_fst tb)); cmpt_fst(cmpt_snd tb);
      cmpt_snd(cmpt_snd tb); cmpt_fst(v "evl");
      cmpt_fst(cmpt_snd(v "evl")); cmpt_snd(cmpt_snd(v "evl"));
      `cbd_weight_type (l:B ring) (&0)`; v "chl"]
     CMPT_CLASS_SPACE_SAME)) THEN
  ASM_REWRITE_TAC[PAIR; CBD_WEIGHT_TYPE_ZERO_IN_KTYPES] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `(P:B->bool,(\y:cmpt_gil. Cx(&0)),0)` o check cmpt_is_coord) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    UNDISCH_TAC
     `cbd_table_spherical (l:B ring) (cbd_ktypes l) (evl,chil,chl)` THEN
    REWRITE_TAC[cbd_table_spherical];
    X_GEN_TAC `fa:cmpt_gil->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(fa:cmpt_gil->complex) IN cbd_arch_algebra (l:B ring) (cbd_ktypes l)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(fa:cmpt_gil->complex) IN cbd_arch_accepted (l:B ring)` THEN
      REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "md"; v "fa"])
      CMPT_FLAT_ACCEPTED THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [cbd_arch_accepted] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM((fun th ->
      MP_TAC(SPEC `({}:B->bool,(fa:cmpt_gil->complex),1)` th) THEN
      MP_TAC(SPEC `({}:B->bool,(fa:cmpt_gil->complex),2)` th)) o
      check cmpt_is_coord) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND; ARITH_EQ; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LNEG] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_ACCEPT_TAC(SIMPLE_COMPLEX_ARITH
     `!(x:complex) y c d. x + --y = c + --d ==> x + y = c + d ==> x = c`)]);;

(* The lower fibre: the classes over k (central character xc of XIS) with    *)
(* the coordinates of CST are the classes over the table: the lift holds     *)
(* with the constant 1 (the central values for the second eigenvalue), and   *)
(* the constant of a lift is 1 by multiplicativity at pa2 * pa2.             *)

let CMPT_TABLE_LIFT = prove
 (`!(k:A ring) (l:B ring) h sg chisk chisl sl (tbw:cmpt_tbk) evl chil chl.
     cbd_table_lift (k,l) h sg chisk chisl sl tbw (evl,chil,chl) <=>
     (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l}) /\
          ~(Q IN sl)
          ==> FST(SND(formal_base_change (k,l) h complex_ring (FST tbw))) Q =
              FST(SND evl) Q /\
              SND(SND(formal_base_change (k,l) h complex_ring (FST tbw))) Q =
              SND(SND evl) Q) /\
     (?c. ~(c = Cx(&0)) /\
          !pa fa. pa IN cbd_arch_algebra l chisl /\ arch_bi_invariant l pa /\
                  pa IN cbd_arch_accepted l /\
                  cbd_arch_partner (k,l) h sg chisk pa fa
                  ==> SND(SND tbw) fa = c * chl pa)`,
  REWRITE_TAC[FORALL_PAIR_THM; cbd_table_lift; FST; SND]);;

let cmpt_lin_tac : tactic =
  MATCH_ACCEPT_TAC(SIMPLE_COMPLEX_ARITH
   `!(x:complex) y c d. x + --y = c + --d ==> x + y = c + d ==> x = c`);;

(* a labelled assumption  !pa. pa IN .. ==> ..  at a term whose membership  *)
(* is an assumption *)
let CMPT_FROM (lab:string) (tm:term) : tactic =
  USE_THEN lab (fun th -> MP_TAC(SPEC tm th)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

let CMPT_FIBRE_LOWER = prove
 (cmpt_stmt (cmpt_hcv @ ["evl";"chil";"chl";"xc"])
  `HC /\ ~(CST SUBSET {(\z:cmpt_gll. Cx(&0))}) /\
   cbd_table_spherical (l:B ring) (cbd_ktypes l) (evl,chil,chl) /\
   (xc:cmpt_adk->complex) IN XIS
   ==> {cy | cy IN (CLSK:(cmpt_adk->complex)->cmpt_clk->bool) xc /\
             !q. q IN CQ
                 ==> (TLO:(cmpt_adk->complex)->cmpt_clk->cmpt_co->complex)
                     xc cy q =
                     (TUP:cmpt_cll->cmpt_co->complex) CST q} =
       cbd_classes_over (k:A ring,l) h sg s0k xc Uk s
         (cbd_ktypes k) (cbd_ktypes l) (evl,chil,chl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CMPT_MP (cmpt_hcv @ ["evl";"chil";"chl"]) CMPT_FIBRE_UPPER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ua")
   (LABEL_TAC "uc" o CONJUNCT1))) THEN
  SUBGOAL_THEN
   `!pa. pa IN cbd_arch_accepted (l:B ring)
         ==> pa IN cbd_arch_algebra l (cbd_ktypes l) /\
             arch_bi_invariant l pa`
  (LABEL_TAC "acc") THENL
   [REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!pa. pa IN cbd_arch_accepted (l:B ring)
           ==> (AFL:(cmpt_gil->complex)->cmpt_gil->complex) pa IN
               cbd_arch_accepted l`)
  (LABEL_TAC "fla") THENL
   [REPEAT STRIP_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"md";"pa"] CMPT_FLAT_ACCEPTED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!pa. pa IN cbd_arch_accepted (l:B ring)
           ==> cbd_arch_partner (k:A ring,l) h sg (cbd_ktypes k) pa
                 ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pa) /\
               PART pa IN cbd_arch_algebra k (cbd_ktypes k)`)
  (LABEL_TAC "par") THENL
   [REPEAT STRIP_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"pa"] CMPT_ARCH_PARTNER THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  REWRITE_TAC[IN_ELIM_THM; cbd_classes_over] THEN
  X_GEN_TAC `cy:cmpt_clk` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `s0k:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
      `Uk:cmpt_glk->bool`; `s:(A->bool)->bool`; `cy:cmpt_clk`]
     CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
    W(fun gl ->
      let tb = cmpt_tm
        `(TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy` in
      MAP_EVERY EXISTS_TAC
       [cmpt_fst tb; cmpt_fst(cmpt_snd tb); cmpt_snd(cmpt_snd tb)]) THEN
    ASM_REWRITE_TAC[CMPT_TABLE_LIFT] THEN CONJ_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o
          SPEC `(Q:B->bool,(\y:cmpt_gil. Cx(&0)),0)` o
          check cmpt_is_coord) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND; COMPLEX_MUL_LID;
                        COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[CMPT_FORMAL_BASE_CHANGE] THEN
        W(fun gl -> let v = cmpt_fv gl in
          let tb = cmpt_tm
            `(TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc cy` in
          MP_TAC(ISPECL (map v cmpt_hcv @ [v "xc"; tb; v "Q"])
            CMPT_CENTRAL_LOWER) THEN
          MP_TAC(ISPECL
           [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "Ul";
            cmpt_tm `SL:(B->bool)->bool`;
            mk_pair(v "evl",mk_pair(v "chil",v "chl")); v "Q"]
           CMPT_CENTRAL_UPPER)) THEN
        ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN SUBST1_TAC THEN
        SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `Cx(&1)` THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ; COMPLEX_MUL_LID] THEN
    MAP_EVERY X_GEN_TAC [`pa:cmpt_gil->complex`; `fa:cmpt_gik->complex`] THEN
    STRIP_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"pa";"fa"] CMPT_ADM_PARTNER THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1)] THEN
    CMPT_FROM "fla" `pa:cmpt_gil->complex` THEN
    CMPT_FROM "acc"
     (cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex) pa`) THEN
    FIRST_X_ASSUM((fun th ->
      MP_TAC(SPEC `({}:B->bool,(pa:cmpt_gil->complex),1)` th) THEN
      MP_TAC(SPEC `({}:B->bool,(pa:cmpt_gil->complex),2)` th)) o
      check cmpt_is_coord) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND; ARITH_EQ; COMPLEX_MUL_LID;
                    COMPLEX_MUL_LNEG] THEN
    ASM_SIMP_TAC[] THEN cmpt_lin_tac;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
   (X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
     (X_CHOOSE_THEN `chv:(cmpt_gik->complex)->complex`
       STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [cbd_table_lift]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[cbd_classes; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`;
      `chi:(A->real)->complex^2^2->complex`;
      `chv:(cmpt_gik->complex)->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CMPT_USE (fun v -> [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc";
      v "Uk"; v "s"; cmpt_fst(v "ev"); cmpt_fst(cmpt_snd(v "ev"));
      cmpt_snd(cmpt_snd(v "ev")); v "chi"; v "chv"]) CMPT_TABL_VALUES THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "la") (LABEL_TAC "lc")) THEN
  SUBGOAL_THEN `c = Cx(&1)` SUBST_ALL_TAC THENL
   [UNDISCH_TAC
     `cbd_table_spherical (l:B ring) (cbd_ktypes l) (evl,chil,chl)` THEN
    REWRITE_TAC[cbd_table_spherical] THEN
    DISCH_THEN(X_CHOOSE_THEN `pa2:cmpt_gil->complex` STRIP_ASSUME_TAC) THEN
    CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "pa2"; v "pa2"])
      CMPT_PART_CONV THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(LABEL_TAC "pc" o check (is_eq o concl)) THEN
    CMPT_FROM "acc" `pa2:cmpt_gil->complex` THEN
    CMPT_FROM "acc" `cbd_arch_convolution (l:B ring) pa2 pa2` THEN
    CMPT_FROM "par" `pa2:cmpt_gil->complex` THEN
    USE_THEN "par" (fun th ->
      MP_TAC(SPEC `cbd_arch_convolution (l:B ring) pa2 pa2` th)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "pc" (fun e -> REWRITE_TAC[e]) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL
       [`pa2:cmpt_gil->complex`;
        cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`] th) THEN
      MP_TAC(SPECL
       [`cbd_arch_convolution (l:B ring) pa2 pa2`;
        cmpt_tm `cbd_arch_convolution (k:A ring)
                   ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2)
                   (PART pa2)`] th)) THEN
    CMPT_USE (fun v -> [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc";
        v "Uk"; v "s"; v "ev"; v "chi"; v "chv";
        cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
        cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`])
      CMP_CLASS_ARCH_MULTIPLICATIVE THEN
    CMPT_USE (fun v -> [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil";
        v "Ul"; cmpt_tm `SL:(B->bool)->bool`; v "evl"; v "chil"; v "chl";
        v "pa2"; v "pa2"]) CMP_CLASS_ARCH_MULTIPLICATIVE THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`~((chl:(cmpt_gil->complex)->complex) pa2 = Cx(&0))`;
      `~(c = Cx(&0))`] THEN
    MATCH_ACCEPT_TAC(COMPLEX_FIELD
     `!(c:complex) a b c' d.
         ~(c = Cx(&0)) ==> ~(b = Cx(&0)) ==> a = b * b ==> c' = d * d
         ==> c' = c * a ==> d = c * b ==> c = Cx(&1)`);
    ALL_TAC] THEN
  X_GEN_TAC `q:cmpt_co` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `FST(q:cmpt_co)`]
      PRIME_FIBRE_OF_CONTRACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `~({x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
             (h:A->B) x IN FST(q:cmpt_co)} IN s)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC (cmpt_tm `~(FST(q:cmpt_co) IN SL)`) THEN
      REWRITE_TAC[cbd_primes_above; IN_UNIONS; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `FST(SND(formal_base_change (k:A ring,l:B ring) h complex_ring ev))
      (FST(q:cmpt_co))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CMPT_FORMAL_BASE_CHANGE] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC; ALL_TAC] THEN
  (CMPT_FROM "fla" `FST(SND(q:cmpt_co))` THEN
   CMPT_FROM "acc" `FST(SND(q:cmpt_co))` THEN
   CMPT_FROM "acc"
    (cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
              (FST(SND(q:cmpt_co)))`) THEN
   CMPT_FROM "par" `FST(SND(q:cmpt_co))` THEN
   CMPT_FROM "par"
    (cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
              (FST(SND(q:cmpt_co)))`) THEN
   FIRST_X_ASSUM(fun th ->
     MP_TAC(SPECL
      [`FST(SND(q:cmpt_co))`;
       cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex)
                (FST(SND(q:cmpt_co)))`] th) THEN
     MP_TAC(SPECL
      [cmpt_tm `(AFL:(cmpt_gil->complex)->cmpt_gil->complex)
                (FST(SND(q:cmpt_co)))`;
       cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex)
                ((AFL:(cmpt_gil->complex)->cmpt_gil->complex)
                 (FST(SND(q:cmpt_co))))`] th)) THEN
   ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN REPEAT DISCH_TAC THEN
   ASM_SIMP_TAC[ARITH_EQ; COMPLEX_MUL_LID; COMPLEX_MUL_LNEG]));;

(* ------------------------------------------------------------------------- *)
(* The separation for one admissible pair: the identity of the separation    *)
(* in n over the fibre of the class space CST of the given table             *)
(* (USUMS_SEPARATION_SUM_TYPE with the coordinates TUP, TLO, the moments     *)
(* CMPT_MOMENTS and the fibres CMPT_FIBRE_UPPER, CMPT_FIBRE_LOWER).          *)
(* ------------------------------------------------------------------------- *)

cmpt_macro "OVT"
 `\(xc:cmpt_adk->complex).
     cbd_classes_over (k:A ring,l:B ring) h sg s0k xc Uk s
       (cbd_ktypes k) (cbd_ktypes l)
       ((evl:(B->bool)#((B->bool)->complex)#((B->bool)->complex)),
        (chil:(B->real)->complex^2^2->complex),
        (chl:(cmpt_gil->complex)->complex))`;;

let CMPT_SEP_FIBRE = prove
 (cmpt_stmt (cmpt_hcv @ ["c1";"M";"a"] @ cmpt_admv @
             ["pa2";"vl";"vk";"evl";"chil";"chl"])
  `HC /\ HYP /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   pa2 IN cbd_arch_accepted l /\ LULL /\ LUKK /\
   ~(CST SUBSET {(\z:cmpt_gll. Cx(&0))}) /\
   cbd_table_spherical l (cbd_ktypes l) (evl,chil,chl) /\ ADM
   ==> (!xc. xc IN XIS
             ==> family_summable ((OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc)
                   (\cy. (KL:cmpt_fnl) xc cy * conv_trace_on k cy f)) /\
       (KU:cmpt_fnu) CST * twisted_conv_trace_on l SGI CST ph =
       c1 * vsum XIS
              (\xc. family_sum (OVT xc)
               (\cy. KL xc cy * conv_trace_on k cy f))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP (cmpt_hcv @ ["evl";"chil";"chl"]) CMPT_FIBRE_UPPER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "fu" o CONJUNCT2 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!xc. xc IN XIS
           ==> {cy | cy IN (CLSK:(cmpt_adk->complex)->cmpt_clk->bool) xc /\
                     !q. q IN CQ
                         ==> (TLO:(cmpt_adk->complex)->cmpt_clk->cmpt_co->
                                  complex) xc cy q =
                             (TUP:cmpt_cll->cmpt_co->complex) CST q} =
               (OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc`)
  (LABEL_TAC "fl") THENL
   [REPEAT STRIP_TAC THEN
    CMPT_MP (cmpt_hcv @ ["evl";"chil";"chl";"xc"]) CMPT_FIBRE_LOWER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (cmpt_tm `FINITE(XIS:(cmpt_adk->complex)->bool)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC ORB_FINITE_XI THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun gl -> let v = cmpt_fv gl in
    MP_TAC(ISPECL
     [cmpt_tm `CLSL:cmpt_cll->bool`;
      cmpt_tm `XIS:(cmpt_adk->complex)->bool`;
      cmpt_tm `CLSK:(cmpt_adk->complex)->cmpt_clk->bool`;
      cmpt_tm `CQ:cmpt_co->bool`;
      cmpt_tm `TUP:cmpt_cll->cmpt_co->complex`;
      cmpt_tm `TLO:(cmpt_adk->complex)->cmpt_clk->cmpt_co->complex`;
      cmpt_tm `\cv. (KU:cmpt_fnu) cv *
                    twisted_conv_trace_on (l:B ring) SGI cv ph`;
      cmpt_tm `\xc cy. (KL:cmpt_fnl) xc cy * conv_trace_on (k:A ring) cy f`;
      cmpt_tm `BDQ:cmpt_co->real`; cmpt_tm `UUQ:cmpt_co->complex`;
      v "c1"; cmpt_tm `CST:cmpt_cll`] USUMS_SEPARATION_SUM_TYPE)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`cv:cmpt_cll`; `q:cmpt_co`] THEN STRIP_TAC THEN
      CMPT_MP (cmpt_hcv @ ["cv";"q"]) CMPT_COORD_UPPER THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`xc:cmpt_adk->complex`; `cy:cmpt_clk`; `q:cmpt_co`] THEN
      STRIP_TAC THEN
      CMPT_MP (cmpt_hcv @ ["xc";"cy";"q"]) CMPT_COORD_LOWER THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`cv:cmpt_cll`; `q:cmpt_co`] THEN STRIP_TAC THEN
      CMPT_MP (cmpt_hcv @ ["cv";"q"]) CMPT_COORD_UPPER THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC
       [`xc:cmpt_adk->complex`; `cy:cmpt_clk`; `q:cmpt_co`] THEN
      STRIP_TAC THEN
      CMPT_MP (cmpt_hcv @ ["xc";"cy";"q"]) CMPT_COORD_LOWER THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`q0:cmpt_co->bool`; `e:cmpt_co->num`] THEN
      STRIP_TAC THEN
      ONCE_REWRITE_TAC[COMPLEX_RING
       `!(a:complex) b c. (a * b) * c = a * c * b`] THEN
      CMPT_MP (cmpt_hcv @ ["c1";"M";"a";"pa2";"vl";"vk";"q0";"e"])
        CMPT_MOMENTS THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [cmpt_tm `\cv. twisted_conv_trace_on (l:B ring) SGI cv ph`;
        `\(xc:cmpt_adk->complex) cy. conv_trace_on (k:A ring) cy f`]) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CMPT_EXISTS cmpt_admv THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1") (LABEL_TAC "s2")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "s1" (MP_TAC o SPEC `xc:cmpt_adk->complex`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `{cv | cv IN (CLSL:cmpt_cll->bool) /\
            !q. q IN CQ
                ==> (TUP:cmpt_cll->cmpt_co->complex) cv q = TUP CST q} =
      {CST}`)
  (fun th -> REMOVE_THEN "s2" (MP_TAC o REWRITE_RULE[th; USUM_SING])) THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `cv:cmpt_cll` THEN
    GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN REWRITE_TAC[IN_SING] THEN
    EQ_TAC THENL
     [USE_THEN "fu" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[]);;

(* The factors on the fibre: on CST the factor KU is the square of the       *)
(* scalar of the table times vl times its character at pa2 (CMPT_UPPER_TERM  *)
(* for the chosen table and for the table); on a class over the table the    *)
(* factor KL is the same with vk (CMPT_LOWER_TERM, CMPT_LOWER_TERM_OVER; the *)
(* character at the partner of pa2 from the coordinates of the fibre).       *)

let CMPT_TERMS_FIBRE = prove
 (cmpt_stmt (cmpt_hcv @ ["M";"a"] @ cmpt_admv @
             ["pa2";"vl";"vk";"evl";"chil";"chl"])
  `HC /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   pa2 IN cbd_arch_accepted l /\ LULL /\ LUKK /\
   ~(CST SUBSET {(\z:cmpt_gll. Cx(&0))}) /\
   cbd_table_spherical l (cbd_ktypes l) (evl,chil,chl) /\ ADM
   ==> (KU:cmpt_fnu) CST * twisted_conv_trace_on l SGI CST ph =
       (cbd_comp_scalar l (h a) (evl,chil,chl) pow 2 * Cx vl * chl pa2) *
       twisted_conv_trace_on l SGI CST ph /\
       (!xc cy. xc IN XIS /\
                cy IN (OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc
                ==> (KL:cmpt_fnl) xc cy * conv_trace_on k cy f =
                    (cbd_comp_scalar l (h a) (evl,chil,chl) pow 2 * Cx vk *
                     chl pa2) * conv_trace_on k cy f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  CMPT_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"s1";"pa";"pf";"psl";
           "fa";"fq";"fs";"ph";"f"] CMP_LOWER_EXISTS THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"p"]
      CMP_ANN_PRIMES_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph':cmpt_gll->complex`
   (X_CHOOSE_THEN `fy:cmpt_glk->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `FINITE (s1:(A->bool)->bool) /\
    (!p. p IN s1 ==> prime_ideal (ring_of_integers (k:A ring)) p /\
                     ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s1 f` THEN
    REWRITE_TAC[cbd_pure_test_fn] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CMPT_MP (cmpt_hcv @ ["M";"a";"s1";"pa2"]) CMPT_LEVEL_UNIT_PAIR THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(CMPT_X_CHOOSE_LIST ["pf2";"ff2";"ph2'";"fe2"]
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(pa2:cmpt_gil->complex) IN cbd_arch_algebra (l:B ring)
                                            (cbd_ktypes l)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(pa2:cmpt_gil->complex) IN cbd_arch_accepted (l:B ring)` THEN
    REWRITE_TAC[cbd_arch_accepted; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CMPT_MP (cmpt_hcv @ ["evl";"chil";"chl"]) CMPT_FIBRE_UPPER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "uc" o CONJUNCT1 o CONJUNCT2)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `s0l:cmpt_gll->bool`; `xil:cmpt_adl->complex`;
      `Ul:cmpt_gll->bool`; cmpt_tm `SL:(B->bool)->bool`;
      cmpt_tm `CST:cmpt_cll`] CMPT_CLASS_CHOICE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(SYM(find (is_eq o concl) (CONJUNCTS th)))) THEN
    W(fun gl -> let v = cmpt_fv gl in
      let args tb =
        map v (cmpt_hcv @ ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";
                           "f";"ph'";"fy";"pa2";"pf2"]) @
        [cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
         v "ff2"; v "ph2'"; v "fe2"; v "vl"; tb] in
      MP_TAC(ISPECL
        (args (mk_pair(v "evl",mk_pair(v "chil",v "chl"))))
        CMPT_UPPER_TERM) THEN
      MP_TAC(ISPECL
        (args (cmpt_tm `(TABL:cmpt_cll->cmpt_tbl) CST`))
        CMPT_UPPER_TERM)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`xc:cmpt_adk->complex`; `cy:cmpt_clk`] THEN
  STRIP_TAC THEN
  CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CMPT_MP (cmpt_hcv @ ["evl";"chil";"chl";"xc"]) CMPT_FIBRE_LOWER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
  DISCH_THEN(MP_TAC o SPEC `cy:cmpt_clk`) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_TAC
   (cmpt_tm `(cy:cmpt_clk) IN
             (OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc`) THEN
  REWRITE_TAC[cbd_classes_over; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
   (X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
     (X_CHOOSE_THEN `chv:(cmpt_gik->complex)->complex`
       STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)) &&
    fst(dest_var(lhand(concl th))) = "cy")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s0k:cmpt_glk->bool`; `xc:cmpt_adk->complex`;
    `Uk:cmpt_glk->bool`; `s:(A->bool)->bool`;
    `cbd_class_space (k:A ring) s0k xc Uk s (cbd_ktypes k) (ev,chi,chv)`]
   CMPT_CLASS_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(SYM(find (is_eq o concl) (CONJUNCTS th)))) THEN
  CMPT_USE (fun v -> [v "k"; v "alphak"; v "betak"; v "s0k"; v "xc";
      v "Uk"; v "s"; cmpt_fst(v "ev"); cmpt_fst(cmpt_snd(v "ev"));
      cmpt_snd(cmpt_snd(v "ev")); v "chi"; v "chv"]) CMPT_TABL_VALUES THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(LABEL_TAC "lc" o CONJUNCT2) THEN
  FIRST_X_ASSUM((fun th ->
    MP_TAC(SPEC `({}:B->bool,(pa2:cmpt_gil->complex),1)` th) THEN
    MP_TAC(SPEC `({}:B->bool,(pa2:cmpt_gil->complex),2)` th)) o
    check cmpt_is_coord) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FST; SND; ARITH_EQ; COMPLEX_MUL_LID;
                  COMPLEX_MUL_LNEG] THEN
  DISCH_THEN(fun e2 -> DISCH_THEN(fun e1 ->
    ASSUME_TAC(MATCH_MP (MATCH_MP (SIMPLE_COMPLEX_ARITH
     `!(x:complex) y c d. x + --y = c + --d ==> x + y = c + d ==> x = c`)
     e2) e1))) THEN
  SUBGOAL_THEN
   (cmpt_tm
     `(chv:(cmpt_gik->complex)->complex)
       ((PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2) =
      (chl:(cmpt_gil->complex)->complex) pa2`)
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  W(fun gl -> let v = cmpt_fv gl in
    let args tb =
      map v (cmpt_hcv @ ["M";"a";"s1";"pa";"pf";"psl";"fa";"fq";"fs";"ph";
                         "f";"ph'";"fy";"pa2";"pf2"]) @
      [cmpt_tm `(PART:(cmpt_gil->complex)->cmpt_gik->complex) pa2`;
       v "ff2"; v "ph2'"; v "fe2"; v "vk"; v "xc"; tb] in
    MP_TAC(ISPECL
      (args (mk_pair(v "ev",mk_pair(v "chi",v "chv"))) @
       [mk_pair(v "evl",mk_pair(v "chil",v "chl"))])
      CMPT_LOWER_TERM_OVER) THEN
    MP_TAC(ISPECL
      (args (cmpt_tm
        `(TABK:(cmpt_adk->complex)->cmpt_clk->cmpt_tbk) xc
         (cbd_class_space (k:A ring) s0k xc Uk s (cbd_ktypes k)
            (ev,chi,chv))`))
      CMPT_LOWER_TERM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

(* The identity of the conclusion for one admissible pair: division by the   *)
(* square of the scalar of the table (cbd_seen_by), by the character at pa2  *)
(* (cbd_table_spherical) and by vl.                                          *)

let CMPT_PURE_PAIR = prove
 (cmpt_stmt (cmpt_hcv @ ["c1";"M";"a"] @ cmpt_admv @
             ["vl";"vk";"evl";"chil";"chl"])
  `HC /\ HYP /\ cbd_annihilator_pair (k:A ring,l:B ring) h s Uk Ul M a /\
   LULL /\ LUKK /\ &0 < vl /\ &0 < vk /\
   ~(CST SUBSET {(\z:cmpt_gll. Cx(&0))}) /\
   cbd_seen_by l (h a) (evl,chil,chl) /\
   cbd_table_spherical l (cbd_ktypes l) (evl,chil,chl) /\ ADM
   ==> (!xc. xc IN XIS
             ==> family_summable ((OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc)
                   (\cy. conv_trace_on k cy f)) /\
       twisted_conv_trace_on l SGI CST ph =
       (c1 * Cx vk * inv(Cx vl)) *
       vsum XIS (\xc. family_sum (OVT xc) (\cy. conv_trace_on k cy f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN (cmpt_tm `HC:bool`) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  SUBGOAL_THEN (cmpt_tm `FINITE(XIS:(cmpt_adk->complex)->bool)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC ORB_FINITE_XI THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `pa2:cmpt_gil->complex` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [cbd_table_spherical]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [cbd_seen_by]) THEN
  CMPT_MP (cmpt_hcv @ ["c1";"M";"a"] @ cmpt_admv @
           ["pa2";"vl";"vk";"evl";"chil";"chl"]) CMPT_SEP_FIBRE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")) THEN
  CMPT_MP (cmpt_hcv @ ["M";"a"] @ cmpt_admv @
           ["pa2";"vl";"vk";"evl";"chil";"chl"]) CMPT_TERMS_FIBRE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e3") ASSUME_TAC) THEN
  W(fun gl -> let v = cmpt_fv gl in
    MP_TAC(ISPECL
     [cmpt_tm `XIS:(cmpt_adk->complex)->bool`;
      cmpt_tm `OVT:(cmpt_adk->complex)->cmpt_clk->bool`;
      cmpt_tm `KL:cmpt_fnl`;
      `\cy:cmpt_clk. conv_trace_on (k:A ring) cy f`;
      `cbd_comp_scalar (l:B ring) ((h:A->B) a) (evl,chil,chl) pow 2 *
       Cx vk * chl (pa2:cmpt_gil->complex)`] USUM_COMMON_FACTOR)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CX_INJ; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e5")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "e2" MP_TAC THEN REMOVE_THEN "e3" SUBST1_TAC THEN
  REMOVE_THEN "e5" SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!(sc:complex) x wl wk c1 t v.
       ~(sc = Cx(&0)) /\ ~(x = Cx(&0)) /\ ~(wl = Cx(&0))
       ==> (sc pow 2 * wl * x) * t = c1 * (sc pow 2 * wk * x) * v
           ==> t = (c1 * wk * inv wl) * v`) THEN
  ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The separation of tables. The constant is                                 *)
(* c1 * vk / vl with the constants of STF_LEVEL_UNIT of the two levels.      *)
(* A matching pair of functions is a finite sum of pure pairs over s;        *)
(* each extends by units to s and the primes of a, where CMPT_PURE_PAIR      *)
(* applies; the traces and the unordered sums are additive.                  *)
(* ------------------------------------------------------------------------- *)

let CMP_SEP_TABLES = prove
 (cmpt_sep_tables_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  X_GEN_TAC `c1:complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hyp")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CMPT_HC_FACTS) THEN
  MP_TAC(ISPECL [`l:B ring`; cmpt_tm `SL:(B->bool)->bool`;
                 `Ul:cmpt_gll->bool`] STF_LEVEL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vl:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`; `Uk:cmpt_glk->bool`]
    STF_LEVEL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `vk:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c1 * Cx vk * inv(Cx vl)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_INV_EQ_0; CX_INJ; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`M:A->bool`; `a:A`] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  X_GEN_TAC `evl:(B->bool)#((B->bool)->complex)#((B->bool)->complex)` THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`chil:(B->real)->complex^2^2->complex`;
    `chl:(cmpt_gil->complex)->complex`] THEN
  MAP_EVERY X_GEN_TAC [`ph:cmpt_gll->complex`; `f:cmpt_glk->complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cbd_class_matching]) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `pj:num->cmpt_gll->complex`
     (X_CHOOSE_THEN `fj:num->cmpt_glk->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "pp")
         (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC))))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [cbd_annihilator_pair]) THEN
  REWRITE_TAC[cbd_annihilator_element] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (s:(A->bool)->bool) /\
    (!p. p IN s ==> prime_ideal (ring_of_integers (k:A ring)) p /\
                    ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cbd_level (k:A ring) s Uk` THEN
    REWRITE_TAC[cbd_level] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(cbd_ann_primes (k:A ring) a)` ASSUME_TAC THENL
   [REWRITE_TAC[cbd_ann_primes] THEN
    MATCH_MP_TAC NUMBER_FIELD_FINITE_PRIMES_OF_ELEMENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN cbd_ann_primes (k:A ring) a
        ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:A->bool` THEN DISCH_TAC THEN
    CMPT_MP ["k";"l";"h";"sg";"u";"s";"Uk";"Ul";"M";"a";"p"]
      CMP_ANN_PRIMES_OUTSIDE THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:A->bool) IN cbd_ann_primes (k:A ring) a` THEN
    REWRITE_TAC[cbd_ann_primes; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s2 = (s:(A->bool)->bool) UNION cbd_ann_primes (k:A ring) a` THEN
  SUBGOAL_THEN
   `FINITE (s2:(A->bool)->bool) /\ s SUBSET s2 /\
    (!p. p IN cbd_ann_primes (k:A ring) a ==> p IN s2) /\
    (!p. p IN s2 ==> prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s2" THEN
    ASM_REWRITE_TAC[FINITE_UNION; SUBSET_UNION; IN_UNION] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!j. j < m
          ==> cbd_pure_test_fn (l:B ring) (cbd_ktypes l) Ul SL
                ((pj:num->cmpt_gll->complex) j) /\
              cbd_pure_test_fn (k:A ring) (cbd_ktypes k) Uk s
                ((fj:num->cmpt_glk->complex) j) /\
              (!xc. xc IN XIS
                    ==> family_summable
                          ((OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc)
                          (\cy. conv_trace_on k cy (fj j))) /\
              twisted_conv_trace_on l SGI CST (pj j) =
              (c1 * Cx vk * inv(Cx vl)) *
              vsum XIS
                (\xc. family_sum (OVT xc) (\cy. conv_trace_on k cy (fj j)))`)
  (LABEL_TAC "pj") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pp" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CMPT_X_CHOOSE_LIST ["pa";"pf";"psl";"fa";"fq";"fs"]
      STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    CMPT_USE (fun v -> map v cmpt_hcv @
       [v "s"; `(pj:num->cmpt_gll->complex) j`;
        `(fj:num->cmpt_glk->complex) j`; v "pa"; v "pf"; v "psl"; v "fa";
        v "fq"; v "fs"; v "s2"]) CMPT_ADM_EXTEND THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET_REFL] THEN MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CMPT_X_CHOOSE_LIST ["psl2";"fs2"] STRIP_ASSUME_TAC) THEN
    CMPT_USE (fun v -> map v (cmpt_hcv @ ["c1";"M";"a";"s2"]) @
       [`(pj:num->cmpt_gll->complex) j`; `(fj:num->cmpt_glk->complex) j`;
        v "pa"; v "pf"; v "psl2"; v "fa"; v "fq"; v "fs2"; v "vl"; v "vk";
        v "evl"; v "chil"; v "chl"]) CMPT_PURE_PAIR THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (cmpt_tm `FINITE(XIS:(cmpt_adk->complex)->bool)`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC ORB_FINITE_XI THEN EXISTS_TAC `sg:B->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CMPT_MP (cmpt_hcv @ ["evl";"chil";"chl"]) CMPT_FIBRE_UPPER THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `(!j. j < m ==> cbd_test_fn (l:B ring) (cbd_ktypes l) Ul SL
                       ((pj:num->cmpt_gll->complex) j)) /\
      (!j. j < m ==> cbd_test_fn (k:A ring) (cbd_ktypes k) Uk s
                       ((fj:num->cmpt_glk->complex) j)) /\
      cbd_test_fn l (cbd_ktypes l) Ul SL
        (\z. vsum {j | j < m} (\j. pj j z))`)
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN
      ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC STF_PURE_IMP_TEST_FN THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[cbd_test_fn] THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `pj:num->cmpt_gll->complex`] THEN
      REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!xc cy. xc IN XIS /\
              cy IN (OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc
              ==> conv_trace_on (k:A ring) cy
                    (\z. vsum {j | j < m}
                           (\j. (fj:num->cmpt_glk->complex) j z)) =
                  vsum {j | j < m} (\j. conv_trace_on k cy (fj j))`)
  (LABEL_TAC "trs") THENL
   [MAP_EVERY X_GEN_TAC [`xc:cmpt_adk->complex`; `cy:cmpt_clk`] THEN
    REWRITE_TAC[cbd_classes_over; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
     `ev:(A->bool)#((A->bool)->complex)#((A->bool)->complex)`
     (X_CHOOSE_THEN `chi:(A->real)->complex^2^2->complex`
       (X_CHOOSE_THEN `chv:(cmpt_gik->complex)->complex`
         STRIP_ASSUME_TAC)))) THEN
    CMPT_MP (cmpt_hcv @ ["xc"]) CMPT_NORM_CHARACTER THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CMPT_CONV_TRACE_VSUM THEN
    MAP_EVERY EXISTS_TAC
     [`alphak:real`; `betak:real`; `md:real`; `s:(A->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (cmpt_tm
     `!xc. xc IN XIS
           ==> family_summable ((OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc)
                 (\cy. vsum {j | j < m}
                         (\j. conv_trace_on (k:A ring) cy
                                ((fj:num->cmpt_glk->complex) j))) /\
               family_sum (OVT xc)
                 (\cy. vsum {j | j < m}
                         (\j. conv_trace_on k cy (fj j))) =
               vsum {j | j < m}
                 (\j. family_sum (OVT xc) (\cy. conv_trace_on k cy (fj j)))`)
  (LABEL_TAC "us") THENL
   [X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [cmpt_tm `(OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc`;
      `{j:num | j < m}`;
      `\(j:num) (cy:cmpt_clk).
          conv_trace_on (k:A ring) cy ((fj:num->cmpt_glk->complex) j)`]
     USUM_VSUM_FINITE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `xc:cmpt_adk->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC USUMMABLE_EQ_ON_SET THEN
    EXISTS_TAC
     `\cy. vsum {j | j < m}
             (\j. conv_trace_on (k:A ring) cy
                    ((fj:num->cmpt_glk->complex) j))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CMPT_USE (fun v ->
    [v "l"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md"; v "Ul";
     cmpt_tm `SL:(B->bool)->bool`;
     mk_pair(v "evl",mk_pair(v "chil",v "chl"));
     cmpt_tm `SL:(B->bool)->bool`; v "m"; v "pj"; cmpt_tm `SGI:B->B`])
    CMPT_TWISTED_TRACE_VSUM THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s";
          v "Uk"; v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
          cmpt_tm `CST:cmpt_cll`; cmpt_tm `SL:(B->bool)->bool`;
          `\z. vsum {j | j < m} (\j. (pj:num->cmpt_gll->complex) j z)`])
        CMP_UPPER_UNSTABLE THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      CMPT_USE (fun v -> [v "k"; v "l"; v "h"; v "sg"; v "u"; v "s";
          v "Uk"; v "Ul"; v "alphal"; v "betal"; v "s0l"; v "xil"; v "md";
          cmpt_tm `CST:cmpt_cll`; cmpt_tm `SL:(B->bool)->bool`;
          `(pj:num->cmpt_gll->complex) j`]) CMP_UPPER_UNSTABLE THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   (cmpt_tm
     `(c1 * Cx vk * inv(Cx vl)) *
      vsum {j | j < m}
        (\j. vsum XIS
               (\xc. family_sum ((OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc)
                       (\cy. conv_trace_on (k:A ring) cy
                               ((fj:num->cmpt_glk->complex) j))))`) THEN
  CONJ_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [cmpt_tm
     `\(j:num) (xc:cmpt_adk->complex).
         family_sum ((OVT:(cmpt_adk->complex)->cmpt_clk->bool) xc)
           (\cy. conv_trace_on (k:A ring) cy
                   ((fj:num->cmpt_glk->complex) j))`;
    `{j:num | j < m}`; cmpt_tm `XIS:(cmpt_adk->complex)->bool`]
   VSUM_SWAP) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `xc:cmpt_adk->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "us" (MP_TAC o SPEC `xc:cmpt_adk->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(CONJUNCT2 th)]) THEN
  MATCH_MP_TAC USUM_EQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The type abbreviations of this file are removed; the interface and the    *)
(* flag are restored.                                                        *)
(* ------------------------------------------------------------------------- *)

List.iter remove_type_abbrev
 ["cmpt_adk"; "cmpt_adl"; "cmpt_glk"; "cmpt_gll"; "cmpt_gik"; "cmpt_gil";
  "cmpt_gpk"; "cmpt_gpl"; "cmpt_tbk"; "cmpt_tbl"; "cmpt_cll"; "cmpt_clk";
  "cmpt_fnu"; "cmpt_fnl"; "cmpt_co"];;

the_interface := cbd_cmp_tables_saved_interface;;
type_invention_error := cbd_cmp_tables_saved_tie;;
