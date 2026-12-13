(* ========================================================================= *)
(* Langlands-Tunnell, the annihilator: FINITE, part b. The two KERNEL        *)
(* statements of FLT/cbd_ann_finite.ml: convolution on the right, at a       *)
(* prime v,                                                                  *)
(* of a function on GL2 of the adeles with a spherical function acts on its  *)
(* horocycle kernel cbd_horocycle (FLT/cbd_ann_defs.ml) by left              *)
(* translations of the second variable by diagonal elements at v.            *)
(*                                                                           *)
(* Notation of this header, at a nonzero prime v of the integers of k: K_v   *)
(* the completed field, G_v = GL2(K_v), U_v = local_integral_set k v, pu an  *)
(* irreducible element of the completed ring, q the cardinality of the       *)
(* residue field, d(m,n) = diag(pu,1)^m diag(1,pu)^n, CT the constant term   *)
(* gl2_hecke_constant_term, E_v the embedding of G_v into GL2 of the adeles, *)
(* H_f = cbd_horocycle k f, and for a function h on G_v its reflection       *)
(* refl h = (\g. if g IN G_v then h(g^-1) else 0).                           *)
(*                                                                           *)
(* The two statements proved here:                                           *)
(*  ANN_SATAKE_KERNEL      if f and f' have unit factorizations above s with *)
(*                         the same archimedean factor and the same          *)
(*                         components, except that at v (in s) the           *)
(*                         component of f' is the convolution fs v * hf of   *)
(*                         that of f with a spherical hf, and fs v is        *)
(*                         spherical, then H_f' x y is the sum over (m,n)    *)
(*                         of CT (\g. hf(g^-1)) (m,n) H_f x (E_v(d(m,n)) y). *)
(*  ANN_POWER_SUM_KERNEL   for hf the n-th power sum cbd_hecke_power_sum:    *)
(*                         H_f' x y = H_f x (E_v(d(-n,0)) y) +               *)
(*                         q^n H_f x (E_v(d(0,-n)) y).                       *)
(*                                                                           *)
(* ANN_HOROCYCLE_VSUM (FLT/cbd_ann_kernel.ml: the kernel of a finite         *)
(* sum of continuous functions with compact support) is used in both         *)
(* statements, GL2_HECKE_CONSTANT_TERM_BASIS (FLT/cbd_inert_hecke.ml:        *)
(* the constant terms of the indicators of the double cosets, at d(-1,0) and *)
(* d(-1,-1)) in ANN_POWER_SUM_KERNEL.                                        *)
(*                                                                           *)
(* Method. With b the common factor of the two factorizations at a point G   *)
(* of GL2 of the adeles (the archimedean factor times the components away    *)
(* from v), f G = b fs_v(G_v), f' G = b (fs_v * hf)(G_v) and                 *)
(* f(G E_v(z)) = b fs_v(G_v z). The Haar integral of                         *)
(* HAAR_MEASURE_INTEGRAL_HECKE_CONVOLUTION, translated by G_v, turns the     *)
(* convolution into the sum over the finitely many left cosets c of U_v in   *)
(* the support of refl hf of refl hf (rep c) fs_v(G_v rep c)                 *)
(* (CBDANN2B_CONVOLUTION_REFLECTED), so f' is on GL2 of the adeles a finite  *)
(* sum of right translates of f by the E_v(rep c). The cut-off of f is a     *)
(* factorizable test function, so continuous and 0 off a compact set         *)
(* (IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT of                    *)
(* FLT/cuspcyclic.ml), and so are its right translates                       *)
(* (CONTINUOUS_COMPACT_SUPPORT_RIGHT_TRANSLATE): ANN_HOROCYCLE_VSUM gives    *)
(* H_f' x y as the same sum of the H_f x (y E_v(rep c)). That sum is the     *)
(* integral over G_v of refl hf (g) H_f x (y E_v(g))                         *)
(* (HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS), to which ANN_SATAKE_ADELIC    *)
(* applies: refl hf is spherical (HECKE_FUNCTIONS_REFLECT) and H_f x is left *)
(* invariant under the unipotent matrices (CBDANN2_HOROCYCLE_UNIPOTENT) and  *)
(* right invariant under E_v(U_v). For the power sums: reflection reverses   *)
(* convolutions (CBDANN2B_REFLECT_CONVOLUTION, again from the integral) and  *)
(* takes the indicator of the double coset of g to that of g^-1, so the      *)
(* reflected power sums satisfy the recursion of the power sums with the     *)
(* indicators of diag(pu,1)^-1 and diag(pu,pu)^-1, whose constant terms      *)
(* are 1 at (-1,0), q at (0,-1), and 1 at (-1,-1); the constant term is      *)
(* multiplicative (GL2_EXISTS_HECKE_SATAKE_ALGHOM), and the constant term    *)
(* of the n-th reflected power sum is 1 at (-n,0) plus q^n at (0,-n).        *)
(*                                                                           *)
(* type_invention_error is switched off before every needs line and on for   *)
(* the text of this file; the entry value is put back at the end. The file   *)
(* pins the numeral priorities after the needs lines and restores the        *)
(* interface at the end.                                                     *)
(* ========================================================================= *)

let cbd_ann_finite_kernel_saved_tie = !type_invention_error;;
(* ANN_HOROCYCLE_VSUM (this file first: the files below it then load in the  *)
(* order in which they load under FLT/cbd_ann_kernel.ml alone).              *)
type_invention_error := false;;
needs "FLT/cbd_ann_kernel.ml";;
type_invention_error := false;;
needs "FLT/cbd_ann_finite.ml";;
type_invention_error := false;;
needs "FLT/cuspcyclic.ml";;
(* GL2_HECKE_CONSTANT_TERM_BASIS.                                            *)
type_invention_error := false;;
needs "FLT/cbd_inert_hecke.ml";;
type_invention_error := true;;

let cbd_ann_finite_kernel_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* Apply a theorem-tactic to the conjunction of the assumptions with the     *)
(* given labels.                                                             *)

let CBDANN2B_CONJ_THEN (labs:string list) (ttac:thm_tactic) : tactic =
  fun (asl,w) ->
    ttac (end_itlist CONJ (map (fun l -> assoc l asl) labs)) (asl,w);;

(* Apply a function to the list of the assumptions with the given labels.    *)

let CBDANN2B_ASSUMS_THEN (labs:string list) (tac:thm list->tactic) : tactic =
  fun (asl,w) -> tac (map (fun l -> assoc l asl) labs) (asl,w);;

(* The free variable of a goal with a given name.                            *)

let cbdann2b_fv ((asl,w):goal) (n:string) =
  find (fun t -> fst(dest_var t) = n)
       (itlist (union o frees o concl o snd) asl (frees w));;

(* Abbreviations, for this file only (removed at the end), of the types of   *)
(* the adeles of a field on the type A, of the matrices of GL2 of the        *)
(* adeles, and of the matrices of GL2 of a completion at a prime.            *)

new_type_abbrev("ann2b_ad",
 `:((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("ann2b_gl",
 `:(((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`);;
new_type_abbrev("ann2b_lv",
 `:((num->A->bool)#(num->A->bool)->bool)^2^2`);;

(* ------------------------------------------------------------------------- *)
(* PART A. General lemmas.                                                   *)
(*                                                                           *)
(* A1. Right translates of a continuous function on a topological group      *)
(* that vanishes off a compact set.                                          *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_COMPACT_SUPPORT_RIGHT_TRANSLATE = prove
 (`!(G:A group) top (f:A->complex) a.
        topological_group G top /\
        continuous_map (top,euclidean) f /\
        (?cpt. compact_in top cpt /\ !x. ~(x IN cpt) ==> f x = Cx(&0)) /\
        a IN group_carrier G
        ==> continuous_map (top,euclidean)
              (\x. if x IN group_carrier G then f(group_mul G x a)
                   else Cx(&0)) /\
            ?cpt. compact_in top cpt /\
                  !x. ~(x IN cpt)
                      ==> (if x IN group_carrier G then f(group_mul G x a)
                           else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tg") (CONJUNCTS_THEN2
   (LABEL_TAC "cf") (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "a")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `cpt:A->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "van"))) THEN
  USE_THEN "tg" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN
   `continuous_map (top,top) (\x:A. group_mul G x a) /\
    continuous_map (top,top) (\x:A. group_mul G x (group_inv G a))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOMEOMORPHIC_IMP_CONTINUOUS_MAP THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [`G:A group`; `top:A topology`; rand(body(rand w))]
      TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS)) THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `(f:A->complex) o (\x:A. group_mul G x a)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[o_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\x:A. group_mul G x (group_inv G a)) cpt` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) ==> (~p ==> q)`) THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `group_mul G x a:A` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A2. The reflection x |-> f(x^-1) of a Hecke function of a pair (G,u) is   *)
(* a Hecke function when every double coset u x u is a finite union of left  *)
(* cosets of u.                                                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_FUNCTIONS_REFLECT = prove
 (`!(G:A group) u (r0:R ring) (f:A->R).
        u subgroup_of G /\
        (!x. x IN group_carrier G
             ==> FINITE {left_coset G y u | y | y IN right_coset G u x}) /\
        f IN hecke_functions G u r0
        ==> (\x. if x IN group_carrier G then f(group_inv G x)
                 else ring_0 r0) IN hecke_functions G u r0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2
   (LABEL_TAC "fin") MP_TAC)) THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2
   (LABEL_TAC "f2") (CONJUNCTS_THEN2 (LABEL_TAC "f3") (LABEL_TAC "f4")))) THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV];
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`y:A`; `x:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV_MUL] THEN
    ASM_SMT_TAC[GROUP_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE
      (\c:A->bool. {left_coset G y u | y |
                    y IN right_coset G u (group_inv G (@z. z IN c))})
      {left_coset G x u | x |
       x IN group_carrier G /\ ~((f:A->R) x = ring_0 r0)})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN USE_THEN "f4" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "fin" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_INV THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`]
      LEFT_COSET_SELECT_FORM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE; EXISTS_IN_GSPEC] THEN
  EXISTS_TAC `group_inv G x:A` THEN ASM_SIMP_TAC[GROUP_INV] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_inv G x:A`]
    LEFT_COSET_SELECT_FORM) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `(w:A) IN group_carrier G /\
    group_mul G (group_inv G x) w IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_RIGHT_COSET_INV] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A2b. The reflection of the indicator of the double coset u g u is the     *)
(* indicator of u g^-1 u.                                                    *)
(* ------------------------------------------------------------------------- *)

let HECKE_INDICATOR_REFLECT = prove
 (`!(G:A group) u (r0:R ring) g x.
        u subgroup_of G /\ g IN group_carrier G /\ x IN group_carrier G
        ==> hecke_indicator G u r0 g (group_inv G x) =
            hecke_indicator G u r0 (group_inv G g) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[hecke_indicator; IN_DOUBLE_COSET] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  EQ_TAC THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC; ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`group_inv G b:A`; `group_inv G a:A`] THEN
  ASM_SIMP_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `group_inv (G:A group)` o
      check (is_eq o concl)) THEN
    ASM_SIMP_TAC[GROUP_INV_INV; GROUP_INV_MUL; GROUP_MUL; GROUP_MUL_ASSOC;
                 GROUP_INV];
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_MUL; GROUP_INV; GROUP_INV_INV;
                 GROUP_MUL_ASSOC]]);;

(* The chosen element of a left coset lies in the group.                     *)

let LEFT_COSET_SELECT_IN_CARRIER = prove
 (`!(G:A group) u x.
        u subgroup_of G /\ x IN group_carrier G
        ==> (@y. y IN left_coset G x u) IN group_carrier G`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `x:A`] LEFT_COSET_SELECT_FORM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[subgroup_of; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A3. Complex Hecke functions of a pair (G,u): the clauses in the form      *)
(* used below; and the convolution f1 * f2 at x as the sum, over the left    *)
(* cosets c of u in the support of the reflection h of f2, of                *)
(* h(rep c) f1(x rep c). (The proof goes through a Haar measure that gives   *)
(* u the measure 1: the integral of f1(y) f2(y^-1 x), translated by x.)      *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_HECKE_FACTS = prove
 (`!(G:A group) u (f:A->complex).
        f IN hecke_functions G u complex_ring
        ==> (!x. ~(x IN group_carrier G) ==> f x = Cx(&0)) /\
            (!y x. y IN u /\ x IN group_carrier G
                   ==> f(group_mul G y x) = f x) /\
            (!y x. y IN u /\ x IN group_carrier G
                   ==> f(group_mul G x y) = f x) /\
            FINITE {left_coset G x u | x |
                    x IN group_carrier G /\ ~(f x = Cx(&0))}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let CBDANN2B_CONVOLUTION_REFLECTED = prove
 (`!(G:A group) top m u (f1:A->complex) (f2:A->complex) h x.
        haar_measure G top m /\ u subgroup_of G /\ compact_in top u /\
        measure_value m u = &1 /\
        f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring /\
        h IN hecke_functions G u complex_ring /\
        (!z. z IN group_carrier G ==> h z = f2(group_inv G z)) /\
        x IN group_carrier G
        ==> hecke_convolution G u complex_ring f1 f2 x =
            vsum {left_coset G z u | z |
                  z IN group_carrier G /\ ~(h z = Cx(&0))}
                 (\c. h(@z. z IN c) * f1(group_mul G x (@z. z IN c)))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h5" (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
    (zip ["a1"; "a2"; "a3"; "a4"]
         (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS th)))) THEN
  USE_THEN "h6" (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
    (zip ["b1"; "b2"; "b3"; "b4"]
         (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS th)))) THEN
  USE_THEN "h7" (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
    (zip ["c1"; "c2"; "c3"; "c4"]
         (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS th)))) THEN
  USE_THEN "h2" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `u:A->bool`;
    `f1:A->complex`; `f2:A->complex`; `x:A`]
   HAAR_MEASURE_INTEGRAL_HECKE_CONVOLUTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "b2" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  USE_THEN "h4" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`;
    `\y:A. (f1:A->complex) y * f2(group_mul G (group_inv G y) x)`; `x:A`]
   CBDANN2_HAAR_INTEGRAL_LEFT_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `m:A measure_space`; `u:A->bool`;
    `\z:A. (h:A->complex) z * f1(group_mul G x z)`;
    `{left_coset G z u | z |
      z IN group_carrier G /\ ~((h:A->complex) z = Cx(&0))}`]
   HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`z:A`; `w:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      BINOP_TAC THENL
       [USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G x (group_mul G z w):A = group_mul G (group_mul G x z) w`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
      USE_THEN "a3" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `z:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  USE_THEN "h4" (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDANN2_MEASURE_INTEGRAL_EQ THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  SUBST1_TAC THENL
   [USE_THEN "h1" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G x z)) x:A = group_inv G z`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                 GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  USE_THEN "h8" (fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_ACCEPT_TAC COMPLEX_MUL_SYM);;

(* ------------------------------------------------------------------------- *)
(* PART B. GL2 of the adeles: the kernel statement.                          *)
(*                                                                           *)
(* B1. The horocycle kernel sees a function only on GL2 of the adeles, and   *)
(* a right translation of the function is a right translation of the second  *)
(* variable of its kernel.                                                   *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_HOROCYCLE_TRANSLATE = prove
 (`!(k:A ring) (f:ann2b_gl->complex) f1 x y e.
        number_field k /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        e IN group_carrier(general_linear_group(adele_ring k)) /\
        (!z. z IN group_carrier(general_linear_group(adele_ring k))
             ==> f1 z =
                 f(group_mul (general_linear_group(adele_ring k)) z e))
        ==> cbd_horocycle k f1 x y =
            cbd_horocycle k f x
              (group_mul (general_linear_group(adele_ring k)) y e)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  REWRITE_TAC[cbd_horocycle; CBDANN2_GL_MUL] THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `hm = @m. haar_measure (ring_additive_group(adele_ring (k:A ring)))
                          (adele_topology k) m` THEN
  DISCH_THEN(LABEL_TAC "hm") THEN
  SUBGOAL_THEN
   `measure_carrier (hm:(ann2b_ad)measure_space) =
    ring_carrier(adele_ring (k:A ring))`
  (LABEL_TAC "mc") THENL
   [USE_THEN "hm" MP_TAC THEN
    REWRITE_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CBDANN2_MEASURE_INTEGRAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:ann2b_ad` THEN DISCH_TAC THEN
  ABBREV_TAC
   `nt:ann2b_gl =
    ring_mat2 (ring_1(adele_ring (k:A ring))) t (ring_0(adele_ring k))
              (ring_1(adele_ring k))` THEN
  SUBGOAL_THEN
   `(nt:ann2b_gl) IN
    group_carrier(general_linear_group(adele_ring (k:A ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "nt" THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_inv (general_linear_group(adele_ring k)) x) (nt:ann2b_gl) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group(adele_ring (k:A ring)))
      (group_mul (general_linear_group(adele_ring k))
         (group_inv (general_linear_group(adele_ring k)) x) (nt:ann2b_gl))
      y IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  USE_THEN "h5" (fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

let CBDANN2B_HOROCYCLE_EQ = prove
 (`!(k:A ring) (f:ann2b_gl->complex) f1 x y.
        number_field k /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k)) /\
        (!z. z IN group_carrier(general_linear_group(adele_ring k))
             ==> f1 z = f z)
        ==> cbd_horocycle k f1 x y = cbd_horocycle k f x y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:ann2b_gl->complex`; `f1:ann2b_gl->complex`;
    `x:ann2b_gl`; `y:ann2b_gl`;
    `group_id (general_linear_group(adele_ring (k:A ring))):ann2b_gl`]
   CBDANN2B_HOROCYCLE_TRANSLATE) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* B2. A function with a unit factorization above a finite set s, at a       *)
(* point x of GL2 of the adeles and a prime v of s: the component at v       *)
(* split off. The other factor is the archimedean factor times the product   *)
(* of the components at the other primes of s, or 0 if x is not integral at  *)
(* some prime outside s.                                                     *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_FIN_COMPONENTS = prove
 (`!(k:A ring) (x:ann2b_gl) p.
        (lambda i j.
           (((lambda i j. SND(x$i$j))
             :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j) p) =
        local_at k p x`,
  REWRITE_TAC[local_at] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let CBDANN2B_UNIT_FACT_SPLIT = prove
 (`!(k:A ring) s v (f:ann2b_gl->complex) fa fq fs x.
        FINITE s /\ v IN s /\
        is_unit_factorization k s f fa fq fs /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> f x =
            (fa(ring_matrix_map FST x) *
             (if !p. prime_ideal (ring_of_integers k) p /\
                     ~(p = {ring_0 k}) /\ ~(p IN s)
                     ==> local_at k p x IN local_integral_set k p
              then cproduct (s DELETE v) (\p. fs p (local_at k p x))
              else Cx(&0))) *
            fs v (local_at k v x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fs") (CONJUNCTS_THEN2
   (LABEL_TAC "vs") (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "x")))) THEN
  REWRITE_TAC[is_unit_factorization; RING_OF_INTEGERS] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u4") (CONJUNCTS_THEN2
   (LABEL_TAC "u5") (LABEL_TAC "u6"))) THEN
  REMOVE_THEN "u6" (MP_TAC o SPEC `x:ann2b_gl`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ring_matrix_map] THEN
  MP_TAC(REWRITE_RULE[ring_matrix_map]
   (ISPECL [`k:A ring`; `x:ann2b_gl`] ADELICGL2_SND_GL)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  REMOVE_THEN "u4" (MP_TAC o SPEC
   `(lambda i j. SND((x:ann2b_gl)$i$j))
    :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  REMOVE_THEN "u5" (MP_TAC o SPEC
   `(lambda i j. SND((x:ann2b_gl)$i$j))
    :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ASM_REWRITE_TAC[CBDANN2B_FIN_COMPONENTS] THEN
  ASM_CASES_TAC
   `!p. prime_ideal (ring_of_integers (k:A ring)) p /\
        ~(p = {ring_0 k}) /\ ~(p IN s)
        ==> local_at k p (x:ann2b_gl) IN local_integral_set k p` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(K ALL_TAC) THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`\p:A->bool. (fs:(A->bool)->ann2b_lv->complex) p
                     (local_at k p (x:ann2b_gl))`;
      `s:(A->bool)->bool`; `v:A->bool`] CPRODUCT_DELETE_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC COMPLEX_RING];
    ANTS_TAC THENL
     [ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* B3. Right multiplication of a point x of GL2 of the adeles by the         *)
(* embedding E_v(z) of an element of GL2(K_v): the archimedean part and the  *)
(* components at the other primes do not change, and the component at v is   *)
(* multiplied by z.                                                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_EMB_RIGHT_COMPONENTS = prove
 (`!(k:A ring) v (x:ann2b_gl) z.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        z IN group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
        ==> group_mul (general_linear_group(adele_ring k)) x
              (finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) v z)) IN
            group_carrier(general_linear_group(adele_ring k)) /\
            ring_matrix_map FST
              (group_mul (general_linear_group(adele_ring k)) x
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v z))) =
            ring_matrix_map FST x /\
            local_at k v
              (group_mul (general_linear_group(adele_ring k)) x
                (finite_gl_embedding k
                  (local_gl_embedding (ring_of_integers k) v z))) =
            group_mul
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) v)))
              (local_at k v x) z /\
            (!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                 ~(p = v)
                 ==> local_at k p
                       (group_mul (general_linear_group(adele_ring k)) x
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) v z))) =
                     local_at k p x)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] CBDANN2_EMB_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `z:ann2b_lv`)
   (CONJUNCTS_THEN2 (K ALL_TAC) (fun th -> LABEL_TAC "e3"
     (GEN `q:A->bool` (SPECL [`q:A->bool`; `z:ann2b_lv`] th))))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `ez:ann2b_gl =
    finite_gl_embedding k
      (local_gl_embedding (ring_of_integers (k:A ring)) v (z:ann2b_lv))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ez") (LABEL_TAC "ea")) THEN
  MP_TAC(MATCH_MP CBDANN2_HOM
   (ISPEC `k:A ring` GROUP_HOMOMORPHISM_GL2_ADELE_ARCH)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "a4")))) THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k})
        ==> local_at k q
              (group_mul (general_linear_group(adele_ring k)) x
                         (ez:ann2b_gl)) =
            group_mul
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) q)))
              (local_at k q x)
              (if q = v then z
               else group_id
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) q)))) /\
            local_at k q x IN
            group_carrier
              (general_linear_group
                (fraction_ring(adic_completion_ring (ring_of_integers k) q)))`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q:A->bool`] CBDANN2_LOCAL_AT_HOM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CBDANN2_HOM) THEN
    USE_THEN "e3" (MP_TAC o SPEC `q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "a4" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN USE_THEN "a1" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "loc" (MP_TAC o SPEC `v:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* B4. Two unit factorizations above s with the same archimedean factor and  *)
(* the same components except at v, at a point x of GL2 of the adeles: a     *)
(* common factor b with f x = b fs_v(x_v), f' x = b h(x_v) and               *)
(* f(x E_v(z)) = b fs_v(x_v z) for every z in GL2(K_v).                      *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_UNIT_FACT_PAIR = prove
 (`!(k:A ring) s v (f:ann2b_gl->complex) fa fq fs f' fq' h x.
        number_field k /\ FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        v IN s /\
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa fq'
          (\q. if q = v then h else fs q) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> ?b. f x = b * fs v (local_at k v x) /\
                f' x = b * h (local_at k v x) /\
                !z. z IN group_carrier
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) v)))
                    ==> f(group_mul (general_linear_group(adele_ring k)) x
                           (finite_gl_embedding k
                             (local_gl_embedding (ring_of_integers k) v z))) =
                        b * fs v
                             (group_mul
                               (general_linear_group
                                 (fraction_ring
                                   (adic_completion_ring
                                     (ring_of_integers k) v)))
                               (local_at k v x) z)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h3" (MP_TAC o SPEC `v:A->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pv") (LABEL_TAC "nv")) THEN
  ABBREV_TAC
   `b = (fa:((A->complex)->complex)^2^2->complex)
          (ring_matrix_map FST (x:ann2b_gl)) *
        (if !p. prime_ideal (ring_of_integers (k:A ring)) p /\
                ~(p = {ring_0 k}) /\ ~(p IN s)
                ==> local_at k p x IN local_integral_set k p
         then cproduct (s DELETE v)
                (\p. (fs:(A->bool)->ann2b_lv->complex) p (local_at k p x))
         else Cx(&0))` THEN
  EXISTS_TAC `b:complex` THEN
  CBDANN2B_CONJ_THEN ["h2"; "h4"; "h5"; "h7"]
   (MP_TAC o MATCH_MP CBDANN2B_UNIT_FACT_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CBDANN2B_CONJ_THEN ["h2"; "h4"; "h6"; "h7"]
   (MP_TAC o MATCH_MP CBDANN2B_UNIT_FACT_SPLIT) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `cproduct (s DELETE v)
      (\p. (if p = v then h else (fs:(A->bool)->ann2b_lv->complex) p)
           (local_at (k:A ring) p (x:ann2b_gl))) =
    cproduct (s DELETE v) (\p. fs p (local_at k p x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:ann2b_lv` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `x:ann2b_gl`; `z:ann2b_lv`]
    CBDANN2B_EMB_RIGHT_COMPONENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `xz:ann2b_gl =
    group_mul (general_linear_group(adele_ring (k:A ring))) x
      (finite_gl_embedding k
        (local_gl_embedding (ring_of_integers k) v (z:ann2b_lv)))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2
   (LABEL_TAC "m2") (CONJUNCTS_THEN2 (LABEL_TAC "m3") (LABEL_TAC "m4")))) THEN
  CBDANN2B_CONJ_THEN ["h2"; "h4"; "h5"; "m1"]
   (MP_TAC o MATCH_MP CBDANN2B_UNIT_FACT_SPLIT) THEN
  USE_THEN "m2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "m3" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `(!p. prime_ideal (ring_of_integers (k:A ring)) p /\
         ~(p = {ring_0 k}) /\ ~(p IN s)
         ==> local_at k p (xz:ann2b_gl) IN local_integral_set k p) <=>
    (!p. prime_ideal (ring_of_integers k) p /\
         ~(p = {ring_0 k}) /\ ~(p IN s)
         ==> local_at k p (x:ann2b_gl) IN local_integral_set k p)`
  SUBST1_TAC THENL
   [USE_THEN "m4" MP_TAC THEN USE_THEN "h4" MP_TAC THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct (s DELETE v)
      (\p. (fs:(A->bool)->ann2b_lv->complex) p
           (local_at (k:A ring) p (xz:ann2b_gl))) =
    cproduct (s DELETE v) (\p. fs p (local_at k p (x:ann2b_gl)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    USE_THEN "m4" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* B5. ANN_HOROCYCLE_VSUM (FLT/cbd_ann_kernel.ml) for a sum over any         *)
(* finite set.                                                               *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_HOROCYCLE_VSUM_FINITE = prove
 (`!(k:A ring) (t:C->bool) (c:C->complex) (fj:C->ann2b_gl->complex) x y.
        number_field k /\ FINITE t /\
        (!i. i IN t
             ==> continuous_map
                   (general_linear_topology (adele_ring k) (adele_topology k),
                    euclidean) (fj i) /\
                 (?cpt. compact_in
                          (general_linear_topology (adele_ring k)
                             (adele_topology k)) cpt /\
                        !z. ~(z IN cpt) ==> fj i z = Cx(&0))) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_horocycle k (\z. vsum t (\i. c i * fj i z)) x y =
            vsum t (\i. c i * cbd_horocycle k (fj i) x y)`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  ABBREV_TAC `m = CARD(t:C->bool)` THEN
  MP_TAC(ISPECL [`t:C->bool`; `m:num`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_THEN `en:num->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "en1") (LABEL_TAC "en2"))) THEN
  SUBGOAL_THEN
   `!w:C->complex. vsum t w = vsum {j | j < m} (\j. w((en:num->C) j))`
  (LABEL_TAC "vs") THENL
   [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ_GENERAL THEN
    EXISTS_TAC `en:num->C` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "vs" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:num`; `\j:num. (c:C->complex)(en j)`;
    `\j:num. (fj:C->ann2b_gl->complex)(en j)`; `x:ann2b_gl`; `y:ann2b_gl`]
   ANN_HOROCYCLE_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "h3" MATCH_MP_TAC THEN USE_THEN "en1" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* B6. The constant term sees a function only on GL2: it is a sum of values  *)
(* at chosen elements of left cosets.                                        *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_CT_CUTOFF = prove
 (`!(k:B ring) u x (f:B^2^2->complex) f1.
        u subgroup_of general_linear_group k /\ ring_unit k x /\
        (!y. y IN group_carrier(general_linear_group k) ==> f1 y = f y)
        ==> gl2_hecke_constant_term k u x complex_ring f1 =
            gl2_hecke_constant_term k u x complex_ring f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; gl2_hecke_constant_term] THEN
  X_GEN_TAC `mn:int#int` THEN MATCH_MP_TAC RING_SUM_EQ THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC LEFT_COSET_SELECT_IN_CARRIER THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC GROUP_ZPOW) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_UNIT_1; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* B7. At a place: every double coset of U_v is a finite union of left       *)
(* cosets (GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON of               *)
(* FLT/localgl2.ml at the plain datum of ANN_PLACE_DATUM), so the            *)
(* reflection of a spherical function is spherical.                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_PLACE_FINITE =
  let pd = UNDISCH(SPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) in
  let cs = CONJUNCTS pd in
  let mem =
   `(x0:ann2b_lv) IN
    group_carrier
     (general_linear_group
       (fraction_ring
         (adic_completion_ring (ring_of_integers (k:A ring)) v)))` in
  let th = MP (SPEC `x0:ann2b_lv` (ISPECL cbdann2_place_terms
                 GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON))
              (end_itlist CONJ
                [el 0 cs; el 1 cs; el 2 cs; el 3 cs; ASSUME mem]) in
  GENL [`k:A ring`; `v:A->bool`] (DISCH (hd(hyp pd))
   (GEN `x0:ann2b_lv` (DISCH mem
     (REWRITE_RULE[GSYM(el 4 cs)] th))));;

let CBDANN2B_PLACE_REFLECT = prove
 (`!(k:A ring) v (hf:ann2b_lv->complex).
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ hf IN cbd_local_spherical k v
        ==> (\x. if x IN group_carrier
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) v)))
                 then hf(group_inv
                          (general_linear_group
                            (fraction_ring
                              (adic_completion_ring (ring_of_integers k) v)))
                          x)
                 else Cx(&0)) IN cbd_local_spherical k v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v))
     :(ann2b_lv)group`;
    `local_integral_set (k:A ring) v`; `complex_ring`;
    `hf:ann2b_lv->complex`] HECKE_FUNCTIONS_REFLECT) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`k:A ring`; `v:A->bool`] CBDANN2_PLACE_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o el 6 o CONJUNCTS)];
    MATCH_MP_TAC CBDANN2B_PLACE_FINITE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* B8. The setting of ANN_SATAKE_KERNEL at a point w of GL2 of the adeles,   *)
(* with hr a spherical function that is the reflection of hf on GL2(K_v): f  *)
(* is right invariant under E_v(U_v), and f' w is the sum over the left      *)
(* cosets c of U_v in the support of hr of hr(rep c) f(w E_v(rep c)).        *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_KERNEL_POINTWISE = prove
 (`!(k:A ring) v hf hr s (f:ann2b_gl->complex) fa fq fs f' fq' w.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        v IN s /\
        hf IN cbd_local_spherical k v /\ fs v IN cbd_local_spherical k v /\
        hr IN cbd_local_spherical k v /\
        (!z. z IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
             ==> hr z =
                 hf(group_inv
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))) z)) /\
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa fq'
          (\q. if q = v
               then hecke_convolution
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                      (local_integral_set k v) complex_ring (fs v) hf
               else fs q) /\
        w IN group_carrier(general_linear_group(adele_ring k))
        ==> (!c. c IN local_integral_set k v
                 ==> f(group_mul (general_linear_group(adele_ring k)) w
                        (finite_gl_embedding k
                          (local_gl_embedding (ring_of_integers k) v c))) =
                     f w) /\
            f' w =
            vsum {left_coset
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                    z (local_integral_set k v) | z |
                  z IN group_carrier
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) v))) /\
                  ~(hr z = Cx(&0))}
                 (\c. hr(@z. z IN c) *
                      f(group_mul (general_linear_group(adele_ring k)) w
                         (finite_gl_embedding k
                           (local_gl_embedding (ring_of_integers k) v
                             (@z. z IN c)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cbd_local_spherical] THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"] (fun npn ->
    let pf = CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn) in
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     ["haar",el 3 pf; "vol",el 4 pf; "cpt",el 5 pf; "sub",el 6 pf] THEN
    LABEL_TAC "l1" (CONJUNCT1(MATCH_MP CBDANN2_HOM
      (MATCH_MP CBDANN2_LOCAL_AT_HOM npn)))) THEN
  CBDANN2B_CONJ_THEN ["h1"; "h4"; "h5"; "h6"; "h11"; "h12"; "h13"]
   (MP_TAC o MATCH_MP CBDANN2B_UNIT_FACT_PAIR) THEN
  ABBREV_TAC
   `gv:(ann2b_lv)group =
    general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) v))` THEN
  ABBREV_TAC
   `ga:(ann2b_gl)group = general_linear_group (adele_ring (k:A ring))` THEN
  ABBREV_TAC
   `emb (z:ann2b_lv):ann2b_gl =
    finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) v z)` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex` (CONJUNCTS_THEN2 (LABEL_TAC "p1")
   (CONJUNCTS_THEN2 (LABEL_TAC "p2") (LABEL_TAC "p3")))) THEN
  USE_THEN "h8" (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
    (zip ["a1"; "a2"; "a3"; "a4"]
         (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS th)))) THEN
  USE_THEN "h9" (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
    (zip ["c1"; "c2"; "c3"; "c4"]
         (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS th)))) THEN
  SUBGOAL_THEN `local_at (k:A ring) v (w:ann2b_gl) IN group_carrier gv`
  (LABEL_TAC "wv") THENL
   [USE_THEN "l1" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "sub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:ann2b_lv` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:ann2b_lv) IN group_carrier gv` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "p3" (MP_TAC o SPEC `c:ann2b_lv`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "p1" SUBST1_TAC THEN AP_TERM_TAC THEN
    USE_THEN "a3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "p2" SUBST1_TAC THEN
  CBDANN2B_CONJ_THEN
   ["haar"; "sub"; "cpt"; "vol"; "h8"; "h7"; "h9"; "h10"; "wv"]
   (MP_TAC o MATCH_MP CBDANN2B_CONVOLUTION_REFLECTED) THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "c4" (fun th -> SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; th]) THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `z:ann2b_lv` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(@y:ann2b_lv. y IN left_coset gv z (local_integral_set (k:A ring) v)) IN
    group_carrier gv`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEFT_COSET_SELECT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "p3" (fun th -> ASM_SIMP_TAC[th]) THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* B9. In the same setting the kernel H_f x is right invariant under         *)
(* E_v(U_v) in its second variable.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_KERNEL_RIGHT_INVARIANT = prove
 (`!(k:A ring) v hf hr s (f:ann2b_gl->complex) fa fq fs f' fq' x.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        v IN s /\
        hf IN cbd_local_spherical k v /\ fs v IN cbd_local_spherical k v /\
        hr IN cbd_local_spherical k v /\
        (!z. z IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
             ==> hr z =
                 hf(group_inv
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))) z)) /\
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa fq'
          (\q. if q = v
               then hecke_convolution
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                      (local_integral_set k v) complex_ring (fs v) hf
               else fs q) /\
        x IN group_carrier(general_linear_group(adele_ring k))
        ==> !w c. w IN group_carrier(general_linear_group(adele_ring k)) /\
                  c IN local_integral_set k v
                  ==> cbd_horocycle k f x
                        (group_mul (general_linear_group(adele_ring k)) w
                          (finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) v c))) =
                      cbd_horocycle k f x w`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MAP_EVERY X_GEN_TAC [`w:ann2b_gl`; `c:ann2b_lv`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wm") (LABEL_TAC "cm")) THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"] (fun npn ->
    LABEL_TAC "sub" (el 6 (CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn)))) THEN
  CBDANN2B_CONJ_THEN ["h2"; "h3"] (fun pn ->
    LABEL_TAC "e1" (CONJUNCT1(MATCH_MP CBDANN2_EMB_FACTS pn))) THEN
  SUBGOAL_THEN
   `(c:ann2b_lv) IN
    group_carrier
     (general_linear_group
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)))`
  (LABEL_TAC "cg") THENL
   [USE_THEN "sub" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subgroup_of]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "e1" (MP_TAC o SPEC `c:ann2b_lv`) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ec" o CONJUNCT1)] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDANN2B_HOROCYCLE_TRANSLATE THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:ann2b_gl` THEN DISCH_THEN(LABEL_TAC "zm") THEN
  CONV_TAC SYM_CONV THEN
  CBDANN2B_CONJ_THEN
   ["h1"; "h2"; "h3"; "h4"; "h5"; "h6"; "h7"; "h8"; "h9"; "h10"; "h11";
    "h12"; "zm"]
   (MP_TAC o CONJUNCT1 o MATCH_MP CBDANN2B_KERNEL_POINTWISE) THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* B10. A function with a unit factorization, cut off outside GL2 of the     *)
(* adeles, is a factorizable test function of the tree, so continuous and 0  *)
(* off a compact set (IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT of  *)
(* FLT/cuspcyclic.ml); GL2 of the adeles is a topological group.             *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_UNIT_FACT_CONTINUOUS_COMPACT = prove
 (`!(k:A ring) s (f:ann2b_gl->complex) fa fq fs.
        number_field k /\ is_unit_factorization k s f fa fq fs
        ==> topological_group
              (general_linear_group(adele_ring k):(ann2b_gl)group)
              (general_linear_topology (adele_ring k) (adele_topology k)) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean)
              (\w. if w IN group_carrier(general_linear_group(adele_ring k))
                   then f w else Cx(&0)) /\
            ?cpt. compact_in
                    (general_linear_topology (adele_ring k) (adele_topology k))
                    cpt /\
                  !w. ~(w IN cpt)
                      ==> (if w IN group_carrier
                                    (general_linear_group(adele_ring k))
                           then f w else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `k:A ring` EXISTS_HAAR_MEASURE_GL2_ADELE_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w:ann2b_gl.
        if w IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        then (f:ann2b_gl->complex) w else Cx(&0)`]
   IS_FACTORIZABLE_TEST_FN_CONTINUOUS_COMPACT_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[is_factorizable_test_fn] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [is_unit_factorization]) THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`fa:((A->complex)->complex)^2^2->complex`;
      `fq:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2->complex`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `cpt:ann2b_gl->bool` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `cpt:ann2b_gl->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:ann2b_gl` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:ann2b_gl`) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* B11. The kernel of a finite sum of right translates of a continuous       *)
(* function f0 that vanishes off a compact set: the sum of the kernels of f0 *)
(* with the second variable translated (ANN_HOROCYCLE_VSUM for the           *)
(* translates cut off outside GL2 of the adeles).                            *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_HOROCYCLE_TRANSLATES_SUM = prove
 (`!(k:A ring) (f0:ann2b_gl->complex) (t:C->bool) (c:C->complex)
    (ee:C->ann2b_gl) x y.
        number_field k /\ FINITE t /\
        topological_group
          (general_linear_group(adele_ring k):(ann2b_gl)group)
          (general_linear_topology (adele_ring k) (adele_topology k)) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f0 /\
        (?cpt. compact_in
                 (general_linear_topology (adele_ring k) (adele_topology k))
                 cpt /\
               !w. ~(w IN cpt) ==> f0 w = Cx(&0)) /\
        (!i. i IN t
             ==> ee i IN group_carrier(general_linear_group(adele_ring k))) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_horocycle k
              (\w. vsum t
                    (\i. c i *
                         f0(group_mul (general_linear_group(adele_ring k))
                              w (ee i)))) x y =
            vsum t
             (\i. c i *
                  cbd_horocycle k f0 x
                    (group_mul (general_linear_group(adele_ring k))
                       y (ee i)))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `t:C->bool`; `c:C->complex`;
    `\(i:C) (w:ann2b_gl).
        if w IN group_carrier(general_linear_group(adele_ring (k:A ring)))
        then (f0:ann2b_gl->complex)
               (group_mul (general_linear_group(adele_ring k)) w (ee i))
        else Cx(&0)`;
    `x:ann2b_gl`; `y:ann2b_gl`] CBDANN2B_HOROCYCLE_VSUM_FINITE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_COMPACT_SUPPORT_RIGHT_TRANSLATE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (lhand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; GEN_REWRITE_TAC LAND_CONV [th]]) THENL
   [MATCH_MP_TAC CBDANN2B_HOROCYCLE_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:ann2b_gl` THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:C` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC CBDANN2B_HOROCYCLE_TRANSLATE THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* B12. In the setting of B8: H_f' x y is the sum over the left cosets c of  *)
(* U_v in the support of hr of hr(rep c) H_f x (y E_v(rep c)).               *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_KERNEL_SUM = prove
 (`!(k:A ring) v hf hr s (f:ann2b_gl->complex) fa fq fs f' fq' x y.
        number_field k /\ prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0 k}) /\ FINITE s /\
        (!p. p IN s
             ==> prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})) /\
        v IN s /\
        hf IN cbd_local_spherical k v /\ fs v IN cbd_local_spherical k v /\
        hr IN cbd_local_spherical k v /\
        (!z. z IN group_carrier
                   (general_linear_group
                     (fraction_ring
                       (adic_completion_ring (ring_of_integers k) v)))
             ==> hr z =
                 hf(group_inv
                     (general_linear_group
                       (fraction_ring
                         (adic_completion_ring (ring_of_integers k) v))) z)) /\
        is_unit_factorization k s f fa fq fs /\
        is_unit_factorization k s f' fa fq'
          (\q. if q = v
               then hecke_convolution
                      (general_linear_group
                        (fraction_ring
                          (adic_completion_ring (ring_of_integers k) v)))
                      (local_integral_set k v) complex_ring (fs v) hf
               else fs q) /\
        x IN group_carrier(general_linear_group(adele_ring k)) /\
        y IN group_carrier(general_linear_group(adele_ring k))
        ==> cbd_horocycle k f' x y =
            vsum {left_coset
                    (general_linear_group
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) v)))
                    z (local_integral_set k v) | z |
                  z IN group_carrier
                        (general_linear_group
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) v))) /\
                  ~(hr z = Cx(&0))}
                 (\c. hr(@z. z IN c) *
                      cbd_horocycle k f x
                        (group_mul (general_linear_group(adele_ring k)) y
                          (finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) v
                              (@z. z IN c)))))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"] (fun npn ->
    LABEL_TAC "sub" (el 6 (CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn)))) THEN
  CBDANN2B_CONJ_THEN ["h2"; "h3"] (fun pn ->
    let e1 = SPEC `z:ann2b_lv` (CONJUNCT1(MATCH_MP CBDANN2_EMB_FACTS pn)) in
    LABEL_TAC "e1" (GEN `z:ann2b_lv`
      (DISCH (lhand(concl e1)) (CONJUNCT1(UNDISCH e1))))) THEN
  CBDANN2B_CONJ_THEN ["h1"; "h11"] (fun th ->
    let cc = CONJUNCTS(MATCH_MP CBDANN2B_UNIT_FACT_CONTINUOUS_COMPACT th) in
    LABEL_TAC "tg" (el 0 cc) THEN LABEL_TAC "cont" (el 1 cc) THEN
    LABEL_TAC "csup" (el 2 cc)) THEN
  USE_THEN "h9" (fun th -> LABEL_TAC "c4" (el 3 (CONJUNCTS
    (MATCH_MP CBDANN2B_HECKE_FACTS
      (REWRITE_RULE[cbd_local_spherical] th))))) THEN
  CBDANN2B_ASSUMS_THEN
   ["h1"; "h2"; "h3"; "h4"; "h5"; "h6"; "h7"; "h8"; "h9"; "h10"; "h11";
    "h12"]
   (fun ths ->
      let wm =
       `(w:ann2b_gl) IN
        group_carrier(general_linear_group(adele_ring (k:A ring)))` in
      LABEL_TAC "pw" (GEN `w:ann2b_gl` (DISCH wm (CONJUNCT2
        (MATCH_MP CBDANN2B_KERNEL_POINTWISE
          (end_itlist CONJ (ths @ [ASSUME wm]))))))) THEN
  ABBREV_TAC
   `gv:(ann2b_lv)group =
    general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) v))` THEN
  ABBREV_TAC
   `ga:(ann2b_gl)group = general_linear_group (adele_ring (k:A ring))` THEN
  ABBREV_TAC
   `emb (z:ann2b_lv):ann2b_gl =
    finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) v z)` THEN
  SUBGOAL_THEN
   `!z:ann2b_lv.
        z IN group_carrier gv
        ==> (emb:ann2b_lv->ann2b_gl)
              (@y. y IN left_coset gv z (local_integral_set (k:A ring) v)) IN
            group_carrier ga`
  (LABEL_TAC "em") THENL
   [X_GEN_TAC `z:ann2b_lv` THEN DISCH_TAC THEN
    USE_THEN "e1" MATCH_MP_TAC THEN
    MATCH_MP_TAC LEFT_COSET_SELECT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\w:ann2b_gl. if w IN group_carrier (ga:(ann2b_gl)group)
                  then (f:ann2b_gl->complex) w else Cx(&0)`;
    `{left_coset gv z (local_integral_set (k:A ring) v) | z |
      z IN group_carrier (gv:(ann2b_lv)group) /\
      ~((hr:ann2b_lv->complex) z = Cx(&0))}`;
    `\c:ann2b_lv->bool. (hr:ann2b_lv->complex)(@z. z IN c)`;
    `\c:ann2b_lv->bool. (emb:ann2b_lv->ann2b_gl)(@z. z IN c)`;
    `x:ann2b_gl`; `y:ann2b_gl`] CBDANN2B_HOROCYCLE_TRANSLATES_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
    USE_THEN "em" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (lhand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; GEN_REWRITE_TAC LAND_CONV [th]]) THENL
   [MATCH_MP_TAC CBDANN2B_HOROCYCLE_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:ann2b_gl` THEN DISCH_TAC THEN
    USE_THEN "pw" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `z:ann2b_lv` THEN STRIP_TAC THEN
    USE_THEN "em" (MP_TAC o SPEC `z:ann2b_lv`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `z:ann2b_lv` THEN STRIP_TAC THEN
    USE_THEN "em" (MP_TAC o SPEC `z:ann2b_lv`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC CBDANN2B_HOROCYCLE_EQ THEN
    ASM_SIMP_TAC[GROUP_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* B13. The kernel statement for a spherical function hr that is the         *)
(* reflection of hf on GL2(K_v): the coset sum of B12 is the integral over   *)
(* GL2(K_v) of hr(g) H_f x (y E_v(g))                                        *)
(* (HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS; U_v has measure 1), and        *)
(* ANN_SATAKE_ADELIC applies to it.                                          *)
(* (The statement is the text of ANN_SATAKE_KERNEL with hr in the place of   *)
(* the reflected function.)                                                  *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_SATAKE_KERNEL_GEN = prove
 (`!(k:A ring) (v:A->bool) pu hf hr s f fa fq fs f' fq' x y. number_field k /\
   (prime_ideal (ring_of_integers k) (v) /\ ~((v) = {ring_0 k})) /\
   ring_irreducible (adic_completion_ring (ring_of_integers k) (v)) pu /\
   FINITE s /\ (!p. p IN s ==> (prime_ideal (ring_of_integers k) (p) /\ ~((p)
      = {ring_0 k}))) /\ v IN s /\ hf IN cbd_local_spherical k v /\ fs v IN
   cbd_local_spherical k v /\ hr IN cbd_local_spherical k v /\ (!z. z IN
    group_carrier (general_linear_group (fraction_ring(adic_completion_ring
       (ring_of_integers k) (v)))) ==> hr z = hf(group_inv
     (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) (v)))) z)) /\ is_unit_factorization k s f fa fq
   fs /\ is_unit_factorization k s f' fa fq' (\q. if q = v then
    (hecke_convolution (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
     (local_integral_set k (v)) complex_ring (fs v) (hf)) else fs q) /\ x IN
   group_carrier(general_linear_group(adele_ring k)) /\ y IN
   group_carrier(general_linear_group(adele_ring k)) ==> cbd_horocycle k f' x
   y = vsum {mn | ~((gl2_hecke_constant_term
     (fraction_ring(adic_completion_ring (ring_of_integers k) (v)))
     (local_integral_set k (v)) (ring_fractionate (adic_completion_ring
       (ring_of_integers k) (v)) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) (v)) a} (pu)) complex_ring (hr)) mn = Cx(&0))}
   (\mn. (gl2_hecke_constant_term (fraction_ring(adic_completion_ring
       (ring_of_integers k) (v))) (local_integral_set k (v))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) (v)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) (v)) a} (pu))
     complex_ring (hr)) mn * cbd_horocycle k f x (ring_matrix_mul (adele_ring
      k) ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
        ((group_mul (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) (v)))) (group_zpow (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_mat2 ((ring_fractionate (adic_completion_ring
               (ring_of_integers k) (v)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) (v)) a}) pu) (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
               (v)))) (ring_1 (fraction_ring(adic_completion_ring
               (ring_of_integers k) (v))))) (FST mn)) (group_zpow
           (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_mat2 (ring_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
               (v)))) (ring_0 (fraction_ring(adic_completion_ring
               (ring_of_integers k) (v)))) ((ring_fractionate
              (adic_completion_ring (ring_of_integers k) (v)) {a |
              ring_regular (adic_completion_ring (ring_of_integers k) (v))
              a}) pu)) (SND mn))))))) (y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDANN2_GL_MUL] THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  CBDANN2B_CONJ_THEN
   ["h1"; "h2"; "h3"; "h5"; "h6"; "h7"; "h8"; "h9"; "h10"; "h11"; "h12";
    "h13"; "h14"; "h15"]
   (SUBST1_TAC o MATCH_MP CBDANN2B_KERNEL_SUM) THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"] (fun npn ->
    let pf = CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn) in
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     ["haar",el 3 pf; "vol",el 4 pf; "cpt",el 5 pf; "sub",el 6 pf]) THEN
  CBDANN2B_CONJ_THEN ["h2"; "h3"] (fun pn ->
    let ef = CONJUNCTS(MATCH_MP CBDANN2_EMB_FACTS pn) in
    LABEL_TAC "e1" (el 0 ef) THEN
    LABEL_TAC "e2" (MATCH_MP (TAUT `p ==> ~ ~p`) (el 1 ef))) THEN
  CBDANN2B_CONJ_THEN
   ["h1"; "h2"; "h3"; "h5"; "h6"; "h7"; "h8"; "h9"; "h10"; "h11"; "h12";
    "h13"; "h14"]
   (LABEL_TAC "ri" o MATCH_MP CBDANN2B_KERNEL_RIGHT_INVARIANT) THEN
  USE_THEN "h10" (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
    (zip ["c1"; "c2"; "c3"; "c4"]
         (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS
           (REWRITE_RULE[cbd_local_spherical] th))))) THEN
  SUBGOAL_THEN
   `!t w. t IN ring_carrier(adele_ring (k:A ring)) /\
          w IN group_carrier(general_linear_group(adele_ring k))
          ==> cbd_horocycle k (f:ann2b_gl->complex) x
                (group_mul (general_linear_group(adele_ring k))
                   (ring_mat2 (ring_1(adele_ring k)) t (ring_0(adele_ring k))
                              (ring_1(adele_ring k))) w) =
              cbd_horocycle k f x w`
  (LABEL_TAC "ln") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CBDANN2_GL_MUL] THEN
    MATCH_MP_TAC CBDANN2_HOROCYCLE_UNIPOTENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `pu:num->A->bool`; `hr:ann2b_lv->complex`;
    `cbd_horocycle (k:A ring) (f:ann2b_gl->complex) x`; `y:ann2b_gl`]
   (REWRITE_RULE[CBDANN2_GL_MUL] ANN_SATAKE_ADELIC)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `gv:(ann2b_lv)group =
    general_linear_group
      (fraction_ring
        (adic_completion_ring (ring_of_integers (k:A ring)) v))` THEN
  ABBREV_TAC
   `ga:(ann2b_gl)group = general_linear_group (adele_ring (k:A ring))` THEN
  ABBREV_TAC
   `emb (z:ann2b_lv):ann2b_gl =
    finite_gl_embedding (k:A ring)
      (local_gl_embedding (ring_of_integers k) v z)` THEN
  W(fun (asl,w) ->
    let hth = concl(assoc "haar" asl) in
    MP_TAC(ISPECL
     [rand(rator(rator hth)); rand(rator hth); rand hth;
      `local_integral_set (k:A ring) v`; rand(rand w); rand(rator(lhand w))]
     HAAR_MEASURE_INTEGRAL_FINITE_LEFT_COSETS)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`z:ann2b_lv`; `w:ann2b_lv`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(w:ann2b_lv) IN group_carrier gv` ASSUME_TAC THENL
       [USE_THEN "sub" (MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [subgroup_of]) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      BINOP_TAC THENL
       [USE_THEN "c3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "e2" (MP_TAC o SPECL [`z:ann2b_lv`; `w:ann2b_lv`] o
        REWRITE_RULE[]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "e1" (MP_TAC o SPEC `w:ann2b_lv`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      USE_THEN "e1" (MP_TAC o SPEC `z:ann2b_lv`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
      SUBGOAL_THEN
       `group_mul ga y
          (group_mul ga ((emb:ann2b_lv->ann2b_gl) z) (emb w)) =
        group_mul ga (group_mul ga y (emb z)) (emb w)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_ASSOC]; ALL_TAC] THEN
      USE_THEN "ri" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      X_GEN_TAC `z:ann2b_lv` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ1_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* ANN_SATAKE_KERNEL: B13 for the reflection of hf cut off outside           *)
(* GL2(K_v), which is spherical (CBDANN2B_PLACE_REFLECT) and has the         *)
(* constant term of (\g. hf(g^-1)) (CBDANN2B_CT_CUTOFF).                     *)
(* ------------------------------------------------------------------------- *)

let ANN_SATAKE_KERNEL = prove
 (`!(k:A ring) (v:A->bool) pu hf s f fa fq fs f' fq' x y. number_field k /\
   (prime_ideal (ring_of_integers k) (v) /\ ~((v) = {ring_0 k})) /\
   ring_irreducible (adic_completion_ring (ring_of_integers k) (v)) pu /\
   FINITE s /\ (!p. p IN s ==> (prime_ideal (ring_of_integers k) (p) /\ ~((p)
      = {ring_0 k}))) /\ v IN s /\ hf IN cbd_local_spherical k v /\ fs v IN
   cbd_local_spherical k v /\ is_unit_factorization k s f fa fq fs /\
   is_unit_factorization k s f' fa fq' (\q. if q = v then (hecke_convolution
     (general_linear_group (fraction_ring(adic_completion_ring
        (ring_of_integers k) (v)))) (local_integral_set k (v)) complex_ring
     (fs v) (hf)) else fs q) /\ x IN
   group_carrier(general_linear_group(adele_ring k)) /\ y IN
   group_carrier(general_linear_group(adele_ring k)) ==> cbd_horocycle k f' x
   y = vsum {mn | ~((gl2_hecke_constant_term
     (fraction_ring(adic_completion_ring (ring_of_integers k) (v)))
     (local_integral_set k (v)) (ring_fractionate (adic_completion_ring
       (ring_of_integers k) (v)) {a | ring_regular (adic_completion_ring
       (ring_of_integers k) (v)) a} (pu)) complex_ring ((\g. hf(group_inv
        (general_linear_group (fraction_ring(adic_completion_ring
           (ring_of_integers k) (v)))) g)))) mn = Cx(&0))} (\mn.
    (gl2_hecke_constant_term (fraction_ring(adic_completion_ring
       (ring_of_integers k) (v))) (local_integral_set k (v))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) (v)) {a |
      ring_regular (adic_completion_ring (ring_of_integers k) (v)) a} (pu))
     complex_ring ((\g. hf(group_inv (general_linear_group
         (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
        g)))) mn * cbd_horocycle k f x (ring_matrix_mul (adele_ring k)
     ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
        ((group_mul (general_linear_group (fraction_ring(adic_completion_ring
             (ring_of_integers k) (v)))) (group_zpow (general_linear_group
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_mat2 ((ring_fractionate (adic_completion_ring
               (ring_of_integers k) (v)) {a | ring_regular
              (adic_completion_ring (ring_of_integers k) (v)) a}) pu) (ring_0
             (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
               (v)))) (ring_1 (fraction_ring(adic_completion_ring
               (ring_of_integers k) (v))))) (FST mn)) (group_zpow
           (general_linear_group (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_mat2 (ring_1
             (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
            (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
               (v)))) (ring_0 (fraction_ring(adic_completion_ring
               (ring_of_integers k) (v)))) ((ring_fractionate
              (adic_completion_ring (ring_of_integers k) (v)) {a |
              ring_regular (adic_completion_ring (ring_of_integers k) (v))
              a}) pu)) (SND mn))))))) (y)))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"; "h8"]
   (LABEL_TAC "rs" o MATCH_MP CBDANN2B_PLACE_REFLECT) THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"] (fun npn ->
    let pf = CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn) in
    LABEL_TAC "sub" (el 6 pf) THEN
    USE_THEN "h4" (fun irr -> LABEL_TAC "unit"
      (el 4 (CONJUNCTS(MATCH_MP CBDANN2_DATUM_FACTS
        (CONJ (el 0 pf) (CONJ (el 1 pf) irr))))))) THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
      `local_integral_set (k:A ring) v`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}
         pu`;
      `\g:ann2b_lv.
          (hf:ann2b_lv->complex)
          (group_inv
            (general_linear_group
              (fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) v))) g)`;
      lhand(concl(assoc "rs" asl))]
     CBDANN2B_CT_CUTOFF)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; DISCH_THEN(LABEL_TAC "ct")] THEN
  W(fun (asl,w as gl) ->
    MP_TAC(ISPECL
     [cbdann2b_fv gl "k"; cbdann2b_fv gl "v"; cbdann2b_fv gl "pu";
      cbdann2b_fv gl "hf"; lhand(concl(assoc "rs" asl));
      cbdann2b_fv gl "s"; cbdann2b_fv gl "f"; cbdann2b_fv gl "fa";
      cbdann2b_fv gl "fq"; cbdann2b_fv gl "fs"; cbdann2b_fv gl "f'";
      cbdann2b_fv gl "fq'"; cbdann2b_fv gl "x"; cbdann2b_fv gl "y"]
     CBDANN2B_SATAKE_KERNEL_GEN)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART C. The power sums.                                                   *)
(*                                                                           *)
(* C1. Reflection reverses convolutions: for Hecke functions f1, f2 of a     *)
(* pair (G,u) with reflections h1, h2 that are Hecke functions,              *)
(* (f1 * f2)(x^-1) = (h2 * h1)(x). (From CBDANN2B_CONVOLUTION_REFLECTED, so  *)
(* with a Haar measure that gives u the measure 1.)                          *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_REFLECT_CONVOLUTION = prove
 (`!(G:A group) top m u (f1:A->complex) (f2:A->complex) h1 h2 x.
        haar_measure G top m /\ u subgroup_of G /\ compact_in top u /\
        measure_value m u = &1 /\
        f1 IN hecke_functions G u complex_ring /\
        f2 IN hecke_functions G u complex_ring /\
        h1 IN hecke_functions G u complex_ring /\
        h2 IN hecke_functions G u complex_ring /\
        (!z. z IN group_carrier G ==> h1 z = f1(group_inv G z)) /\
        (!z. z IN group_carrier G ==> h2 z = f2(group_inv G z)) /\
        x IN group_carrier G
        ==> hecke_convolution G u complex_ring f1 f2 (group_inv G x) =
            hecke_convolution G u complex_ring h2 h1 x`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN `group_inv G (x:A) IN group_carrier G` (LABEL_TAC "xi") THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  CBDANN2B_CONJ_THEN
   ["h1"; "h2"; "h3"; "h4"; "h5"; "h6"; "h8"; "h10"; "xi"]
   (SUBST1_TAC o MATCH_MP CBDANN2B_CONVOLUTION_REFLECTED) THEN
  USE_THEN "h8" (fun th -> LABEL_TAC "d4"
    (el 3 (CONJUNCTS(MATCH_MP CBDANN2B_HECKE_FACTS th)))) THEN
  REWRITE_TAC[hecke_convolution] THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  USE_THEN "d4" (fun th -> SIMP_TAC[GSYM COMPLEX_RING_SUM; th]) THEN
  CONV_TAC SYM_CONV THEN
  W(fun (asl,w) ->
    let l,r = dest_eq w in
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC(mk_comb(rator r,rand l))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `c:A->bool`]
      GL2_LEFT_COSET_SELECT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_ENTIRE] THEN DISJ1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [IN_ELIM_THM]) THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `z:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(@y:A. y IN left_coset G z u) IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LEFT_COSET_SELECT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (@y:A. y IN left_coset G z u)) x IN
    group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  AP_TERM_TAC THEN USE_THEN "h9" (fun th -> ASM_SIMP_TAC[th]) THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* C2. On a plain datum (r,k,h,p) with finite residue field: the constant    *)
(* terms of the indicators of the double cosets of diag(p,1)^-1 = d(-1,0)    *)
(* and of diag(p,p)^-1 = d(-1,-1), from GL2_HECKE_CONSTANT_TERM_BASIS        *)
(* (FLT/cbd_inert_hecke.ml): 1 at (-1,0) and q at (0,-1); 1 at (-1,-1).      *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_CT_REFLECTED_INDICATORS = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) u.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
        u = IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))
        ==> gl2_hecke_constant_term k u (h p) complex_ring
              (hecke_indicator (general_linear_group k) u complex_ring
                 (group_inv (general_linear_group k)
                    (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)))) =
            (\mn. if mn = (-- &1,&0) then Cx(&1)
                  else if mn = (&0,-- &1)
                  then Cx(&(CARD(ring_carrier
                             (quotient_ring r (ideal_generated r {p})))))
                  else Cx(&0)) /\
            gl2_hecke_constant_term k u (h p) complex_ring
              (hecke_indicator (general_linear_group k) u complex_ring
                 (group_inv (general_linear_group k)
                    (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)))) =
            (\mn. if mn = (-- &1,-- &1) then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  USE_THEN "h5" (fun th ->
    MP_TAC(REWRITE_RULE[GSYM th]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
        CBDANN2_DATUM_FACTS)) THEN
    MP_TAC(REWRITE_RULE
     [GSYM th; COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `complex_ring`]
        GL2_HECKE_CONSTANT_TERM_BASIS))) THEN
  REMOVE_THEN "h5" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "bas") THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  CONJ_TAC THENL
   [USE_THEN "bas" (MP_TAC o REWRITE_RULE[INT_ARITH `-- &1:int <= &0`] o
      SPECL [`-- &1:int`; `&0:int`]) THEN
    USE_THEN "d1" (fun th -> SIMP_TAC
     [GROUP_ZPOW_MINUS1; GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_INV; th]) THEN
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    SUBGOAL_THEN
     `(a + b = -- &1 + &0 /\ -- &1 <= a /\ a <= &0) <=>
      (a:int = -- &1 /\ b:int = &0) \/ (a = &0 /\ b = -- &1)`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `a:int = -- &1 /\ b:int = &0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `a:int = &0 /\ b:int = -- &1` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[NUM_OF_INT_OF_NUM; EXP_1];
    ALL_TAC] THEN
  REMOVE_THEN "bas" (MP_TAC o REWRITE_RULE[INT_LE_REFL] o
    SPECL [`-- &1:int`; `-- &1:int`]) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group k)
      (group_zpow (general_linear_group k)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k)) (-- &1))
      (group_zpow (general_linear_group k)
         (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)) (-- &1)) =
    group_inv (general_linear_group k)
      (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))`
  SUBST1_TAC THENL
   [USE_THEN "d1" (fun a -> USE_THEN "d2" (fun b ->
      SIMP_TAC[GROUP_ZPOW_MINUS1; GSYM GROUP_INV_MUL; a; b])) THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`k:B ring`; `(h:A->B) p`] GL2_SATAKE_DIAG_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FIELD_UNIT];
      DISCH_THEN(fun th -> REWRITE_TAC[el 4 (CONJUNCTS th)])];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  SUBGOAL_THEN
   `(a + b = -- &1 + -- &1 /\ -- &1 <= a /\ a <= -- &1) <=>
    a:int = -- &1 /\ b:int = -- &1`
  SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `a:int = -- &1 /\ b:int = -- &1` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* C3. Convolution with these two indicators acts on constant terms by       *)
(* (shift by (-1,0)) + q (shift by (0,-1)), and by the shift by (-1,-1):     *)
(* the constant term is the Satake map of GL2_EXISTS_HECKE_SATAKE_ALGHOM     *)
(* (FLT/localgl2.ml), which is multiplicative.                               *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_CT_REFLECTED_CONVOLUTION = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) u.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
        u = IMAGE (ring_matrix_map h) (group_carrier(general_linear_group r))
        ==> (!f. f IN hecke_functions (general_linear_group k) u complex_ring
                 ==> gl2_hecke_constant_term k u (h p) complex_ring
                       (hecke_convolution (general_linear_group k) u
                          complex_ring
                          (hecke_indicator (general_linear_group k) u
                             complex_ring
                             (group_inv (general_linear_group k)
                                (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                           (ring_1 k)))) f) =
                     (\mn. gl2_hecke_constant_term k u (h p) complex_ring f
                             (FST mn + &1,SND mn) +
                           Cx(&(CARD(ring_carrier
                             (quotient_ring r (ideal_generated r {p}))))) *
                           gl2_hecke_constant_term k u (h p) complex_ring f
                             (FST mn,SND mn + &1))) /\
            (!f. f IN hecke_functions (general_linear_group k) u complex_ring
                 ==> gl2_hecke_constant_term k u (h p) complex_ring
                       (hecke_convolution (general_linear_group k) u
                          complex_ring
                          (hecke_indicator (general_linear_group k) u
                             complex_ring
                             (group_inv (general_linear_group k)
                                (ring_mat2 (h p) (ring_0 k) (ring_0 k)
                                           (h p)))) f) =
                     (\mn. gl2_hecke_constant_term k u (h p) complex_ring f
                             (FST mn + &1,SND mn + &1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP CBDANN2B_CT_REFLECTED_INDICATORS th) THEN MP_TAC th) THEN
  CBDANN2_LABEL_HYPS_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i1") (LABEL_TAC "i2")) THEN
  USE_THEN "h5" (fun th ->
    MP_TAC(REWRITE_RULE[GSYM th]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
        CBDANN2_DATUM_FACTS)) THEN
    MP_TAC(REWRITE_RULE[GSYM th]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
        GL2_FINITE_IMAGE_INTEGRAL_SUBGROUP_MUL_SINGLETON)) THEN
    MP_TAC(REWRITE_RULE
     [GSYM th; COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_OF_NUM]
     (ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `complex_ring`]
        GL2_EXISTS_HECKE_SATAKE_ALGHOM))) THEN
  REMOVE_THEN "h5" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `sat:(B^2^2->complex)->int#int->complex`
   (fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["s1"; "s2"; "s3"; "s4"; "s5"; "s6"; "s7"] (CONJUNCTS th)))) THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "sub"; "hp"; "hpu"; "d1"; "d2"; "nz"]
          (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!x0:B^2^2. x0 IN group_carrier(general_linear_group k)
        ==> hecke_indicator (general_linear_group k) u complex_ring x0 IN
            hecke_functions (general_linear_group k) u complex_ring`
  (LABEL_TAC "ind") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B^2^2->complex.
        f IN hecke_functions (general_linear_group k) u complex_ring
        ==> gl2_hecke_constant_term k u ((h:A->B) p) complex_ring f = sat f`
  (LABEL_TAC "ct") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; gl2_hecke_constant_term] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "s1" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `hecke_indicator (general_linear_group k) u complex_ring
      (group_inv (general_linear_group k)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))) IN
    hecke_functions (general_linear_group k) u complex_ring /\
    hecke_indicator (general_linear_group k) u complex_ring
      (group_inv (general_linear_group k)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))) IN
    hecke_functions (general_linear_group k) u complex_ring`
  (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "rk")) THENL
   [CONJ_TAC THEN USE_THEN "ind" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_INV THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1];
    ALL_TAC] THEN
  REMOVE_THEN "i1" (fun th -> USE_THEN "ct" (fun ct -> USE_THEN "tk"
    (fun tk -> LABEL_TAC "st" (TRANS (SYM(MATCH_MP ct tk)) th)))) THEN
  REMOVE_THEN "i2" (fun th -> USE_THEN "ct" (fun ct -> USE_THEN "rk"
    (fun rk -> LABEL_TAC "sr" (TRANS (SYM(MATCH_MP ct rk)) th)))) THEN
  CONJ_TAC THEN X_GEN_TAC `f:B^2^2->complex` THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `hecke_convolution (general_linear_group k) u complex_ring
        (hecke_indicator (general_linear_group k) u complex_ring
           (group_inv (general_linear_group k)
              (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))))
        (f:B^2^2->complex) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `mn:int#int` THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [rand(lhand w); `(-- &1:int,&0:int)`; `(&0:int,-- &1:int)`]
      CBDANN2_RING_SUM_TWO)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[PAIR_EQ] THEN INT_ARITH_TAC;
        SIMP_TAC[COMPLEX_MUL_LZERO]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      REWRITE_TAC[INT_SUB_RZERO; INT_SUB_RNEG; COMPLEX_MUL_LID]];
    SUBGOAL_THEN
     `hecke_convolution (general_linear_group k) u complex_ring
        (hecke_indicator (general_linear_group k) u complex_ring
           (group_inv (general_linear_group k)
              (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))))
        (f:B^2^2->complex) IN
      hecke_functions (general_linear_group k) u complex_ring`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `mn:int#int` THEN
    W(fun (asl,w) -> MP_TAC(ISPECL
      [rand(lhand w); `(-- &1:int,-- &1:int)`] CBDANN2_RING_SUM_ONE)) THEN
    ANTS_TAC THENL
     [SIMP_TAC[COMPLEX_MUL_LZERO];
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[INT_SUB_RNEG; COMPLEX_MUL_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* C4. A sequence rw of functions with the clauses of the REFLECTED power    *)
(* sums (twice the unit, the indicator of diag(p,1)^-1, and rw(i+2) =        *)
(* T' * rw(i+1) - q R' * rw i with T', R' the indicators of diag(p,1)^-1     *)
(* and diag(p,p)^-1): the constant term of rw n is 1 at (-n,0) plus q^n at   *)
(* (0,-n). (Induction in steps of two, as ANN_POWER_SUM_CT.)                 *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_CT_REFLECTED_POWER_SUMS = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) u (rw:num->B^2^2->complex).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p}))) /\
        u = IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r)) /\
        rw 0 =
        (\x. Cx(&2) *
             hecke_indicator (general_linear_group k) u complex_ring
               (group_id(general_linear_group k)) x) /\
        rw 1 =
        hecke_indicator (general_linear_group k) u complex_ring
          (group_inv (general_linear_group k)
             (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))) /\
        (!i. rw(i + 2) =
             (\x. hecke_convolution (general_linear_group k) u complex_ring
                    (hecke_indicator (general_linear_group k) u complex_ring
                       (group_inv (general_linear_group k)
                          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k))))
                    (rw(i + 1)) x -
                  Cx(&(CARD(ring_carrier
                     (quotient_ring r (ideal_generated r {p}))))) *
                  hecke_convolution (general_linear_group k) u complex_ring
                    (hecke_indicator (general_linear_group k) u complex_ring
                       (group_inv (general_linear_group k)
                          (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p))))
                    (rw i) x))
        ==> !n. gl2_hecke_constant_term k u (h p) complex_ring (rw n) =
                (\mn. (if mn = (-- &n,&0) then Cx(&1) else Cx(&0)) +
                      (if mn = (&0,-- &n)
                       then Cx(&(CARD(ring_carrier
                              (quotient_ring r (ideal_generated r {p})))))
                            pow n
                       else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let dat = end_itlist CONJ [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs] in
    MP_TAC(MATCH_MP CBDANN2_DATUM_FACTS
      (CONJ (el 0 cs) (CONJ (el 1 cs) (el 2 cs)))) THEN
    MP_TAC(MATCH_MP CBDANN2B_CT_REFLECTED_CONVOLUTION dat) THEN
    MP_TAC(MATCH_MP CBDANN2B_CT_REFLECTED_INDICATORS dat) THEN
    MP_TAC(MATCH_MP CBDANN2_CT_CLAUSES dat) THEN
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     ["c0",el 5 cs; "c1",el 6 cs; "c2",el 7 cs]) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["sub"; "ind"; "smul"; "ssub"; "s1"]
          (fst(chop_list 5 (CONJUNCTS th))))) THEN
  DISCH_THEN(LABEL_TAC "i1" o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ct") (LABEL_TAC "cr")) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["fld"; "hom"; "subi"; "hp"; "hpu"; "d1"]
          (fst(chop_list 6 (CONJUNCTS th))))) THEN
  SUBGOAL_THEN
   `hecke_indicator (general_linear_group k) u complex_ring
      (group_inv (general_linear_group k)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (ring_1 k))) IN
    hecke_functions (general_linear_group k) u complex_ring /\
    hecke_indicator (general_linear_group k) u complex_ring
      (group_inv (general_linear_group k)
         (ring_mat2 ((h:A->B) p) (ring_0 k) (ring_0 k) (h p))) IN
    hecke_functions (general_linear_group k) u complex_ring`
  (CONJUNCTS_THEN2 (LABEL_TAC "tk") (LABEL_TAC "rk")) THENL
   [CONJ_TAC THEN USE_THEN "ind" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_INV THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (rw:num->B^2^2->complex) n IN
        hecke_functions (general_linear_group k) u complex_ring /\
        rw (n + 1) IN
        hecke_functions (general_linear_group k) u complex_ring`
  (LABEL_TAC "sph" o GEN `n:num` o CONJUNCT1 o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_LMUL THEN
        CONV_TAC(LAND_CONV ETA_CONV) THEN
        USE_THEN "ind" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID];
        USE_THEN "tk" ACCEPT_TAC];
      REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2 /\ SUC n = n + 1`] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC HECKE_FUNCTIONS_COMPLEX_SUB_LMUL THEN CONJ_TAC THEN
      CONV_TAC(LAND_CONV ETA_CONV) THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. gl2_hecke_constant_term k u ((h:A->B) p) complex_ring
          ((rw:num->B^2^2->complex) i) =
        (\mn. (if mn = (-- &i,&0) then Cx(&1) else Cx(&0)) +
              (if mn = (&0,-- &i)
               then Cx(&(CARD(ring_carrier
                      (quotient_ring r (ideal_generated r {p:A})))))
                    pow i
               else Cx(&0))) /\
        gl2_hecke_constant_term k u (h p) complex_ring (rw (i + 1)) =
        (\mn. (if mn = (-- &(i + 1),&0) then Cx(&1) else Cx(&0)) +
              (if mn = (&0,-- &(i + 1))
               then Cx(&(CARD(ring_carrier
                      (quotient_ring r (ideal_generated r {p})))))
                    pow (i + 1)
               else Cx(&0)))`
  (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN CONJ_TAC THENL
     [USE_THEN "c0" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "s1" (fun s1 -> USE_THEN "smul"
       (MP_TAC o SPECL [rand(lhand(concl s1)); `Cx(&2)`])) THEN
      ANTS_TAC THENL
       [USE_THEN "ind" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "s1" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; complex_pow; INT_NEG_0] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      USE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "i1" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; COMPLEX_POW_1] THEN
      X_GEN_TAC `mn:int#int` THEN
      ASM_CASES_TAC `mn = (-- &1:int,&0:int)` THEN
      ASM_REWRITE_TAC[PAIR_EQ; INT_ARITH `~(-- &1:int = &0)`;
                      COMPLEX_ADD_RID; COMPLEX_ADD_LID]];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC i + 1 = i + 2 /\ SUC i = i + 1`] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "ih0") (LABEL_TAC "ih1")) THEN
  CONJ_TAC THENL [USE_THEN "ih1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
  W(fun (asl,w) ->
     let bod = body(rand(lhand w)) in
     let cb = rand bod in
     USE_THEN "ssub" (MP_TAC o SPECL
       [rator(lhand bod); rator(rand cb); lhand cb])) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HECKE_CONVOLUTION_IN_HECKE_FUNCTIONS THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PAIR_EQ; GSYM INT_OF_NUM_ADD;
              INT_ARITH `!x y:int. x + &1 = y <=> x = y - &1`;
              INT_ARITH `!y:int. -- y - &1 = -- (y + &1)`;
              INT_ARITH `!y:int. (y + &1) + &1 = y + &2`;
              INT_ARITH `&0 - &1:int = -- &1`] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  REWRITE_TAC[COMPLEX_POW_ADD; COMPLEX_POW_1; COMPLEX_POW_2] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* C5. For a commutative Hecke algebra of a pair (G,u) (with a Haar measure  *)
(* that gives u the measure 1, and every double coset a finite union of      *)
(* left cosets): if pw has the clauses of the power sums for elements t1,    *)
(* z1 and a scalar q, then the reflections of the pw n have the same         *)
(* clauses for t1^-1, z1^-1 and q.                                           *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_REFLECTED_CLAUSES = prove
 (`!(G:A group) top m u t1 z1 q (pw:num->A->complex).
        haar_measure G top m /\ u subgroup_of G /\ compact_in top u /\
        measure_value m u = &1 /\
        (!x. x IN group_carrier G
             ==> FINITE {left_coset G y u | y | y IN right_coset G u x}) /\
        (!f1 f2. f1 IN hecke_functions G u complex_ring /\
                 f2 IN hecke_functions G u complex_ring
                 ==> hecke_convolution G u complex_ring f1 f2 =
                     hecke_convolution G u complex_ring f2 f1) /\
        t1 IN group_carrier G /\ z1 IN group_carrier G /\
        (!n. pw n IN hecke_functions G u complex_ring) /\
        pw 0 = (\x. Cx(&2) *
                    hecke_indicator G u complex_ring (group_id G) x) /\
        pw 1 = hecke_indicator G u complex_ring t1 /\
        (!i. pw(i + 2) =
             (\x. hecke_convolution G u complex_ring
                    (hecke_indicator G u complex_ring t1) (pw(i + 1)) x -
                  q * hecke_convolution G u complex_ring
                        (hecke_indicator G u complex_ring z1) (pw i) x))
        ==> (\x. if x IN group_carrier G then pw 0 (group_inv G x)
                 else Cx(&0)) =
            (\x. Cx(&2) * hecke_indicator G u complex_ring (group_id G) x) /\
            (\x. if x IN group_carrier G then pw 1 (group_inv G x)
                 else Cx(&0)) =
            hecke_indicator G u complex_ring (group_inv G t1) /\
            (!i. (\x. if x IN group_carrier G then pw (i + 2) (group_inv G x)
                      else Cx(&0)) =
                 (\x. hecke_convolution G u complex_ring
                        (hecke_indicator G u complex_ring (group_inv G t1))
                        (\x. if x IN group_carrier G
                             then pw (i + 1) (group_inv G x) else Cx(&0)) x -
                      q * hecke_convolution G u complex_ring
                            (hecke_indicator G u complex_ring
                               (group_inv G z1))
                            (\x. if x IN group_carrier G
                                 then pw i (group_inv G x) else Cx(&0)) x))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  SUBGOAL_THEN
   `!d:A. d IN group_carrier G
          ==> hecke_indicator G u complex_ring d IN
              hecke_functions G u complex_ring`
  (LABEL_TAC "ind") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->complex.
        f IN hecke_functions G u complex_ring
        ==> (\y. if y IN group_carrier G then f(group_inv G y) else Cx(&0)) IN
            hecke_functions G u complex_ring`
  (LABEL_TAC "rf") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `complex_ring`; `f:A->complex`]
      HECKE_FUNCTIONS_REFLECT) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(d:A) x. d IN group_carrier G /\ x IN group_carrier G
              ==> hecke_indicator G u complex_ring d (group_inv G x) =
                  hecke_indicator G u complex_ring (group_inv G d) x`
  (LABEL_TAC "ri") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_REFLECT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(d:A) x. d IN group_carrier G /\ ~(x IN group_carrier G)
              ==> hecke_indicator G u complex_ring d x = Cx(&0)`
  (LABEL_TAC "iz") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ind" (MP_TAC o SPEC `d:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP CBDANN2B_HECKE_FACTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(d:A) (f:A->complex) x.
        d IN group_carrier G /\ f IN hecke_functions G u complex_ring /\
        x IN group_carrier G
        ==> hecke_convolution G u complex_ring
              (hecke_indicator G u complex_ring d) f (group_inv G x) =
            hecke_convolution G u complex_ring
              (hecke_indicator G u complex_ring (group_inv G d))
              (\y. if y IN group_carrier G then f(group_inv G y) else Cx(&0))
              x`
  (LABEL_TAC "rc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`G:A group`; `top:A topology`; `m:A measure_space`; `u:A->bool`;
      `hecke_indicator (G:A group) u complex_ring d`; `f:A->complex`;
      `hecke_indicator (G:A group) u complex_ring (group_inv G d)`;
      `\y:A. if y IN group_carrier G then (f:A->complex)(group_inv G y)
             else Cx(&0)`;
      `x:A`] CBDANN2B_REFLECT_CONVOLUTION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN USE_THEN "h6" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "h10" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THENL
     [AP_TERM_TAC THEN
      USE_THEN "ri" (MP_TAC o SPECL [`group_id G:A`; `x:A`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[GROUP_INV_ID];
      USE_THEN "iz" (MP_TAC o SPECL [`group_id G:A`; `x:A`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GROUP_ID]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO]];
    USE_THEN "h11" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THENL
     [USE_THEN "ri" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN USE_THEN "iz" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV]];
    X_GEN_TAC `i:num` THEN
    USE_THEN "h12" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THENL
     [BINOP_TAC THENL [ALL_TAC; AP_TERM_TAC] THEN
      USE_THEN "rc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[hecke_convolution] THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* C6. At a place: the constant term of the n-th reflected power sum, cut    *)
(* off outside GL2(K_v), is 1 at (-n,0) plus q^n at (0,-n). (C5 for          *)
(* cbd_hecke_power_sum k v with the commutativity GL2_LOCAL_HECKE_MUL_COMM   *)
(* of FLT/localgl2.ml, then C4 at the plain datum of ANN_PLACE_DATUM.)       *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_PLACE_REFLECTED_CT =
  let pd = UNDISCH(SPECL [`k:A ring`; `v:A->bool`] ANN_PLACE_DATUM) in
  let npn = ASSUME(hd(hyp pd)) in
  let cs = CONJUNCTS pd in
  let pf = CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn) in
  let dg = CONJUNCTS(MATCH_MP CBDANN2_PLACE_DIAG npn) in
  let comm = REWRITE_RULE[GSYM(el 4 cs); el 0 cs; el 1 cs]
   (ISPECL (fst(chop_list 3 cbdann2_place_terms) @ [`complex_ring`])
      GL2_LOCAL_HECKE_MUL_COMM) in
  let hpu = el 4 dg and d1 = el 5 dg in
  let z1 = REWRITE_RULE[hpu; RING_0]
   (ISPECL
     [el 1 cbdann2_place_terms; rand(concl hpu);
      `ring_0(fraction_ring
               (adic_completion_ring (ring_of_integers (k:A ring)) v))`;
      rand(concl hpu)]
     IN_GENERAL_LINEAR_GROUP_MAT2_UPPER) in
  let sph = GEN `n:num` (REWRITE_RULE[cbd_local_spherical]
   (MP (SPECL [`k:A ring`; `v:A->bool`; `n:num`] ANN_POWER_SUM_SPHERICAL)
       npn)) in
  let cl = CONJUNCTS(SPECL [`k:A ring`; `v:A->bool`] ANN_POWER_SUM_CLAUSES) in
  let fin = MP (SPECL [`k:A ring`; `v:A->bool`] CBDANN2B_PLACE_FINITE) npn in
  let rcl = CONJUNCTS(MATCH_MP CBDANN2B_REFLECTED_CLAUSES
   (end_itlist CONJ
     [el 3 pf; el 6 pf; el 5 pf; el 4 pf; fin; comm; d1; z1; sph;
      el 0 cl; el 1 cl; el 2 cl])) in
  let rw =
   `\(n:num) (x:ann2b_lv).
        if x IN group_carrier
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers (k:A ring)) v)))
        then cbd_hecke_power_sum k v n
               (group_inv
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v))) x)
        else Cx(&0)` in
  let c5 = CONV_RULE(DEPTH_CONV BETA_CONV)
   (ISPECL (cbdann2_place_terms @ [`local_integral_set (k:A ring) v`; rw])
      CBDANN2B_CT_REFLECTED_POWER_SUMS) in
  let th = MP c5 (end_itlist CONJ
   [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs;
    el 0 rcl; el 1 rcl; el 2 rcl]) in
  GENL [`k:A ring`; `v:A->bool`] (DISCH (concl npn) th);;

(* ------------------------------------------------------------------------- *)
(* C7. A sum over the support of a function with at most two points of       *)
(* support (they may coincide).                                              *)
(* ------------------------------------------------------------------------- *)

let CBDANN2B_VSUM_TWO_POINT = prove
 (`!(c1:complex) c2 (p1:int#int) p2 (hh:int#int->complex).
        vsum {mn | ~((if mn = p1 then c1 else Cx(&0)) +
                     (if mn = p2 then c2 else Cx(&0)) = Cx(&0))}
             (\mn. ((if mn = p1 then c1 else Cx(&0)) +
                    (if mn = p2 then c2 else Cx(&0))) * hh mn) =
        c1 * hh p1 + c2 * hh p2`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `vsum {p1:int#int,p2}
         (\mn. ((if mn = p1 then c1 else Cx(&0)) +
                (if mn = p2 then c2 else Cx(&0))) *
               (hh:int#int->complex) mn)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY;
                COMPLEX_VEC_0] THEN
    CONJ_TAC THEN X_GEN_TAC `mn:int#int` THENL
     [ASM_CASES_TAC `mn:int#int = p1` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `mn:int#int = p2` THEN
      ASM_REWRITE_TAC[COMPLEX_ADD_LID];
      SIMP_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  ASM_CASES_TAC `p1:int#int = p2` THENL
   [ASM_REWRITE_TAC[] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    CONV_TAC COMPLEX_RING;
    SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* ANN_POWER_SUM_KERNEL:                                                     *)
(* ANN_SATAKE_KERNEL for the n-th power sum and the chosen irreducible       *)
(* element, with the constant term of C6 (the constant term does not see     *)
(* the cut-off: CBDANN2B_CT_CUTOFF) and the two-point sum of C7. For n = 0   *)
(* the two points coincide and both sides are twice the kernel.              *)
(* ------------------------------------------------------------------------- *)

let ANN_POWER_SUM_KERNEL = prove
 (`!(k:A ring) (v:A->bool) n s f fa fq fs f' fq' x y. number_field k /\
   (prime_ideal (ring_of_integers k) (v) /\ ~((v) = {ring_0 k})) /\ FINITE s
   /\ (!p. p IN s ==> (prime_ideal (ring_of_integers k) (p) /\ ~((p) =
      {ring_0 k}))) /\ v IN s /\ fs v IN cbd_local_spherical k v /\
   is_unit_factorization k s f fa fq fs /\ is_unit_factorization k s f' fa
   fq' (\q. if q = v then (hecke_convolution (general_linear_group
      (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
     (local_integral_set k (v)) complex_ring (fs v) (cbd_hecke_power_sum k v
      n)) else fs q) /\ x IN group_carrier(general_linear_group(adele_ring
     k)) /\ y IN group_carrier(general_linear_group(adele_ring k)) ==>
   cbd_horocycle k f' x y = cbd_horocycle k f x (ring_matrix_mul (adele_ring
     k) ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
       ((group_mul (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers k) (v)))) (group_zpow (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
          (ring_mat2 ((ring_fractionate (adic_completion_ring
              (ring_of_integers k) (v)) {a | ring_regular
             (adic_completion_ring (ring_of_integers k) (v)) a}) (@wq.
             ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
             wq)) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k)
              (v))))) (-- &n)) (group_zpow (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
          (ring_mat2 (ring_1 (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
              (v)))) ((ring_fractionate (adic_completion_ring
              (ring_of_integers k) (v)) {a | ring_regular
             (adic_completion_ring (ring_of_integers k) (v)) a}) (@wq.
             ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
             wq))) (&0))))))) (y)) + Cx(&(CARD(ring_carrier(quotient_ring
       (adic_completion_ring (ring_of_integers k) (v)) (ideal_generated
        (adic_completion_ring (ring_of_integers k) (v)) {(@wq.
         ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
         wq)})))) pow n) * cbd_horocycle k f x (ring_matrix_mul (adele_ring
     k) ((finite_gl_embedding k (local_gl_embedding (ring_of_integers k) (v)
       ((group_mul (general_linear_group (fraction_ring(adic_completion_ring
            (ring_of_integers k) (v)))) (group_zpow (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
          (ring_mat2 ((ring_fractionate (adic_completion_ring
              (ring_of_integers k) (v)) {a | ring_regular
             (adic_completion_ring (ring_of_integers k) (v)) a}) (@wq.
             ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
             wq)) (ring_0 (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers k)
              (v))))) (&0)) (group_zpow (general_linear_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
          (ring_mat2 (ring_1 (fraction_ring(adic_completion_ring
              (ring_of_integers k) (v)))) (ring_0
            (fraction_ring(adic_completion_ring (ring_of_integers k) (v))))
           (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
              (v)))) ((ring_fractionate (adic_completion_ring
              (ring_of_integers k) (v)) {a | ring_regular
             (adic_completion_ring (ring_of_integers k) (v)) a}) (@wq.
             ring_irreducible (adic_completion_ring (ring_of_integers k) (v))
             wq))) (-- &n))))))) (y))`,
  REPEAT GEN_TAC THEN CBDANN2_LABEL_HYPS_TAC THEN
  CBDANN2B_CONJ_THEN ["h1"; "h2"; "h3"] (fun npn ->
    LABEL_TAC "irr" (el 2 (CONJUNCTS(MATCH_MP ANN_PLACE_DATUM npn))) THEN
    LABEL_TAC "sub" (el 6 (CONJUNCTS(MATCH_MP CBDANN2_PLACE_FACTS npn))) THEN
    LABEL_TAC "unit" (el 4 (CONJUNCTS(MATCH_MP CBDANN2_PLACE_DIAG npn))) THEN
    LABEL_TAC "sp" (SPEC `n:num` (MATCH_MP ANN_POWER_SUM_SPHERICAL npn)) THEN
    LABEL_TAC "rct"
      (SPEC `n:num` (MATCH_MP CBDANN2B_PLACE_REFLECTED_CT npn))) THEN
  W(fun (asl,w) ->
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) v)`;
      `local_integral_set (k:A ring) v`;
      `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) v)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) v) a}
         (@wq. ring_irreducible
                 (adic_completion_ring (ring_of_integers k) v) wq)`;
      `\g:ann2b_lv.
          cbd_hecke_power_sum (k:A ring) v n
           (group_inv
             (general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) v))) g)`;
      rand(lhand(concl(assoc "rct" asl)))]
     CBDANN2B_CT_CUTOFF)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "rct" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "ctv" o SYM) THEN
  W(fun (asl,w as gl) ->
    MP_TAC(ISPECL
     [cbdann2b_fv gl "k"; cbdann2b_fv gl "v";
      `@wq. ring_irreducible
              (adic_completion_ring (ring_of_integers (k:A ring)) v) wq`;
      `cbd_hecke_power_sum (k:A ring) v n`;
      cbdann2b_fv gl "s"; cbdann2b_fv gl "f"; cbdann2b_fv gl "fa";
      cbdann2b_fv gl "fq"; cbdann2b_fv gl "fs"; cbdann2b_fv gl "f'";
      cbdann2b_fv gl "fq'"; cbdann2b_fv gl "x"; cbdann2b_fv gl "y"]
     ANN_SATAKE_KERNEL)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ctv" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[CBDANN2B_VSUM_TWO_POINT; COMPLEX_MUL_LID; CX_POW]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "ann2b_ad";;
remove_type_abbrev "ann2b_gl";;
remove_type_abbrev "ann2b_lv";;
the_interface := cbd_ann_finite_kernel_saved_interface;;
type_invention_error := cbd_ann_finite_kernel_saved_tie;;
