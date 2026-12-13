(* ========================================================================= *)
(* The Kummer fibres of J_0(N) at a prime l that does not divide N are flat. *)
(*                                                                           *)
(* Setting: k an algebraically closed field that is algebraic over the       *)
(* rationals by h, N a level, l a prime that does not divide N, J = jzero k  *)
(* h N with the action of the automorphisms of k through the coefficients,   *)
(* y a class of J fixed by the whole Galois group and z0 a class with        *)
(* l^m z0 = y. U = J[l^m], and M = prod_group U (integer_mod_group (l EXP m))*)
(* with the action mm sg (x,c) = (sg x + c (sg z0 - z0),c) is the module of  *)
(* the l^m-th roots of the multiples of y: an extension of Z/l^m by U.       *)
(*                                                                           *)
(* JZERO_KUMMER_FLAT_GALOIS_MODULE: M is a flat Galois module over Z_(l).    *)
(*                                                                           *)
(* The proof has three steps. (1) A place (v,mv) of k over l                 *)
(* (VALUATION_SUBRING_OVER_PRIME). (2) The order of a finite group over the  *)
(* Jacobian, at the group M with the map ph (x,c) = x + c z0 into J and the  *)
(* label SND: a Hopf order of M over the ring of inertia of the place, kept  *)
(* by the decomposition group. What it asks of M is JZERO_KUMMER_MODULE of   *)
(* FLT/mg_kummer_module.ml. (3) The descent from the ring of inertia to      *)
(* Z_(l): FLAT_GALOIS_MODULE_OF_INERTIA_ORDER of                             *)
(* FLT/mg_flat_inertia_order.ml.                                             *)
(* ========================================================================= *)

let mg_acl_kummer_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_selmer_pair_flat.ml";;
type_invention_error := false;;
needs "FLT/mg_acl_x0.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_kummer_module.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_defs.ml";;
type_invention_error := false;;
needs "FLT/hopforders.ml";;
type_invention_error := false;;
needs "FLT/mg_powser_expansion.ml";;
type_invention_error := false;;
needs "FLT/mg_acl_fibre_order.ml";;
type_invention_error := false;;
needs "FLT/mg_flat_inertia_order.ml";;
type_invention_error := mg_acl_kummer_saved_tie;;

let mg_acl_kummer_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The variable of a given name among the free variables of a goal.          *)
(* ------------------------------------------------------------------------- *)

let mg_acl_kummer_var nm ((asl,w):goal) =
  find (fun t -> fst(dest_var t) = nm)
       (itlist (union o frees o concl o snd) asl (frees w));;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let JZERO_KUMMER_FLAT_GALOIS_MODULE = prove
 (`!(k:Q ring) (h:real->Q) N l m y z0.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\
     ~(N = 0) /\ prime l /\ ~(l divides N) /\
     y IN group_carrier(jzero k h N) /\
     (!sg. sg IN group_carrier(galois_group(rational_field,k) h)
           ==> IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) y = y) /\
     z0 IN group_carrier(jzero k h N) /\
     group_pow (jzero k h N) z0 (l EXP m) = y
     ==> flat_galois_module
          (subring_generated k (rat_localized_at k l),k) (\x. x)
          (prod_group
            (subgroup_generated (jzero k h N)
              {z | z IN group_carrier(jzero k h N) /\
                   group_pow (jzero k h N) z (l EXP m) =
                   group_id(jzero k h N)})
            (integer_mod_group (l EXP m)))
          (\sg (x,c).
             group_mul
              (subgroup_generated (jzero k h N)
                {z | z IN group_carrier(jzero k h N) /\
                     group_pow (jzero k h N) z (l EXP m) =
                     group_id(jzero k h N)})
              (IMAGE (frag_extend
                 (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) x)
              (group_zpow
                (subgroup_generated (jzero k h N)
                  {z | z IN group_carrier(jzero k h N) /\
                       group_pow (jzero k h N) z (l EXP m) =
                       group_id(jzero k h N)})
                (group_div (jzero k h N)
                  (IMAGE (frag_extend
                     (frag_of o IMAGE (laurent_coeffmap (k,k) sg))) z0)
                  z0)
                c),
             c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["ack"; "alg"; "N0"; "lp"; "lN"; "yJ"; "yfix"; "z0"; "pow"]
          (CONJUNCTS th))) THEN
  (* names for the torsion U, the module M, its action mm and the map ph *)
  W(fun (_,w) -> let t = rand(rator(rand(rator w))) in
                 ABBREV_TAC(mk_eq(mk_var("U",type_of t),t))) THEN
  W(fun (_,w) -> let t = rand(rator w) in
                 ABBREV_TAC(mk_eq(mk_var("M",type_of t),t))) THEN
  W(fun (_,w) -> let t = rand w in
                 ABBREV_TAC(mk_eq(mk_var("mm",type_of t),t))) THEN
  ABBREV_TAC
   `ph = \z. group_mul (jzero (k:Q ring) (h:real->Q) N) (FST z)
               (group_zpow (jzero k h N) z0 (SND z))` THEN
  SUBGOAL_THEN `~(l EXP m = 0)` (LABEL_TAC "n0") THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  (* the module: finite abelian, the action, the map ph with the label SND *)
  W(fun gl ->
    let fv nm = mg_acl_kummer_var nm gl in
    MP_TAC(ISPECL
     [`k:Q ring`; `h:real->Q`; `N:num`; `l EXP m`; fv "z0"; fv "U"; fv "M";
      fv "mm"; fv "ph"] JZERO_KUMMER_MODULE)) THEN
  ANTS_TAC THENL
   [USE_THEN "pow" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE FIRST_ASSUM(ACCEPT_TAC o SYM));
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["mab"; "mfin"; "mact"; "mhom"; "mlev"; "phJ"; "equ"; "inj";
           "carry"] (CONJUNCTS th))) THEN
  (* a place of k over l *)
  USE_THEN "ack"
   (ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:Q ring`; `l:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "alg" (ACCEPT_TAC o CONJUNCT1 o
      MATCH_MP RATIONAL_ALGEBRAIC_EXTENSION_PRIME_SUBFIELD);
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:Q->bool`; `mv:Q->bool`] THEN
  MP_TAC(ISPECL [`k:Q ring`; `v:Q->bool`; `mv:Q->bool`; `l:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(LABEL_TAC "place") THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier
                (decomposition_group(rational_field,k) (h:real->Q) mv)
         ==> sg IN group_carrier(galois_group(rational_field,k) h)`
  (LABEL_TAC "dsub") THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the coordinates of the kernel of reduction at the place *)
  MP_TAC(ISPECL [`k:Q ring`; `h:real->Q`; `N:num`; `l:num`; `v:Q->bool`;
                 `mv:Q->bool`] ACL_X0_INPUT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (LABEL_TAC "acl")) THEN
  (* the order of M over the ring of inertia *)
  W(fun gl ->
    let fv nm = mg_acl_kummer_var nm gl in
    MP_TAC(ISPECL
     [`k:Q ring`; `h:real->Q`; `N:num`; `l:num`; `v:Q->bool`; `mv:Q->bool`;
      fv "red"; fv "s"; fv "x"; fv "La"; fv "M"; fv "mm"; fv "ph";
      inst [type_of(fv "z0"),`:A`; `:int`,`:B`] `SND:A#B->B`]
     ACL_FIBRE_ORDER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[decomposition_group] THEN
      MATCH_MP_TAC GROUP_ACTION_FROM_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `sg:Q->Q` THEN DISCH_TAC THEN
      USE_THEN "mhom" MATCH_MP_TAC THEN USE_THEN "dsub" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "equ" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "dsub" MATCH_MP_TAC; ALL_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ord")
    (CONJUNCTS_THEN2 (LABEL_TAC "stab") (K ALL_TAC)))) THEN
  (* the descent from the ring of inertia to Z_(l) *)
  W(fun gl ->
    let fv nm = mg_acl_kummer_var nm gl in
    MATCH_MP_TAC(ISPECL
     [`k:Q ring`; `h:real->Q`; `l:num`; `v:Q->bool`; `mv:Q->bool`;
      fv "M"; fv "mm"; fv "Od"] FLAT_GALOIS_MODULE_OF_INERTIA_ORDER)) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_acl_kummer_saved_interface;;
type_invention_error := mg_acl_kummer_saved_tie;;
