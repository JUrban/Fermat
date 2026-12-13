(* ========================================================================= *)
(* Modularity lifting, the automorphic side: SHAPIRO'S LEMMA WITH THE HECKE  *)
(* OPERATORS FOR SETS WITH AN ACTION OF GL2(Z/m), m any modulus prime to the *)
(* level N, at the level groups Gamma_0(N).                                  *)
(*                                                                           *)
(*   MLSHAP_TORUS_SET_SHAPIRO   for a torus set (xs,a,x0) of the modulus m   *)
(*        (a finite transitive set whose base point has the diagonal         *)
(*        matrices as stabilizer): an isomorphism ph of                      *)
(*        H^1(Gamma_0(N), k[xs]) onto Hom(Gamma_0(N m^2), k), WITH ITS MAP:  *)
(*        the class of a crossed homomorphism f goes to                      *)
(*        y |-> f (conj_lower m y) x0; it carries the Hecke operator of      *)
(*        every l <> 0 prime to m (twisted by diag(l,1)) to T_l.             *)
(*   MLSHAP_COEFF_SHAPIRO_LINES_TOP   for a finite set sq of primes not      *)
(*        dividing N with product m: a system of eigenvalues occurs in       *)
(*        H^1(Gamma_0(N), k[the product of the projective lines modulo the   *)
(*        primes of sq]) iff it occurs in Hom(Gamma_0(N m), k).              *)
(*   MLSHAP_COEFF_SHAPIRO_BOREL_H   for a transitive set whose base point    *)
(*        has the stabilizer B_H = {(s11 s12; 0 s22) : s11 / s22 in hm}, hm  *)
(*        a subgroup of the units modulo m such that every unit is a square  *)
(*        times an element of hm: a system that occurs in                    *)
(*        H^1(Gamma_0(N), k[xs]) occurs in Hom(Gamma_hn(N m), k), hn the     *)
(*        units modulo N m over hm, for the TWISTED operators <d> T_l, d     *)
(*        any unit class with d d l in hn.                                   *)
(*                                                                           *)
(* WHY THE TWIST. The Hecke operator on the left is twisted by diag(l,1),    *)
(* which moves the base coset B_H to diag(l,1) B_H. The section of the right *)
(* cosets of Gamma_0(N) INTER Gamma^0(l) is therefore taken in sg Delta, sg  *)
(* an element of that group whose reduction is diag(l,1) b with b in B_H and *)
(* Delta the stabilizer of the base point; the transfer sum then carries the *)
(* conjugation by conj_upper l sg = (l b11, b12; 0, b22) modulo m, an        *)
(* element of Gamma_0(N m) with lower right entry d, 1 / (l d d) in hm: the  *)
(* diamond of d (MLSHP_HECKE_CONJ, MLSHP_PERM_SHAPIRO_HECKE_MOVED).          *)
(*                                                                           *)
(* The general theorems are for a set with an action of GL2(Z/m) on which    *)
(* the matrices of determinant 1 are transitive (MLSHP_GSET_SHAPIRO: the     *)
(* isomorphism onto the homomorphisms on the stabilizer of the base point in *)
(* Gamma_H(N), with the Hecke formula for every such sg).                    *)
(* ========================================================================= *)

(* Loading. The chains of the files that this file needs are read as in a  *)
(* fresh load of each of them (the numeral priorities set between the      *)
(* needs lines), then FLT/mg_s_phi.ml, which brings the definitions        *)
(* of the torus sets and of the products (FLT/mg_s_defs.ml) and the        *)
(* lemmas on finite sets of primes that section 6 uses.                    *)
let ml_aut_shapiro_prod_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/ltcond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/sl2z.ml";;
type_invention_error := false;;
needs "Multivariate/mellin.ml";;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_heckemaxthree.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/dsresidualrep.ml";;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
type_invention_error := false;;
needs "FLT/heckefamily.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/heckefamt.ml";;
type_invention_error := false;;
needs "FLT/heckediacomm.ml";;
type_invention_error := false;;
needs "FLT/twdiamond.ml";;
type_invention_error := false;;
needs "FLT/mg_s_phi.ml";;
needs "FLT/cohcarrier_base.ml";;
type_invention_error := true;;

let ml_aut_shapiro_prod_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* RING_TAC for a goal in a ring that is given by a term (RING_RULE wants a  *)
(* variable in the place of the ring), and without the equations of the      *)
(* assumption list (RING_TAC takes them all in and fails on those that are   *)
(* not ring identities): the equations to use are put into the goal as       *)
(* antecedents first; the carrier conditions are taken from the assumptions. *)
let MLSHP_RING_TAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  W(fun (asl,w) ->
     let is_ring t =
       try fst(dest_type(type_of t)) = "ring" with Failure _ -> false in
     let rt = find_term is_ring w in
     if is_var rt then RING_TAC else
     let gv = genvar(type_of rt) in
     let th = INST [rt,gv] (RING_RULE (subst [gv,rt] w)) in
     MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]));;

(* ========================================================================= *)
(* 1. The Hecke operator of a correspondence (s2,c) with twist tphi does not *)
(* change when c is composed with the conjugation by an element sg of s2 and *)
(* the twist with the action of sg^-1 (the section sg rep(q) of the right    *)
(* cosets serves, by HCOH_H1_EQ_OF_SECTION); Shapiro's lemma with a Hecke    *)
(* operator whose twist moves the base point.                                *)
(* ========================================================================= *)

let MLSHP_CONJ_PAIR = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi sg.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\ sg IN s2
        ==> group_homomorphism
              (subgroup_generated G s2,subgroup_generated G s1)
              (\s. c (group_mul G sg (group_mul G s (group_inv G sg)))) /\
            module_homomorphism r (M,M)
              (\v. act (group_inv G sg) (tphi v)) /\
            hcoh_is_twist s2
              (\s. c (group_mul G sg (group_mul G s (group_inv G sg))))
              M act (\v. act (group_inv G sg) (tphi v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "actin" (el 1 cs) THEN
    LABEL_TAC "actmul" (el 3 cs)) THEN
  SUBGOAL_THEN
   `(!s:K. s IN s2 ==> s IN group_carrier G) /\
    (!s:K. s IN s2 ==> group_inv G s IN s2) /\
    (!s t:K. s IN s2 /\ t IN s2 ==> group_mul G s t IN s2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s2:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:K) IN group_carrier G /\ group_inv G sg IN group_carrier G /\
    group_inv G sg IN s2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:K. s IN s2 ==> (c:K->K) s IN s1) /\
    (!s t. s IN s2 /\ t IN s2
           ==> (c:K->K)(group_mul G s t) = group_mul G (c s) (c t)) /\
    (!s:K. s IN s1 ==> s IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                         (c:K->K)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC `(s1:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:K. s IN s2 ==> group_mul G sg (group_mul G s (group_inv G sg)) IN s2`
  (LABEL_TAC "cj") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:B. v IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (tphi:B->B) v IN group_carrier(FST M)`
  (LABEL_TAC "tphin") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:K) IN group_carrier G /\ t IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G sg (group_mul G (group_mul G s t) (group_inv G sg)):K =
      group_mul G (group_mul G sg (group_mul G s (group_inv G sg)))
                  (group_mul G sg (group_mul G t (group_inv G sg)))`
    SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[]];
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
      `M:B group#(A->B->B)`; `tphi:B->B`;
      `(act:K->B->B) (group_inv G sg)`] MODULE_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `group_module r G (M:B group#(A->B->B)) (act:K->B->B)` THEN
    REWRITE_TAC[group_module] THEN
    DISCH_THEN(MP_TAC o SPEC `group_inv G sg:K` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[hcoh_is_twist] THEN
    MAP_EVERY X_GEN_TAC [`s:K`; `a:B`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `hcoh_is_twist s2 (c:K->K) (M:B group#(A->B->B)) act tphi` THEN
    REWRITE_TAC[hcoh_is_twist] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`group_mul G sg (group_mul G s (group_inv G sg)):K`; `a:B`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `(s:K) IN group_carrier G /\
      (tphi:B->B) a IN group_carrier(FST(M:B group#(A->B->B)))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "actmul" (fun th ->
      ASM_SIMP_TAC[GSYM th; GROUP_MUL; GROUP_INV]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN GROUP_TAC]);;

let MLSHP_HECKE_CONJ = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi sg x.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 z | z | z IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\ sg IN s2 /\
        x IN group_carrier(FST(hcoh_h1_space G M act))
        ==> hcoh_h1 G s2
              (\s. c (group_mul G sg (group_mul G s (group_inv G sg))))
              M act (\v. act (group_inv G sg) (tphi v)) x =
            hcoh_h1 G s2 c M act tphi x`,
  let c' = `\s:K. (c:K->K) (group_mul G sg (group_mul G s (group_inv G sg)))`
  and t' = `\v:B. (act:K->B->B) (group_inv G sg) ((tphi:B->B) v)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `x:(K->B)->bool`]
    HCOH_H1_SPACE_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    ASSUME_TAC(el 0 cs) THEN LABEL_TAC "actin" (el 1 cs) THEN
    LABEL_TAC "actmul" (el 3 cs)) THEN
  SUBGOAL_THEN
   `(!s:K. s IN s2 ==> s IN group_carrier G) /\
    (!s:K. s IN s2 ==> group_inv G s IN s2) /\
    (!s t:K. s IN s2 /\ t IN s2 ==> group_mul G s t IN s2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(s2:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg:K) IN group_carrier G /\ group_inv G sg IN group_carrier G /\
    group_inv G sg IN s2`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:K. s IN s2 ==> (c:K->K) s IN s1) /\
    (!s t. s IN s2 /\ t IN s2
           ==> (c:K->K)(group_mul G s t) = group_mul G (c s) (c t)) /\
    (!s:K. s IN s1 ==> s IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                         (c:K->K)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC `(s1:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:K. s IN s2 ==> group_mul G sg (group_mul G s (group_inv G sg)) IN s2`
  (LABEL_TAC "cj") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:B. v IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (tphi:B->B) v IN group_carrier(FST M)`
  (LABEL_TAC "tphin") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `tphi:B->B`; `sg:K`]
   MLSHP_CONJ_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; c';
    `M:B group#(A->B->B)`; `act:K->B->B`; t'; `f:K->B`] HCOH_H1_H1PI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; c';
    `M:B group#(A->B->B)`; `act:K->B->B`; t'; `f:K->B`]
   HCOH_Z1_IN_CROSSED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `tphi:B->B`;
    `\q:K->bool. group_mul G sg (hcoh_rep q)`;
    `\(q:K->bool) (y:K).
        group_mul G sg (group_mul G (hcoh_slip G s2 q y) (group_inv G sg))`;
    `f:K->B`;
    list_mk_comb(`hcoh_z1:K group->(K->bool)->(K->K)->B group#(A->B->B)
                   ->(K->B->B)->(B->B)->(K->B)->K->B`,
      [`G:K group`; `s2:K->bool`; c'; `M:B group#(A->B->B)`;
       `act:K->B->B`; t'; `f:K->B`])]
   HCOH_H1_EQ_OF_SECTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!q:K->bool. q IN {right_coset G s2 z | z | z IN group_carrier G}
                ==> hcoh_rep q IN group_carrier G`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(q:K->bool) y. q IN {right_coset G s2 z | z | z IN group_carrier G} /\
                    y IN group_carrier G
                    ==> hcoh_slip G s2 q y IN s2`
  (LABEL_TAC "slip") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HCOH_SLIP_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`q:K->bool`; `y:K`] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hcoh_cls; hcoh_slip] THEN
    SUBGOAL_THEN `hcoh_rep (q:K->bool) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `p:K = hcoh_rep q` THEN
    SUBGOAL_THEN
     `right_coset G s2 (group_mul G (group_mul G sg p) y) =
      right_coset G s2 (group_mul G p (y:K))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN
      SUBGOAL_THEN
       `group_div G (group_mul G (group_mul G sg p) y)
                    (group_mul G p y):K = sg`
      (fun th -> ASM_REWRITE_TAC[th]) THEN GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `hcoh_rep (right_coset G s2 (group_mul G p (y:K))) IN group_carrier G`
    ASSUME_TAC THENL
     [USE_THEN "rep" MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `group_mul G p (y:K)` THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    ABBREV_TAC `w:K = hcoh_rep (right_coset G s2 (group_mul G p (y:K)))` THEN
    GROUP_TAC;
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[HCOH_Z1_APPLY] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `hcoh_rep (q:K->bool) IN group_carrier G /\ hcoh_slip G s2 q y IN s2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G sg
       (group_mul G (hcoh_slip G s2 q y) (group_inv G sg)):K IN s2`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `u:K = group_mul G sg
             (group_mul G (hcoh_slip G s2 q y) (group_inv G sg))` THEN
    SUBGOAL_THEN
     `(tphi:B->B) ((f:K->B) ((c:K->K) u)) IN
      group_carrier(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [USE_THEN "tphin" MATCH_MP_TAC THEN
      UNDISCH_TAC
       `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
      REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL] THEN
    REMOVE_THEN "actmul" (fun th -> ASM_SIMP_TAC[th; GROUP_INV])]);;

(* Shapiro's lemma with a Hecke operator whose twist moves the base point:   *)
(* if the twist takes the value at x0 to the value at sg x0, sg in s2, the   *)
(* image of the Hecke operator is the transfer sum of ph x composed with c   *)
(* and the conjugation by sg (MLSHAP_PERM_SHAPIRO_HECKE is the case sg = 1). *)
let MLSHP_PERM_SHAPIRO_HECKE_MOVED = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) s2 (c:K->K) tphi
    (ph:((K->Y->A)->bool)->K->A) sg x gg.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        s2 subgroup_of G /\
        FINITE {right_coset G s2 z | z | z IN group_carrier G} /\
        (!y. y IN xs ==> ?s. s IN s2 /\ a s x0 = y) /\
        group_homomorphism (subgroup_generated G s2,G) c /\
        module_homomorphism k
         (product_module xs (\y:Y. ring_module k),
          product_module xs (\y:Y. ring_module k)) tphi /\
        hcoh_is_twist s2 c (product_module xs (\y:Y. ring_module k)) act
                      tphi /\
        sg IN s2 /\
        (!w. w IN group_carrier(FST(product_module xs (\y:Y. ring_module k)))
             ==> tphi w (a sg x0) = w x0) /\
        (!s. s IN s2 /\ a s x0 = x0
             ==> a (c (group_mul G sg (group_mul G s (group_inv G sg)))) x0 =
                 x0) /\
        (!f gg. f IN crossed_homomorphisms G
                      (product_module xs (\y:Y. ring_module k)) act /\
                gg IN group_carrier G /\ a gg x0 = x0
                ==> ph (hcoh_h1pi G (product_module xs (\y:Y. ring_module k))
                                  act f) gg = f gg x0) /\
        x IN group_carrier(FST(hcoh_h1_space G
               (product_module xs (\y:Y. ring_module k)) act)) /\
        gg IN group_carrier G /\ a gg x0 = x0
        ==> ph (hcoh_h1 G s2 c (product_module xs (\y:Y. ring_module k)) act
                        tphi x) gg =
            group_sum (FST(ring_module k))
             {left_coset G y
                ({t | t IN group_carrier G /\ a t x0 = x0} INTER s2) | y |
              y IN {t | t IN group_carrier G /\ a t x0 = x0}}
             (\xc. ph x (c (group_mul G sg
                      (group_mul G (group_transfer_element G gg xc)
                                   (group_inv G sg)))))`,
  let v_t = `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`
  and c' = `\s:K. (c:K->K) (group_mul G sg (group_mul G s (group_inv G sg)))`
  and t' = `\v:Y->A. (act:K->(Y->A)->(Y->A)) (group_inv G sg)
                       ((tphi:(Y->A)->(Y->A)) v)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (list_mk_comb(`group_module:A ring->K group->(Y->A)group#(A->(Y->A)->(Y->A))
                   ->(K->(Y->A)->(Y->A))->bool`,
      [`k:A ring`; `G:K group`; v_t; `act:K->(Y->A)->(Y->A)`]))
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:K) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `group_carrier(G:K group)`; `s2:K->bool`;
    `c:K->K`; v_t; `act:K->(Y->A)->(Y->A)`; `tphi:(Y->A)->(Y->A)`; `sg:K`]
   MLSHP_CONJ_PAIR) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `group_carrier(G:K group)`; `s2:K->bool`;
    `c:K->K`; v_t; `act:K->(Y->A)->(Y->A)`; `tphi:(Y->A)->(Y->A)`; `sg:K`;
    `x:(K->Y->A)->bool`] MLSHP_HECKE_CONJ) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`;
    `act:K->(Y->A)->(Y->A)`; `s2:K->bool`; c'; t';
    `ph:((K->Y->A)->bool)->K->A`; `x:(K->Y->A)->bool`; `gg:K`]
   MLSHAP_PERM_SHAPIRO_HECKE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:Y->A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; RESTRICTION; GROUP_INV_INV]);;

(* ========================================================================= *)
(* 2. Sets with an action of GL2(Z/m) at the level group Gamma_H(N), m prime *)
(* to N: the facts that Shapiro's lemma and the Hecke operators need.        *)
(* ========================================================================= *)

(* A matrix of determinant 1 over Z/m is the reduction of an element of      *)
(* Gamma_H(N) INTER Gamma^0(l), for m prime to N l (the Chinese remainder    *)
(* theorem and INT_DET2_LIFT).                                               *)
let MLSHP_SL_LIFT = prove
 (`!N (H:int->bool) m l (s:int^2^2).
        ~(m = 0) /\ coprime(m,N * l) /\
        H subgroup_of unit_group(integer_mod_ring N) /\
        s IN group_carrier(special_linear_group (integer_mod_ring m))
        ==> ?t. t IN cohcarrier_gamma_h N H /\
                t IN cohcarrier_gamma0_upper l /\
                ring_matrix_map (ring_of_int (integer_mod_ring m)) t = s`,
  let crt = INTEGER_RULE
   `!mm n u v:int. coprime(mm,n)
                   ==> ?x. (x == u) (mod mm) /\ (x == v) (mod n)`
  and chn = INTEGER_RULE
   `!mm n x y:int. coprime(mm,n) /\ (x == y) (mod mm) /\ (x == y) (mod n)
                   ==> (x == y) (mod (mm * n))`
  and trn = INTEGER_RULE
   `!n x y z:int. (x == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`
  and cg = INTEGER_RULE
   `!n a b c d a1 b1 c1 d1:int.
        (a1 == a) (mod n) /\ (b1 == b) (mod n) /\
        (c1 == c) (mod n) /\ (d1 == d) (mod n)
        ==> (a1 * d1 - b1 * c1 == a * d - b * c) (mod n)`
  and fin = INTEGER_RULE
   `!mm nn ll x x1 x2 y:int.
        (x2 == x1) (mod (mm * nn * ll)) /\ (x1 == x) (mod mm) /\
        (x1 == y) (mod (nn * ll))
        ==> (x2 == x) (mod mm) /\ (x2 == y) (mod nn) /\ (x2 == y) (mod ll)` in
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MOD_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(&m:int,&N * &l)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_coprime]; ALL_TAC] THEN
  MP_TAC(SPECL [`&m:int`; `&N * &l:int`; `a:int`; `&1:int`] crt) THEN
  MP_TAC(SPECL [`&m:int`; `&N * &l:int`; `b:int`; `&0:int`] crt) THEN
  MP_TAC(SPECL [`&m:int`; `&N * &l:int`; `c:int`; `&0:int`] crt) THEN
  MP_TAC(SPECL [`&m:int`; `&N * &l:int`; `d:int`; `&1:int`] crt) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:int` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&m * &N * &l:int`; `a1:int`; `b1:int`; `c1:int`; `d1:int`]
    INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC chn THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC trn THENL
     [EXISTS_TAC `a * d - b * c:int` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC cg THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `&1 * &1 - &0 * &0:int` THEN CONJ_TAC THENL
       [MATCH_MP_TAC cg THEN ASM_REWRITE_TAC[]; CONV_TAC INTEGER_RULE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:int` (X_CHOOSE_THEN `b2:int`
   (X_CHOOSE_THEN `c2:int` (X_CHOOSE_THEN `d2:int` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `ring_mat2 a2 b2 c2 d2:int^2^2` THEN
  ASM_REWRITE_TAC[IN_COHCARRIER_GAMMA_H_MAT2; IN_COHCARRIER_GAMMA0_UPPER_MAT2;
    RING_MATRIX_MAP_MAT2; INTEGER_MOD_RING_OF_INT; RING_MAT2_EQ] THEN
  MP_TAC(SPECL [`&m:int`; `&N:int`; `&l:int`; `a:int`; `a1:int`; `a2:int`;
                `&1:int`] fin) THEN
  MP_TAC(SPECL [`&m:int`; `&N:int`; `&l:int`; `b:int`; `b1:int`; `b2:int`;
                `&0:int`] fin) THEN
  MP_TAC(SPECL [`&m:int`; `&N:int`; `&l:int`; `c:int`; `c1:int`; `c2:int`;
                `&0:int`] fin) THEN
  MP_TAC(SPECL [`&m:int`; `&N:int`; `&l:int`; `d:int`; `d1:int`; `d2:int`;
                `&1:int`] fin) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [UNDISCH_TAC `(c2:int == &0) (mod &N)` THEN CONV_TAC INTEGER_RULE;
    SUBGOAL_THEN `d2 rem &N = &1 rem &N` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_REM_EQ];
      MATCH_MP_TAC MLSHAP_ONE_IN_SUBGROUP THEN ASM_REWRITE_TAC[]];
    UNDISCH_TAC `(b2:int == &0) (mod &l)` THEN CONV_TAC INTEGER_RULE;
    ASM_MESON_TAC[INT_REM_EQ]; ASM_SMT_TAC[INT_REM_EQ];
    ASM_SMT_TAC[INT_REM_EQ]; ASM_SMT_TAC[INT_REM_EQ]]);;

(* An action of a group gives an action of every group that maps to it by a  *)
(* homomorphism.                                                             *)
let MLSHP_GROUP_ACTION_HOMOMORPHISM = prove
 (`!(G:K group) (G':L group) (f:K->L) (xs:Y->bool) (a:L->Y->Y).
        group_action G' xs a /\ group_homomorphism (G,G') f
        ==> group_action G xs (\g x. a (f g) x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_action; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* A set xs with an action a of GL2(Z/m): Gamma_H(N) acts on it through the  *)
(* reduction modulo m, and the functions on xs are a module of GL2(Z/m) and  *)
(* of Gamma_H(N) (the modules of the statements below).                      *)
let MLSHP_GSET_FACTS = prove
 (`!N (H:int->bool) m (xs:P->bool) (a:int^2^2->P->P) (k:A ring).
        H subgroup_of unit_group(integer_mod_ring N) /\
        group_action (general_linear_group (integer_mod_ring m)) xs a
        ==> group_action
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             xs
             (\gg x. a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                          gg) x) /\
            (!gg f. gg IN group_carrier
                           (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
                    ==> ml_red_act m (mgs_fun_act m a xs) gg (f:P->A) =
                        RESTRICTION xs
                         (\y. f (a (ring_matrix_map
                                     (ring_of_int (integer_mod_ring m))
                                     (group_inv
                                       (subgroup_generated
                                         (special_linear_group integer_ring)
                                         (cohcarrier_gamma_h N H))
                                       gg)) y))) /\
            group_module k
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (product_module xs (\x:P. ring_module k))
             (ml_red_act m (mgs_fun_act m a xs)) /\
            group_module k (general_linear_group (integer_mod_ring m))
             (product_module xs (\x:P. ring_module k))
             (mgs_fun_act m a xs)`,
  let grp_t = `subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N (H:int->bool))`
  and red_t = `ring_matrix_map (ring_of_int (integer_mod_ring m))
               :int^2^2->int^2^2` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `cohcarrier_gamma_h N (H:int->bool)`]
    MLSHAP_RED_HOMOMORPHISM) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `p /\ q /\ (p /\ q ==> r) /\ s ==> p /\ q /\ r /\ s`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLSHP_GROUP_ACTION_HOMOMORPHISM THEN
    EXISTS_TAC `general_linear_group (integer_mod_ring m):(int^2^2)group` THEN
    ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `gg:int^2^2` o MATCH_MP
      GROUP_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ml_red_act; mgs_fun_act; MLSHAP_GL_INV];
    STRIP_TAC THEN MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN
    EXISTS_TAC (mk_abs(`gg:int^2^2`,mk_abs(`x:P`,
      mk_comb(mk_comb(`a:int^2^2->P->P`,mk_comb(red_t,`gg:int^2^2`)),
              `x:P`)))) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN
    EXISTS_TAC `a:int^2^2->P->P` THEN
    ASM_REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV]]);;

(* The facts on the Hecke correspondence at l (l <> 0 prime to m) for a set  *)
(* on which the matrices of determinant 1 are transitive: Gamma_H(N) INTER   *)
(* Gamma^0(l) is transitive (MLSHP_SL_LIFT), and the action of diag(l,1) is  *)
(* a twist (MLSHAP_RED_TWIST).                                               *)
let MLSHP_GSET_HECKE_FACTS = prove
 (`!N (H:int->bool) m (xs:P->bool) (a:int^2^2->P->P) x0 (k:A ring) l.
        ~(m = 0) /\ coprime(m,N) /\
        H subgroup_of unit_group(integer_mod_ring N) /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        (!x. x IN xs
             ==> ?s. s IN group_carrier
                          (special_linear_group (integer_mod_ring m)) /\
                     a s x0 = x) /\
        ~(l = 0) /\ coprime(l,m)
        ==> (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H) /\
            FINITE
             {right_coset
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) z |
              z |
              z IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h N H))} /\
            (!y. y IN xs
                 ==> ?s. s IN cohcarrier_gamma_h N H INTER
                              cohcarrier_gamma0_upper l /\
                         a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                              s) x0 = y) /\
            group_homomorphism
             (subgroup_generated
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l),
              subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (hcoh_c_top l) /\
            module_homomorphism k
             (product_module xs (\x:P. ring_module k),
              product_module xs (\x:P. ring_module k))
             (mgs_fun_act m a xs
               (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))) /\
            hcoh_is_twist
             (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
             (hcoh_c_top l)
             (product_module xs (\x:P. ring_module k))
             (ml_red_act m (mgs_fun_act m a xs))
             (mgs_fun_act m a xs
               (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
    `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`; `l:num`]
   MLSHAP_RED_TWIST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COHCARRIER_GAMMA_H_UPPER_RIGHT_COSETS_FINITE THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:P`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`N:num`; `H:int->bool`; `m:num`; `l:num`; `s:int^2^2`]
      MLSHP_SL_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COPRIME_RMUL] THEN ASM_MESON_TAC[COPRIME_SYM];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:int^2^2` THEN ASM_REWRITE_TAC[IN_INTER];
    SUBGOAL_THEN `hcoh_c_top l = cohcarrier_conj_upper l` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; hcoh_c_top]; ALL_TAC] THEN
    SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ml_red_act]]);;

(* ========================================================================= *)
(* 3. SHAPIRO'S LEMMA for a set with an action of GL2(Z/m) on which the      *)
(* matrices of determinant 1 are transitive, at Gamma_H(N): an isomorphism   *)
(* of H^1(Gamma_H(N), k[xs]) onto the homomorphisms from the stabilizer of   *)
(* the base point to k, with its value on the class of a crossed             *)
(* homomorphism, and the image of the Hecke operator of l (l <> 0 prime to   *)
(* m) as a transfer sum, for every sg in Gamma_H(N) INTER Gamma^0(l) whose   *)
(* reduction moves x0 where diag(l,1) moves it.                              *)
(* ========================================================================= *)

let mlshp_gset_tm =
 `!N (H:int->bool) m (xs:P->bool) (a:int^2^2->P->P) x0 (k:A ring).
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
     H subgroup_of unit_group(integer_mod_ring N) /\
     group_action (general_linear_group (integer_mod_ring m)) xs a /\
     x0 IN xs /\
     (!x. x IN xs
          ==> ?s. s IN group_carrier
                        (special_linear_group (integer_mod_ring m)) /\
                  a s x0 = x)
     ==> st SUBSET cohcarrier_gamma_h N H /\
         st subgroup_of special_linear_group integer_ring /\
         ?ph. module_isomorphism k
               (ml_h1_coeff N H m (product_module xs (\x:P. ring_module k))
                  (mgs_fun_act m a xs),
                (subgroup_generated
                  (FST(product_module st (\gg:int^2^2. ring_module k)))
                  {f | f IN EXTENSIONAL st /\
                       group_homomorphism
                        (subgroup_generated
                          (special_linear_group integer_ring) st,
                         FST(ring_module k)) f},
                 SND(product_module st (\gg:int^2^2. ring_module k)))) ph /\
              (!f gg. f IN crossed_homomorphisms grp
                             (product_module xs (\x:P. ring_module k))
                             (ml_red_act m (mgs_fun_act m a xs)) /\
                      gg IN st
                      ==> ph (hcoh_h1pi grp
                               (product_module xs (\x:P. ring_module k))
                               (ml_red_act m (mgs_fun_act m a xs)) f) gg =
                          f gg x0) /\
              (!l x sg gg.
                  ~(l = 0) /\ coprime(l,m) /\
                  x IN group_carrier(FST(ml_h1_coeff N H m
                         (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs))) /\
                  sg IN cohcarrier_gamma_h N H /\
                  sg IN cohcarrier_gamma0_upper l /\
                  a (ring_matrix_map (ring_of_int (integer_mod_ring m)) sg)
                    x0 =
                  a (cuspidal_diag_elem m
                      (ring_of_num (integer_mod_ring m) l)) x0 /\
                  gg IN st
                  ==> ml_hecke_coeff N H m
                        (product_module xs (\x:P. ring_module k))
                        (mgs_fun_act m a xs) l x IN
                      group_carrier(FST(ml_h1_coeff N H m
                         (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs))) /\
                      ph (ml_hecke_coeff N H m
                           (product_module xs (\x:P. ring_module k))
                           (mgs_fun_act m a xs) l x) gg =
                      group_sum (FST(ring_module k))
                       {left_coset (special_linear_group integer_ring) y
                          (st INTER cohcarrier_gamma0_upper l) | y |
                        y IN st}
                       (\xc. ph x
                          (cohcarrier_conj_upper l
                            (group_mul (special_linear_group integer_ring) sg
                              (group_mul (special_linear_group integer_ring)
                                (group_transfer_element
                                  (special_linear_group integer_ring) gg xc)
                                (group_inv (special_linear_group integer_ring)
                                           sg))))))`;;

(* The reduction modulo m of conj_upper l s is the conjugate of the          *)
(* reduction of s by diag(l,1) (the identity behind MLSHAP_RED_TWIST).       *)
let MLSHP_RED_CONJ_UPPER = prove
 (`!m l (s:int^2^2).
        ~(l = 0) /\ s IN cohcarrier_gamma0_upper l
        ==> group_mul (general_linear_group (integer_mod_ring m))
              (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))
              (ring_matrix_map (ring_of_int (integer_mod_ring m))
                (cohcarrier_conj_upper l s)) =
            group_mul (general_linear_group (integer_mod_ring m))
              (ring_matrix_map (ring_of_int (integer_mod_ring m)) s)
              (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM MLSHAP_DIAG_ELEM_RED] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_mod_ring m`;
    `ring_of_int (integer_mod_ring m)`;
    `ring_mat2 (&l:int) (&0) (&0) (&1)`; `cohcarrier_conj_upper l s`]
   RING_MATRIX_MAP_MUL) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `integer_mod_ring m`;
    `ring_of_int (integer_mod_ring m)`;
    `s:int^2^2`; `ring_mat2 (&l:int) (&0) (&0) (&1)`]
   RING_MATRIX_MAP_MUL) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; ring_matrix;
              INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC MLSHAP_DIAG_CONJ_UPPER THEN
  ASM_REWRITE_TAC[]);;

(* conj_upper l maps Gamma^0(l) into SL2(Z).                                 *)
let MLSHP_CONJ_UPPER_IN_SL = prove
 (`!l (g:int^2^2).
        ~(l = 0) /\ g IN cohcarrier_gamma0_upper l
        ==> cohcarrier_conj_upper l g IN
            group_carrier(special_linear_group integer_ring)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `group_carrier(unit_group(integer_mod_ring 1))`;
                `l:num`; `g:int^2^2`] COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  UNDISCH_TAC `(g:int^2^2) IN cohcarrier_gamma0_upper l` THEN
  ASM_REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; cohcarrier_gamma0_upper;
                  congruence_subgroup_0; IN_ELIM_THM; INT_DIVIDES_1] THEN
  SIMP_TAC[]);;

(* For an action a of GL2(Z/m): if sg moves x0 where diag(l,1) moves it and  *)
(* s fixes x0, then conj_upper l (sg s sg^-1) fixes x0.                      *)
let MLSHP_CONJ_FIX = prove
 (`!m l (xs:P->bool) (a:int^2^2->P->P) x0 (sg:int^2^2) s.
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        x0 IN xs /\ ~(l = 0) /\ coprime(l,m) /\
        sg IN cohcarrier_gamma0_upper l /\ s IN cohcarrier_gamma0_upper l /\
        a (ring_matrix_map (ring_of_int (integer_mod_ring m)) sg) x0 =
        a (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)) x0 /\
        a (ring_matrix_map (ring_of_int (integer_mod_ring m)) s) x0 = x0
        ==> a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                (cohcarrier_conj_upper l
                  (group_mul (special_linear_group integer_ring) sg
                    (group_mul (special_linear_group integer_ring) s
                      (group_inv (special_linear_group integer_ring) sg)))))
              x0 = x0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `dl = cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)` THEN
  SUBGOAL_THEN
   `(dl:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [EXPAND_TAC "dl" THEN MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `l:num` COHCARRIER_GAMMA0_UPPER_SUBGROUP) THEN
  REWRITE_TAC[subgroup_of; SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul (special_linear_group integer_ring) sg
      (group_mul (special_linear_group integer_ring) (s:int^2^2)
        (group_inv (special_linear_group integer_ring) sg)) IN
    cohcarrier_gamma0_upper l /\
    group_mul (special_linear_group integer_ring)
     (group_mul (special_linear_group integer_ring) sg
       (group_mul (special_linear_group integer_ring) (s:int^2^2)
         (group_inv (special_linear_group integer_ring) sg))) sg =
    group_mul (special_linear_group integer_ring) sg s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(sg:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
      (s:int^2^2) IN group_carrier(special_linear_group integer_ring)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; GROUP_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = group_mul (special_linear_group integer_ring) sg
         (group_mul (special_linear_group integer_ring) (s:int^2^2)
           (group_inv (special_linear_group integer_ring) sg))` THEN
  SUBGOAL_THEN
   `(sg:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    (y:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_conj_upper l y IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MLSHP_CONJ_UPPER_IN_SL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `group_carrier(special_linear_group integer_ring:(int^2^2)group)`]
   MLSHAP_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rin") (LABEL_TAC "rmul")) THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m)) (y:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m))
      (cohcarrier_conj_upper l y) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m)) (sg:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (integer_mod_ring m))
      (ring_matrix_map (ring_of_int (integer_mod_ring m)) (y:int^2^2))
      (ring_matrix_map (ring_of_int (integer_mod_ring m)) (sg:int^2^2)) =
    group_mul (general_linear_group (integer_mod_ring m))
      (ring_matrix_map (ring_of_int (integer_mod_ring m)) sg)
      (ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2))`
  (LABEL_TAC "r") THENL
   [REMOVE_THEN "rmul" (fun th -> ASM_SIMP_TAC[GSYM th]); ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `l:num`; `y:int^2^2`] MLSHP_RED_CONJ_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "c") THEN
  ABBREV_TAC `cy = cohcarrier_conj_upper l y` THEN
  ABBREV_TAC `ry = ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (y:int^2^2):int^2^2` THEN
  ABBREV_TAC `rc = ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (cy:int^2^2):int^2^2` THEN
  ABBREV_TAC `rg = ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (sg:int^2^2):int^2^2` THEN
  ABBREV_TAC `rs = ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (s:int^2^2):int^2^2` THEN
  SUBGOAL_THEN
   `(a:int^2^2->P->P) dl (a rc x0) = a dl x0`
  ASSUME_TAC THENL
   [MAP_EVERY (fun (g,h) ->
      MP_TAC(ISPECL
       [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
        `xs:P->bool`; `a:int^2^2->P->P`; g; h; `x0:P`] GROUP_ACTION_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC])
     [`rg:int^2^2`,`rs:int^2^2`; `ry:int^2^2`,`rg:int^2^2`;
      `ry:int^2^2`,`dl:int^2^2`; `dl:int^2^2`,`rc:int^2^2`] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "c" SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `(a:int^2^2->P->P) rg x0 = a dl x0` (SUBST1_TAC o SYM) THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "r" SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `xs:P->bool`; `a:int^2^2->P->P`; `dl:int^2^2`; `x0:P`]
   GROUP_ACTION_LINV) THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `xs:P->bool`; `a:int^2^2->P->P`; `dl:int^2^2`; `(a:int^2^2->P->P) rc x0`]
   GROUP_ACTION_LINV) THEN
  SUBGOAL_THEN `(a:int^2^2->P->P) rc x0 IN xs` ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_action (general_linear_group (integer_mod_ring m))
                   (xs:P->bool) (a:int^2^2->P->P)` THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN ACCEPT_TAC]);;

let MLSHP_GSET_SHAPIRO = prove
 (let st_t = `{t | t IN cohcarrier_gamma_h N (H:int->bool) /\
                   (a:int^2^2->P->P)
                     (ring_matrix_map (ring_of_int (integer_mod_ring m)) t)
                     x0 = x0}`
  and grp_t = `subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N (H:int->bool))` in
  let vs,bod = strip_forall mlshp_gset_tm in
  list_mk_forall(vs,vsubst [st_t,`st:int^2^2->bool`;
                            grp_t,`grp:(int^2^2)group`] bod),
  let grp_t = `subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N (H:int->bool))`
  and act_t = `\(gg:int^2^2) (x:P).
                 (a:int^2^2->P->P)
                   (ring_matrix_map (ring_of_int (integer_mod_ring m)) gg) x`
  and ind_t = `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)
               :int^2^2->(P->A)->(P->A)`
  and vm_t = `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`
  and s2_t = `cohcarrier_gamma_h N (H:int->bool) INTER
              cohcarrier_gamma0_upper l`
  and tw_t = `mgs_fun_act m (a:int^2^2->P->P) xs
               (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))
              :(P->A)->(P->A)`
  and ph_t = `ph:((int^2^2->P->A)->bool)->int^2^2->A`
  and x_t = `x:(int^2^2->P->A)->bool` in
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "act")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `cohcarrier_gamma_h N (H:int->bool)` THEN
    MP_TAC(ISPECL [grp_t; `xs:P->bool`; act_t; `x0:P`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    ASM_REWRITE_TAC[group_stabilizer] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; grp_t; `xs:P->bool`; act_t; `x0:P`; ind_t]
    MLSHAP_PERM_SHAPIRO) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `H:int->bool`; `m:num`; `xs:P->bool`;
                   `a:int^2^2->P->P`; `x0:P`; `k:A ring`; `1`]
      MLSHP_GSET_HECKE_FACTS) THEN
    ASM_REWRITE_TAC[ARITH_EQ; COPRIME_1] THEN
    DISCH_THEN(MP_TAC o SPEC `y:P` o el 2 o CONJUNCTS) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_INTER] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN ph_t
    (CONJUNCTS_THEN2 (LABEL_TAC "iso0") (LABEL_TAC "phf"))) THEN
  EXISTS_TAC ph_t THEN
  CONJ_TAC THENL [USE_THEN "iso0" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:int^2^2->P->A`; `gg:int^2^2`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "phf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; x_t; `sg:int^2^2`; `gg:int^2^2`] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`; `l:num`]
    MLSHP_GSET_HECKE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; grp_t;
    mk_comb(`group_carrier:(int^2^2)group->int^2^2->bool`,grp_t);
    s2_t; `hcoh_c_top l`; vm_t; ind_t; tw_t]
   MODULE_HOMOMORPHISM_HCOH_H1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC x_t o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; grp_t; `xs:P->bool`; act_t; `x0:P`; ind_t; s2_t;
    `hcoh_c_top l`; tw_t; ph_t; `sg:int^2^2`; x_t; `gg:int^2^2`]
   MLSHP_PERM_SHAPIRO_HECKE_MOVED) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_INTER] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w:P->A` THEN DISCH_TAC THEN
      REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV] THEN
      SUBGOAL_THEN
       `cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l) IN
        group_carrier(general_linear_group (integer_mod_ring m))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
        MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:int^2^2->P->P)
          (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)) x0 IN
        xs`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `group_action (general_linear_group (integer_mod_ring m))
                       (xs:P->bool) (a:int^2^2->P->P)` THEN
        REWRITE_TAC[group_action] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:int^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; hcoh_c_top] THEN
      MATCH_MP_TAC MLSHP_CONJ_FIX THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(fun th ->
    if not(is_binary "SUBSET" (concl th)) then NO_TAC else
    let st = lhand(concl th) in
    SUBGOAL_THEN
     (mk_eq(list_mk_icomb "INTER" [st; s2_t],
            list_mk_icomb "INTER" [st; `cohcarrier_gamma0_upper l`]))
    ASSUME_TAC THENL
     [MP_TAC th THEN SPEC_TAC(st,`st:int^2^2->bool`) THEN SET_TAC[];
      ALL_TAC]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
                  MLSHAP_TRANSFER_ELEMENT_SUBGROUP; hcoh_c_top;
                  CONJUNCT2 SUBGROUP_GENERATED]);;

(* ========================================================================= *)
(* 4. TORUS SETS: Shapiro's lemma with its map (the twin of                  *)
(* MLSHAP_TORUS_SHAPIRO for any modulus m prime to N and any torus set).     *)
(* ========================================================================= *)

(* If the stabilizer of x0 in GL2(Z/m) has elements of every determinant,    *)
(* the matrices of determinant 1 are transitive when GL2(Z/m) is.            *)
let MLSHP_SL_TRANSITIVE = prove
 (`!m (xs:P->bool) (a:int^2^2->P->P) x0.
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        x0 IN xs /\
        (!x. x IN xs
             ==> ?s. s IN group_carrier
                           (general_linear_group (integer_mod_ring m)) /\
                     a s x0 = x) /\
        (!u. ring_unit (integer_mod_ring m) u
             ==> ?b. b IN group_carrier
                           (general_linear_group (integer_mod_ring m)) /\
                     a b x0 = x0 /\
                     ring_matrix_det (integer_mod_ring m) b = u)
        ==> !x. x IN xs
                ==> ?s. s IN group_carrier
                              (special_linear_group (integer_mod_ring m)) /\
                        a s x0 = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:P`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_inv (integer_mod_ring m)
      (ring_matrix_det (integer_mod_ring m) (s:int^2^2))`) THEN
  SUBGOAL_THEN
   `ring_matrix (integer_mod_ring m) (s:int^2^2) /\
    ring_unit (integer_mod_ring m) (ring_matrix_det (integer_mod_ring m) s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(s:int^2^2) IN
      group_carrier(general_linear_group (integer_mod_ring m))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_UNIT_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:int^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_matrix (integer_mod_ring m) (b:int^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(b:int^2^2) IN
      group_carrier(general_linear_group (integer_mod_ring m))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group (integer_mod_ring m)) s (b:int^2^2)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
      `s:int^2^2`; `b:int^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SPECIAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MUL_RINV];
    UNDISCH_TAC
     `group_action (general_linear_group (integer_mod_ring m))
                   (xs:P->bool) (a:int^2^2->P->P)` THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* The matrix diag(u,1) over a ring: it is invertible when u is a unit, and  *)
(* its determinant is u.                                                     *)
let MLSHP_DIAG_DET = prove
 (`!(r:A ring) u.
        ring_unit r u
        ==> ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r) IN
            group_carrier(general_linear_group r) /\
            ring_matrix_det r (ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r)) =
            u`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO]);;

(* The facts of a torus set at the level groups Gamma_0: the matrices of     *)
(* determinant 1 are transitive, the stabilizer of the base point in         *)
(* Gamma_0(N) is Gamma_0(N m) INTER Gamma^0(m), and diag(l,1) fixes x0.      *)
let MLSHP_TORUS_FACTS = prove
 (`!N m (xs:P->bool) (a:int^2^2->P->P) x0.
        ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0
        ==> group_action (general_linear_group (integer_mod_ring m)) xs a /\
            x0 IN xs /\
            (!x. x IN xs
                 ==> ?s. s IN group_carrier
                               (special_linear_group (integer_mod_ring m)) /\
                         a s x0 = x) /\
            {t | t IN cohcarrier_gamma_h N
                        (group_carrier(unit_group(integer_mod_ring N))) /\
                 a (ring_matrix_map (ring_of_int (integer_mod_ring m)) t)
                   x0 = x0} =
            cohcarrier_gamma_h (N * m)
              (group_carrier(unit_group(integer_mod_ring (N * m)))) INTER
            cohcarrier_gamma0_upper m /\
            (!l. coprime(l,m)
                 ==> a (cuspidal_diag_elem m
                         (ring_of_num (integer_mod_ring m) l)) x0 = x0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_torus_set] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLSHP_SL_TRANSITIVE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `u:int` THEN DISCH_TAC THEN
    EXISTS_TAC
     `ring_mat2 u (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
                (ring_1 (integer_mod_ring m)):int^2^2` THEN
    ASM_SIMP_TAC[MLSHP_DIAG_DET; RING_MAT2_COMPONENT];
    REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                IN_COHCARRIER_GAMMA0_UPPER_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
    ASM_CASES_TAC `a1 * d1 - b1 * c1:int = &1` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_map (ring_of_int (integer_mod_ring m))
        (ring_mat2 a1 b1 c1 d1:int^2^2) IN
      group_carrier(general_linear_group (integer_mod_ring m))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLSHAP_RED_IN_GL THEN
      ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT; RING_OF_INT_EQ_0;
                INTEGER_MOD_RING_CHAR; GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `coprime(m:num,N)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l) IN
      group_carrier(general_linear_group (integer_mod_ring m))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
      MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[cuspidal_diag_elem; RING_MAT2_COMPONENT]]]);;

(* The conjugation by the identity in a transfer sum.                        *)
let MLSHP_SUM_ID_CONJ = prove
 (`!(G:K group) (ab:B group) st h (f:K->B) (c:K->K) gg.
        st subgroup_of G /\ h subgroup_of G /\ h SUBSET st /\ gg IN st
        ==> group_sum ab {left_coset G y h | y | y IN st}
              (\xc. f (c (group_mul G (group_id G)
                           (group_mul G (group_transfer_element G gg xc)
                                        (group_inv G (group_id G)))))) =
            group_sum ab {left_coset G y h | y | y IN st}
              (\xc. f (c (group_transfer_element G gg xc)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `xc:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `group_transfer_element G gg (xc:K->bool) IN group_carrier G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `st:K->bool`; `h:K->bool`; `gg:K`;
                   `xc:K->bool`] MLSHAP_TRANSFER_ELEMENT_IN) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(h:K->bool) subgroup_of G` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID]]);;

(* Shapiro's lemma for a torus set at the level groups Gamma_0, with its     *)
(* map: the class of a crossed homomorphism f goes to                        *)
(* y |-> f (conj_lower m y) x0 on Gamma_0(N m^2), and the Hecke operator of  *)
(* every l <> 0 prime to m (the primes of N included) goes to T_l.           *)
let MLSHAP_TORUS_SET_SHAPIRO = prove
 (`!N m (xs:P->bool) a x0 (k:A ring).
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0
     ==> ?ph. module_isomorphism k
               (ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N)))
                  m (product_module xs (\x:P. ring_module k))
                  (mgs_fun_act m a xs),
                cohcarrier_h1 (N * m EXP 2)
                  (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
                  (ring_module k)) ph /\
              (!f. f IN crossed_homomorphisms
                          (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N
                               (group_carrier(unit_group
                                 (integer_mod_ring N)))))
                          (product_module xs (\x:P. ring_module k))
                          (ml_red_act m (mgs_fun_act m a xs))
                   ==> ph (hcoh_h1pi
                            (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N
                                 (group_carrier(unit_group
                                   (integer_mod_ring N)))))
                            (product_module xs (\x:P. ring_module k))
                            (ml_red_act m (mgs_fun_act m a xs)) f) =
                       RESTRICTION
                        (cohcarrier_gamma_h (N * m EXP 2)
                          (group_carrier(unit_group
                            (integer_mod_ring (N * m EXP 2)))))
                        (\y. f (cohcarrier_conj_lower m y) x0)) /\
              (!l x. ~(l = 0) /\ coprime(l,m) /\
                     x IN group_carrier(FST(ml_h1_coeff N
                            (group_carrier(unit_group(integer_mod_ring N)))
                            m (product_module xs (\x:P. ring_module k))
                            (mgs_fun_act m a xs)))
                     ==> ph (ml_hecke_coeff N
                              (group_carrier(unit_group(integer_mod_ring N)))
                              m (product_module xs (\x:P. ring_module k))
                              (mgs_fun_act m a xs) l x) =
                         cohcarrier_hecke_t (N * m EXP 2)
                           (group_carrier(unit_group
                             (integer_mod_ring (N * m EXP 2))))
                           l (ring_module k) (ph x))`,
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and topm_t = `group_carrier(unit_group(integer_mod_ring (N * m)))`
  and hh_t = `cohcarrier_pre_h (N * m) m
               (group_carrier(unit_group(integer_mod_ring (N * m))))`
  and st_t = `cohcarrier_gamma_h (N * m)
               (group_carrier(unit_group(integer_mod_ring (N * m)))) INTER
              cohcarrier_gamma0_upper m`
  and g3_t = `cohcarrier_gamma_h ((N * m) * m)
               (cohcarrier_pre_h (N * m) m
                 (group_carrier(unit_group(integer_mod_ring (N * m)))))`
  and ph0_t = `ph0:((int^2^2->P->A)->bool)->int^2^2->A`
  and x_t = `x:(int^2^2->P->A)->bool` in
  let ins = vsubst [st_t,`st:int^2^2->bool`; g3_t,`g3:int^2^2->bool`;
                    hh_t,`hh:int->bool`] in
  let ph_t = ins
   `(\f:int^2^2->A. RESTRICTION g3 (\x. f (cohcarrier_conj_lower m x))) o
    (ph0:((int^2^2->P->A)->bool)->int^2^2->A)` in
  let in_st =
    MP_TAC(SPECL [`N * m`; `m:num`; topm_t]
      COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `N * m EXP 2 = (N * m) * m /\
    group_carrier(unit_group(integer_mod_ring ((N * m) * m))) =
    cohcarrier_pre_h (N * m) m
      (group_carrier(unit_group(integer_mod_ring (N * m))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MLSHAP_PRE_H_TOP] THEN REWRITE_TAC[EXP_2; MULT_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
     (LABEL_TAC "dfix"))))) THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `x0:P`; `k:A ring`] MLSHP_GSET_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  USE_THEN "stab" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN ph0_t (CONJUNCTS_THEN2 (LABEL_TAC "iso0")
     (CONJUNCTS_THEN2 (LABEL_TAC "phf") (LABEL_TAC "hk")))))) THEN
  SUBGOAL_THEN
   (ins `(hh:int->bool) subgroup_of
         unit_group(integer_mod_ring ((N * m) * m))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_PRE_H_SUBGROUP THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `(g3:int^2^2->bool) subgroup_of special_linear_group integer_ring`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N * m`; topm_t; `m:num`] MLSHAP_CONJ_LOWER_ISOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; DISCH_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(ins
     `module_isomorphism k
       (hcoh_h1_space
         (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h N
             (group_carrier(unit_group(integer_mod_ring N)))))
         (product_module (xs:P->bool) (\x:P. ring_module (k:A ring)))
         (ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)),
        cohcarrier_h1 ((N * m) * m) hh (ring_module k))`,ph_t))
  ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_h1] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    USE_THEN "iso0" (fun th ->
      EXISTS_TAC (rand(rand(rator(concl th)))) THEN REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MLSHAP_HOM_PRECOMPOSE_ISOMORPHISM THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  EXISTS_TAC ph_t THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:int^2^2->P->A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "phf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN in_st;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; x_t] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   (ins `group_homomorphism
          (subgroup_generated (special_linear_group integer_ring) st,
           FST(ring_module (k:A ring)))
          ((ph0:((int^2^2->P->A)->bool)->int^2^2->A) x)`)
  ASSUME_TAC THENL
   [USE_THEN "iso0" (MP_TAC o SPEC x_t o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `special_linear_group integer_ring:(int^2^2)group`; st_t]
     MLSHAP_HOM_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(FST(ring_module (k:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; ABELIAN_RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[o_THM; cohcarrier_hecke_t; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `gg:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN (ins `cohcarrier_conj_lower m gg IN (st:int^2^2->bool)`)
  ASSUME_TAC THENL [in_st; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:int^2^2->P->P)
      (ring_matrix_map (ring_of_int (integer_mod_ring m))
        (group_id(special_linear_group integer_ring):int^2^2)) x0 = x0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`m:num`;
      `group_carrier(special_linear_group integer_ring:(int^2^2)group)`]
     MLSHAP_RED_HOMOMORPHISM) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    UNDISCH_TAC
     `group_action (general_linear_group (integer_mod_ring m))
                   (xs:P->bool) (a:int^2^2->P->P)` THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "hk" (MP_TAC o SPECL
   [`l:num`; x_t; `group_id(special_linear_group integer_ring):int^2^2`;
    `cohcarrier_conj_lower m gg`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBGROUP_ID; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                 COHCARRIER_GAMMA_H_SUBGROUP; CARRIER_SUBGROUP_OF];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   (ins `((st:int^2^2->bool) INTER cohcarrier_gamma0_upper l) subgroup_of
         special_linear_group integer_ring`)
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `FST(ring_module (k:A ring))`; st_t;
    ins `(st:int^2^2->bool) INTER cohcarrier_gamma0_upper l`;
    `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x`;
    `cohcarrier_conj_upper l`; `cohcarrier_conj_lower m gg`]
   MLSHP_SUM_ID_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTER_SUBSET]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [ins `subgroup_generated (special_linear_group integer_ring)
                            (g3:int^2^2->bool)`;
    ins `subgroup_generated (special_linear_group integer_ring)
                            (st:int^2^2->bool)`;
    `FST(ring_module (k:A ring))`;
    `cohcarrier_conj_lower m`;
    ins `(g3:int^2^2->bool) INTER cohcarrier_gamma0_upper l`;
    ins `(st:int^2^2->bool) INTER cohcarrier_gamma0_upper l`;
    `((ph0:((int^2^2->P->A)->bool)->int^2^2->A) x)
     o cohcarrier_conj_upper l`;
    `gg:int^2^2`] MLSHAP_TRANSFER_SUM_ISOMORPHISM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
                 MLSHAP_CONJ_LOWER_IMAGE_UPPER;
                 COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE;
                 SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET;
                 CARRIER_SUBGROUP_OF] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
      ASM_SIMP_TAC[INTER_SUBSET];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       (ins `subgroup_generated (special_linear_group integer_ring)
                                (st:int^2^2->bool)`) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MLSHAP_CONJ_UPPER_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               LEFT_COSET_SUBGROUP_GENERATED;
               MLSHAP_TRANSFER_ELEMENT_SUBGROUP; o_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (ins `group_transfer_element (special_linear_group integer_ring) gg xc IN
         (g3:int^2^2->bool) INTER cohcarrier_gamma0_upper l`)
  MP_TAC THENL
   [MATCH_MP_TAC MLSHAP_TRANSFER_ELEMENT_IN THEN EXISTS_TAC g3_t THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                 INTER_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `te = group_transfer_element (special_linear_group integer_ring)
           gg (xc:int^2^2->bool)` THEN
  REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(N * m) * m`; hh_t; `l:num`; `te:int^2^2`]
    COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLSHAP_CONJ_LOWER_UPPER THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(te:int^2^2) IN cohcarrier_gamma0_upper l` THEN
  UNDISCH_TAC (ins `(te:int^2^2) IN (g3:int^2^2->bool)`) THEN
  REWRITE_TAC[cohcarrier_gamma_h; congruence_subgroup_0;
              cohcarrier_gamma0_upper; IN_ELIM_THM; GSYM INT_OF_NUM_MUL] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    REWRITE_TAC[th2] THEN MP_TAC th1)) THEN
  CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* 5. THE STABILIZER B_H: Shapiro's lemma onto Hom(Gamma_hn(N m), k) with    *)
(* the twisted operators <d> T_l.                                            *)
(* ========================================================================= *)

(* In a finite abelian group G with a subgroup h such that every element     *)
(* is a square times an element of h (the index of h is odd), an element     *)
(* whose square lies in h lies in h: squaring is onto G/h, hence one to      *)
(* one.                                                                      *)
let MLSHP_SQUARE_IN_SUBGROUP = prove
 (`!(G:A group) h.
        FINITE(group_carrier G) /\ abelian_group G /\ h subgroup_of G /\
        (!u. u IN group_carrier G
             ==> ?w c. w IN group_carrier G /\ c IN h /\
                       u = group_mul G (group_mul G w w) c)
        ==> !u. u IN group_carrier G /\ group_mul G u u IN h ==> u IN h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN h ==> c IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`group_carrier(quotient_group G (h:A->bool))`;
    `\X:A->bool. group_mul (quotient_group G h) X X`]
   SURJECTIVE_IFF_INJECTIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP] THEN
    REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:A` o check (fun th ->
      is_forall(concl th) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `c:A`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `w:A` THEN
    SUBGOAL_THEN `(c:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RIGHT_COSET_EQ; GROUP_MUL] THEN
    SUBGOAL_THEN
     `group_div G (group_mul G w w) (group_mul G (group_mul G w w) c):A =
      group_inv G c`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_mul G w w) c:A = group_mul G c (group_mul G w w)`
      SUBST1_TAC THENL
       [ASM_MESON_TAC[abelian_group; GROUP_MUL]; GROUP_TAC];
      ASM_SIMP_TAC[IN_SUBGROUP_INV]];
    DISCH_TAC THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `right_coset G h (u:A) IN group_carrier(quotient_group G h) /\
      right_coset G h (group_id G:A) IN group_carrier(quotient_group G h)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_MESON_TAC[GROUP_ID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`right_coset G h (u:A)`; `right_coset G h (group_id G:A)`]) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; GROUP_ID; RIGHT_COSET_EQ; GROUP_MUL;
                 GROUP_MUL_LID; group_div; GROUP_INV_ID; GROUP_MUL_RID]]);;

(* The facts of a transitive set whose base point has the stabilizer B_H:    *)
(* the matrices of determinant 1 are transitive (B_H has elements of every   *)
(* determinant: w w c is the determinant of diag(w c,w)), and the stabilizer *)
(* of the base point in Gamma_0(N) is Gamma_hn(N m).                         *)
let mlshp_borel_hyps =
 `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
  hm subgroup_of unit_group(integer_mod_ring m) /\
  (!u. u IN group_carrier(unit_group(integer_mod_ring m))
       ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                 c IN hm /\
                 u = ring_mul (integer_mod_ring m)
                       (ring_mul (integer_mod_ring m) w w) c) /\
  FINITE (xs:P->bool) /\
  group_action (general_linear_group (integer_mod_ring m)) xs
               (a:int^2^2->P->P) /\
  x0 IN xs /\
  (!x. x IN xs
       ==> ?s. s IN group_carrier
                     (general_linear_group (integer_mod_ring m)) /\
               a s x0 = x) /\
  (!s. s IN group_carrier(general_linear_group (integer_mod_ring m))
       ==> (a s x0 = x0 <=>
            s$2$1 = ring_0 (integer_mod_ring m) /\
            ring_div (integer_mod_ring m) (s$1$1) (s$2$2) IN hm))`;;

let MLSHP_BOREL_SL_TRANSITIVE = prove
 (mk_imp(mlshp_borel_hyps,
   `!x. x IN (xs:P->bool)
        ==> ?s. s IN group_carrier
                      (special_linear_group (integer_mod_ring m)) /\
                (a:int^2^2->P->P) s x0 = x`),
  STRIP_TAC THEN MATCH_MP_TAC MLSHP_SL_TRANSITIVE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:int` o check (fun th ->
    is_forall(concl th) &&
    is_exists(rand(snd(dest_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_THEN `c:int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  SUBGOAL_THEN `ring_unit (integer_mod_ring m) c` ASSUME_TAC THENL
   [UNDISCH_TAC `hm subgroup_of unit_group(integer_mod_ring m)` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w IN ring_carrier(integer_mod_ring m) /\
    c IN ring_carrier(integer_mod_ring m) /\
    ring_inv (integer_mod_ring m) w IN ring_carrier(integer_mod_ring m) /\
    ring_mul (integer_mod_ring m) w (ring_inv (integer_mod_ring m) w) =
    ring_1 (integer_mod_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `wi = ring_inv (integer_mod_ring m) w` THEN
  EXISTS_TAC
   `ring_mat2 (ring_mul (integer_mod_ring m) w c)
              (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
              w:int^2^2` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_MUL; RING_0; RING_MUL_LZERO; RING_SUB_RZERO;
                 RING_UNIT_MUL];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_COMPONENT; RING_MATRIX_DET_MAT2; RING_MUL; RING_0;
               ring_div] THEN
  SUBGOAL_THEN
   `ring_mul (integer_mod_ring m) (ring_mul (integer_mod_ring m) w c) wi = c`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_mul (integer_mod_ring m) w wi = ring_1 (integer_mod_ring m)` THEN
    MLSHP_RING_TAC;
    ASM_REWRITE_TAC[] THEN MLSHP_RING_TAC]);;

(* For a subgroup hm of the units modulo m such that every unit is a square  *)
(* times an element of hm: a unit whose square lies in hm lies in hm; and    *)
(* for x y = 1 the quotient x / y lies in hm iff y does.                     *)
let MLSHP_BOREL_SQUARE = prove
 (`!m (hm:int->bool).
        ~(m = 0) /\ hm subgroup_of unit_group(integer_mod_ring m) /\
        (!u. u IN group_carrier(unit_group(integer_mod_ring m))
             ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                       c IN hm /\
                       u = ring_mul (integer_mod_ring m)
                             (ring_mul (integer_mod_ring m) w w) c)
        ==> !u. ring_unit (integer_mod_ring m) u /\
                ring_mul (integer_mod_ring m) u u IN hm
                ==> u IN hm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring m)`; `hm:int->bool`]
    MLSHP_SQUARE_IN_SUBGROUP) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ring_carrier(integer_mod_ring m)` THEN
  ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[RING_UNIT_IN_CARRIER]);;

let MLSHP_BOREL_RATIO = prove
 (`!m (hm:int->bool) x y.
        ~(m = 0) /\ hm subgroup_of unit_group(integer_mod_ring m) /\
        (!u. u IN group_carrier(unit_group(integer_mod_ring m))
             ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                       c IN hm /\
                       u = ring_mul (integer_mod_ring m)
                             (ring_mul (integer_mod_ring m) w w) c) /\
        x IN ring_carrier(integer_mod_ring m) /\
        y IN ring_carrier(integer_mod_ring m) /\
        ring_mul (integer_mod_ring m) x y = ring_1 (integer_mod_ring m)
        ==> (ring_div (integer_mod_ring m) x y IN hm <=> y IN hm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_mod_ring m`; `x:int`; `y:int`] RING_LINV_UNIQUE) THEN
  MP_TAC(ISPECL [`integer_mod_ring m`; `x:int`; `y:int`] RING_RINV_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `(!c. c IN hm ==> ring_inv (integer_mod_ring m) c IN hm) /\
    (!c e. c IN hm /\ e IN hm ==> ring_mul (integer_mod_ring m) c e IN hm)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hm subgroup_of unit_group(integer_mod_ring m)` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(x:int) IN hm` ASSUME_TAC THENL
     [MP_TAC(SPECL [`m:num`; `hm:int->bool`] MLSHP_BOREL_SQUARE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ring_unit] THEN EXISTS_TAC `y:int` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_THEN `ring_inv (integer_mod_ring m) x = y`
       (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    UNDISCH_THEN `ring_inv (integer_mod_ring m) y = x`
     (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);;

let MLSHP_BOREL_STABILIZER = prove
 (mk_imp(mlshp_borel_hyps,
   `{t | t IN cohcarrier_gamma_h N
              (group_carrier(unit_group(integer_mod_ring N))) /\
         (a:int^2^2->P->P)
           (ring_matrix_map (ring_of_int (integer_mod_ring m)) t) x0 = x0} =
    cohcarrier_gamma_h (N * m)
     {u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
          ring_of_int (integer_mod_ring m) u IN hm} /\
    {u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
         ring_of_int (integer_mod_ring m) u IN hm} subgroup_of
    unit_group(integer_mod_ring (N * m))`),
  STRIP_TAC THEN
  SUBGOAL_THEN `N * m = m * N` SUBST1_TAC THENL
   [MATCH_ACCEPT_TAC MULT_SYM; ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | u IN group_carrier(unit_group(integer_mod_ring (m * N))) /\
         ring_of_int (integer_mod_ring m) u IN hm} =
    cohcarrier_pre_h m N hm`
  SUBST1_TAC THENL
   [REWRITE_TAC[cohcarrier_pre_h; INTEGER_MOD_RING_OF_INT]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_PRE_H_SUBGROUP THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 (m * N) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP] THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; EXTENSION; IN_ELIM_THM] THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              IN_COHCARRIER_GAMMA_H_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  ASM_CASES_TAC `a1 * d1 - b1 * c1:int = &1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (ring_mat2 a1 b1 c1 d1:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_RED_IN_GL THEN
    ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_COMPONENT; RING_OF_INT_EQ_0;
              INTEGER_MOD_RING_CHAR] THEN
  REWRITE_TAC[cohcarrier_pre_h; IN_ELIM_THM; GSYM INT_OF_NUM_MUL;
              INT_REM_REM_MUL] THEN
  SUBGOAL_THEN
   `(&m * &N:int) divides c1 <=> &N divides c1 /\ &m divides c1`
  SUBST1_TAC THENL
   [UNDISCH_TAC `coprime(m:num,N)` THEN REWRITE_TAC[num_coprime] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(&N:int) divides c1` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(&m:int) divides c1` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `d1 rem (&m * &N) IN
    group_carrier(unit_group(integer_mod_ring (m * N)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(SPEC `m * N` COHCARRIER_GAMMA0_UNITS) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mat2 a1 b1 c1 d1:int^2^2` o CONJUNCT1) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 IN_CONGRUENCE_SUBGROUP_0_MAT2; RING_MAT2_COMPONENT;
                 INTEGER_MOD_RING_OF_INT; GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`(&N:int) divides c1`; `(&m:int) divides c1`; `coprime(m:num,N)`] THEN
    REWRITE_TAC[num_coprime] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT] THEN
  MATCH_MP_TAC MLSHP_BOREL_RATIO THEN ASM_REWRITE_TAC[RING_OF_INT] THEN
  SUBGOAL_THEN
   `ring_of_int (integer_mod_ring m) c1 = ring_0 (integer_mod_ring m)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR]; ALL_TAC] THEN
  UNDISCH_TAC `a1 * d1 - b1 * c1:int = &1` THEN
  DISCH_THEN(MP_TAC o AP_TERM `ring_of_int (integer_mod_ring m)`) THEN
  ASM_REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_1] THEN
  SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_OF_INT; RING_MUL]);;

(* The diamond of a unit class modulo M depends only on its class modulo a   *)
(* divisor m of M, when H contains the units that are 1 modulo m.            *)
let MLSHP_DIAMOND_CLASS = prove
 (`!r M m (H:int->bool) (V:B group) (e:R->B->B) d d0 f.
        ~(M = 0) /\ m divides M /\
        H subgroup_of unit_group(integer_mod_ring M) /\
        (!h. h IN group_carrier(unit_group(integer_mod_ring M)) /\
             ring_of_int (integer_mod_ring m) h = ring_1 (integer_mod_ring m)
             ==> h IN H) /\
        module r (V,e) /\
        d IN group_carrier(unit_group(integer_mod_ring M)) /\
        d0 IN group_carrier(unit_group(integer_mod_ring M)) /\
        ring_of_int (integer_mod_ring m) d0 =
        ring_of_int (integer_mod_ring m) d /\
        f IN group_carrier(FST(cohcarrier_h1 M H (V,e)))
        ==> cohcarrier_diamond M H d f = cohcarrier_diamond M H d0 f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring M)
     (ring_mul (integer_mod_ring M) (ring_inv (integer_mod_ring M) d0) d) /\
    ring_mul (integer_mod_ring M) d0
     (ring_mul (integer_mod_ring M) (ring_inv (integer_mod_ring M) d0) d) = d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring M`; `d0:int`] RING_MUL_RINV) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `d IN ring_carrier(integer_mod_ring M) /\
      d0 IN ring_carrier(integer_mod_ring M) /\
      ring_inv (integer_mod_ring M) d0 IN ring_carrier(integer_mod_ring M)`
    MP_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv (integer_mod_ring M) d0`,`di:int`) THEN GEN_TAC THEN
    STRIP_TAC THEN MLSHP_RING_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `h = ring_mul (integer_mod_ring M)
         (ring_inv (integer_mod_ring M) d0) d` THEN
  SUBGOAL_THEN
   `ring_of_int (integer_mod_ring m) h = ring_1 (integer_mod_ring m)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`M:num`; `M:num`; `m:num`]
      RING_HOMOMORPHISM_INTEGER_MOD_RINGS) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; ETA_AX] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`integer_mod_ring M`; `integer_mod_ring m`;
      `ring_of_int (integer_mod_ring m)`; `d0:int`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`d0:int`; `h:int`] o last o CONJUNCTS o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL
     [`integer_mod_ring m`; `ring_of_int (integer_mod_ring m) d`]
     RING_MUL_RINV) THEN
    SUBGOAL_THEN
     `ring_of_int (integer_mod_ring m) d IN ring_carrier(integer_mod_ring m) /\
      ring_of_int (integer_mod_ring m) h IN ring_carrier(integer_mod_ring m) /\
      ring_inv (integer_mod_ring m) (ring_of_int (integer_mod_ring m) d) IN
      ring_carrier(integer_mod_ring m)`
    MP_TAC THENL [SIMP_TAC[RING_OF_INT; RING_INV]; ALL_TAC] THEN
    SPEC_TAC(`ring_inv (integer_mod_ring m)
               (ring_of_int (integer_mod_ring m) d)`,`wi:int`) THEN
    SPEC_TAC(`ring_of_int (integer_mod_ring m) h`,`x:int`) THEN
    SPEC_TAC(`ring_of_int (integer_mod_ring m) d`,`w:int`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    POP_ASSUM MP_TAC THEN MLSHP_RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`; `e:R->B->B`;
    `d0:int`; `h:int`; `f:int^2^2->B`] COHCARRIER_DIAMOND_MUL) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `M:num`; `H:int->bool`; `V:B group`; `e:R->B->B`;
    `h:int`; `f:int^2^2->B`] COHCARRIER_DIAMOND_OF_MEM) THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

(* For a unit class d with d d l in hm modulo m: an element sg of Gamma_0(N) *)
(* INTER Gamma^0(l) whose reduction is diag(l,1) diag(w c,w), w = d mod m,   *)
(* c the inverse of d d l mod m: it moves x0 where diag(l,1) moves it, its   *)
(* lower left entry is divisible by m and its lower right entry is d mod m.  *)
let MLSHP_BOREL_SIGMA = prove
 (mk_imp(mk_conj(mlshp_borel_hyps,
     `~(l = 0) /\ coprime(l,m) /\
      ring_of_int (integer_mod_ring m) (d * d * &l) IN hm`),
   `?sg:int^2^2.
        sg IN cohcarrier_gamma_h N
                (group_carrier(unit_group(integer_mod_ring N))) /\
        sg IN cohcarrier_gamma0_upper l /\
        (a:int^2^2->P->P)
          (ring_matrix_map (ring_of_int (integer_mod_ring m)) sg) x0 =
        a (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)) x0 /\
        &m divides sg$2$1 /\
        ring_of_int (integer_mod_ring m) (sg$2$2) =
        ring_of_int (integer_mod_ring m) d`),
  REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!c. c IN hm ==> ring_unit (integer_mod_ring m) c) /\
    (!c. c IN hm ==> ring_inv (integer_mod_ring m) c IN hm)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `hm subgroup_of unit_group(integer_mod_ring m)` THEN
    REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `l:num`] MLSHAP_RING_OF_NUM_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_of_int (integer_mod_ring m) d IN ring_carrier(integer_mod_ring m) /\
    ring_of_num (integer_mod_ring m) l IN ring_carrier(integer_mod_ring m)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INT; RING_OF_NUM]; ALL_TAC] THEN
  ABBREV_TAC `w = ring_of_int (integer_mod_ring m) d` THEN
  ABBREV_TAC `u = ring_of_num (integer_mod_ring m) l` THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring m)
     (ring_mul (integer_mod_ring m) w (ring_mul (integer_mod_ring m) w u))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (integer_mod_ring m) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL_EQ; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (integer_mod_ring m)
     (ring_mul (integer_mod_ring m) w (ring_mul (integer_mod_ring m) w u))
    IN hm /\
    ring_inv (integer_mod_ring m)
     (ring_mul (integer_mod_ring m) w (ring_mul (integer_mod_ring m) w u))
    IN ring_carrier(integer_mod_ring m) /\
    ring_mul (integer_mod_ring m)
     (ring_mul (integer_mod_ring m) w (ring_mul (integer_mod_ring m) w u))
     (ring_inv (integer_mod_ring m)
       (ring_mul (integer_mod_ring m) w (ring_mul (integer_mod_ring m) w u)))
    = ring_1 (integer_mod_ring m) /\
    ring_inv (integer_mod_ring m) w IN ring_carrier(integer_mod_ring m) /\
    ring_mul (integer_mod_ring m) w (ring_inv (integer_mod_ring m) w) =
    ring_1 (integer_mod_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; RING_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `c = ring_inv (integer_mod_ring m)
         (ring_mul (integer_mod_ring m) w
           (ring_mul (integer_mod_ring m) w u))` THEN
  ABBREV_TAC `wi = ring_inv (integer_mod_ring m) w` THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_mul (integer_mod_ring m) w c)
              (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
              w IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    (a:int^2^2->P->P)
     (ring_mat2 (ring_mul (integer_mod_ring m) w c)
                (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
                w) x0 = x0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_MUL; RING_0; RING_MUL_LZERO; RING_SUB_RZERO;
                   RING_UNIT_MUL];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT; ring_div] THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring m) (ring_mul (integer_mod_ring m) w c) wi =
      c`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_mul (integer_mod_ring m) w wi = ring_1 (integer_mod_ring m)` THEN
      MLSHP_RING_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`; `m:num`;
    `l:num`;
    `ring_mat2 (ring_mul (integer_mod_ring m) u
                 (ring_mul (integer_mod_ring m) w c))
               (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
               w:int^2^2`] MLSHP_SL_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; COPRIME_RMUL;
                    IN_SPECIAL_LINEAR_GROUP_MAT2] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[COPRIME_SYM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_0] THEN
    UNDISCH_TAC
     `ring_mul (integer_mod_ring m)
       (ring_mul (integer_mod_ring m) w (ring_mul (integer_mod_ring m) w u))
       c = ring_1 (integer_mod_ring m)` THEN
    MLSHP_RING_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:int^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `sg:int^2^2` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mat2 (ring_mul (integer_mod_ring m) u
                  (ring_mul (integer_mod_ring m) w c))
                (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
                w:int^2^2 =
      group_mul (general_linear_group (integer_mod_ring m))
       (cuspidal_diag_elem m u)
       (ring_mat2 (ring_mul (integer_mod_ring m) w c)
                  (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
                  w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; cuspidal_diag_elem] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_ADD_LZERO; RING_MUL_LID; RING_MUL; RING_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cuspidal_diag_elem m u IN
      group_carrier(general_linear_group (integer_mod_ring m))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_action (general_linear_group (integer_mod_ring m))
                   (xs:P->bool) (a:int^2^2->P->P)` THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM MLSHAP_RED_21] THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    UNDISCH_TAC
     `ring_matrix_map (ring_of_int (integer_mod_ring m)) (sg:int^2^2) =
      ring_mat2 (ring_mul (integer_mod_ring m) u
                  (ring_mul (integer_mod_ring m) w c))
                (ring_0 (integer_mod_ring m)) (ring_0 (integer_mod_ring m))
                w` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\M:int^2^2. M$2$2`) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2; ARITH]]);;

(* conj_upper l of a conjugate, inside Gamma_H(N) INTER Gamma^0(l).          *)
let MLSHP_CONJ_UPPER_CONJ = prove
 (`!N (H:int->bool) l (sg:int^2^2) te.
        ~(l = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        sg IN cohcarrier_gamma_h N H /\ sg IN cohcarrier_gamma0_upper l /\
        te IN cohcarrier_gamma_h N H /\ te IN cohcarrier_gamma0_upper l
        ==> cohcarrier_conj_upper l
             (group_mul (special_linear_group integer_ring) sg
               (group_mul (special_linear_group integer_ring) te
                 (group_inv (special_linear_group integer_ring) sg))) =
            group_mul (special_linear_group integer_ring)
             (cohcarrier_conj_upper l sg)
             (group_mul (special_linear_group integer_ring)
               (cohcarrier_conj_upper l te)
               (group_inv (special_linear_group integer_ring)
                 (cohcarrier_conj_upper l sg)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  SUBGOAL_THEN
   `(cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper l)
    subgroup_of special_linear_group integer_ring`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`; `l:num`]
    COHCARRIER_CONJ_UPPER_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[group_homomorphism] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of] o
    check (fun th -> is_binary "INTER" (lhand(concl th)))) THEN
  SUBGOAL_THEN
   `(sg:int^2^2) IN cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l /\
    (te:int^2^2) IN cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The entries of tau = conj_upper l sg for sg in Gamma_0(N) INTER           *)
(* Gamma^0(l) with lower left entry divisible by m (m prime to N).           *)
let MLSHP_TAU_FACTS = prove
 (`!N m l (sg:int^2^2).
        ~(l = 0) /\ coprime(m,N) /\
        sg IN congruence_subgroup_0 N /\ sg IN cohcarrier_gamma0_upper l /\
        &m divides sg$2$1
        ==> cohcarrier_conj_upper l sg IN congruence_subgroup_0 (N * m) /\
            &(l * N * m) divides (cohcarrier_conj_upper l sg)$2$1 /\
            (cohcarrier_conj_upper l sg)$2$2 = sg$2$2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `sg:int^2^2`] MLSHP_CONJ_UPPER_IN_SL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
  REWRITE_TAC[cohcarrier_conj_upper; RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  UNDISCH_TAC `(sg:int^2^2) IN congruence_subgroup_0 N` THEN
  REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `(&m:int) divides (sg:int^2^2)$2$1` THEN
  UNDISCH_TAC `coprime(m:num,N)` THEN REWRITE_TAC[num_coprime] THEN
  CONV_TAC INTEGER_RULE);;

(* Shapiro's lemma for a transitive set whose base point has the stabilizer  *)
(* B_H, WITH ITS MAP: an injective homomorphism ps of H^1(Gamma_0(N), k[xs]) *)
(* into Hom(Gamma_hn(N m), k) (it is an isomorphism), ps [f] = f(.)(x0), and *)
(* ps (T_l x) = <d> T_l (ps x) for every l <> 0 prime to m (the primes of N  *)
(* included) and every unit class d modulo N m with d d l in hm modulo m.    *)
let MLSHAP_COEFF_SHAPIRO_BOREL_H = prove
 (`!N m (hm:int->bool) (hn:int->bool) (xs:P->bool) a x0 (k:A ring).
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
     hm subgroup_of unit_group(integer_mod_ring m) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring m))
          ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                    c IN hm /\
                    u = ring_mul (integer_mod_ring m)
                          (ring_mul (integer_mod_ring m) w w) c) /\
     hn = {u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
               ring_of_int (integer_mod_ring m) u IN hm} /\
     FINITE xs /\
     group_action (general_linear_group (integer_mod_ring m)) xs a /\
     x0 IN xs /\
     (!x. x IN xs
          ==> ?s. s IN group_carrier
                        (general_linear_group (integer_mod_ring m)) /\
                  a s x0 = x) /\
     (!s. s IN group_carrier(general_linear_group (integer_mod_ring m))
          ==> (a s x0 = x0 <=>
               s$2$1 = ring_0 (integer_mod_ring m) /\
               ring_div (integer_mod_ring m) (s$1$1) (s$2$2) IN hm))
     ==> ?ps. module_homomorphism k
               (ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N)))
                  m (product_module xs (\x:P. ring_module k))
                  (mgs_fun_act m a xs),
                cohcarrier_h1 (N * m) hn (ring_module k)) ps /\
              (!x. x IN group_carrier(FST(ml_h1_coeff N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         m (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs))) /\
                   ps x = group_id(FST(cohcarrier_h1 (N * m) hn
                                         (ring_module k)))
                   ==> x = group_id(FST(ml_h1_coeff N
                         (group_carrier(unit_group(integer_mod_ring N)))
                         m (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs)))) /\
              (!f. f IN crossed_homomorphisms
                          (subgroup_generated
                             (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N
                               (group_carrier(unit_group
                                 (integer_mod_ring N)))))
                          (product_module xs (\x:P. ring_module k))
                          (ml_red_act m (mgs_fun_act m a xs))
                   ==> ps (hcoh_h1pi
                            (subgroup_generated
                               (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N
                                 (group_carrier(unit_group
                                   (integer_mod_ring N)))))
                            (product_module xs (\x:P. ring_module k))
                            (ml_red_act m (mgs_fun_act m a xs)) f) =
                       RESTRICTION (cohcarrier_gamma_h (N * m) hn)
                                   (\y. f y x0)) /\
              (!l d x. ~(l = 0) /\ coprime(l,m) /\
                       d IN group_carrier
                              (unit_group(integer_mod_ring (N * m))) /\
                       ring_of_int (integer_mod_ring m) (d * d * &l) IN hm /\
                       x IN group_carrier(FST(ml_h1_coeff N
                            (group_carrier(unit_group(integer_mod_ring N)))
                            m (product_module xs (\x:P. ring_module k))
                            (mgs_fun_act m a xs)))
                       ==> ps (ml_hecke_coeff N
                                (group_carrier(unit_group
                                  (integer_mod_ring N)))
                                m (product_module xs (\x:P. ring_module k))
                                (mgs_fun_act m a xs) l x) =
                           cohcarrier_diamond (N * m) hn d
                             (cohcarrier_hecke_t (N * m) hn l
                                (ring_module k) (ps x)))`,
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and hn_t = `{u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
                   ring_of_int (integer_mod_ring m) u IN (hm:int->bool)}`
  and ph0_t = `ph0:((int^2^2->P->A)->bool)->int^2^2->A`
  and x_t = `x:(int^2^2->P->A)->bool` in
  let ins = vsubst [hn_t,`hn:int->bool`] in
  let iso_t = ins
   `module_isomorphism k
     (hcoh_h1_space
       (subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h N
           (group_carrier(unit_group(integer_mod_ring N)))))
       (product_module (xs:P->bool) (\x:P. ring_module (k:A ring)))
       (ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)),
      cohcarrier_h1 (N * m) hn (ring_module k))
     (ph0:((int^2^2->P->A)->bool)->int^2^2->A)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC MLSHP_BOREL_SL_TRANSITIVE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC MLSHP_BOREL_STABILIZER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "stab") ASSUME_TAC) THEN
  SUBGOAL_THEN `~(N * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `x0:P`; `k:A ring`] MLSHP_GSET_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  USE_THEN "stab" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN ph0_t (CONJUNCTS_THEN2 (LABEL_TAC "iso0")
     (CONJUNCTS_THEN2 (LABEL_TAC "phf") (LABEL_TAC "hk")))))) THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN iso_t ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_h1] THEN USE_THEN "iso0" ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "phin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  EXISTS_TAC ph0_t THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM
      (MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM (ASSUME iso_t))) THEN
    REWRITE_TAC[GROUP_MONOMORPHISM_ALT] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
    X_GEN_TAC `f:int^2^2->P->A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gg:int^2^2` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [USE_THEN "phf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`N * m`; hn_t; `ring_module (k:A ring)`]
        MLSHAP_H1_EXTENSIONAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "phin" MATCH_MP_TAC THEN
      MATCH_MP_TAC MLSHAP_H1PI_IN THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `d:int`; x_t] THEN STRIP_TAC THEN
  MP_TAC MLSHP_BOREL_SIGMA THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:int^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`; `sg:int^2^2`] MLSHP_TAU_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP]; ALL_TAC] THEN
  ABBREV_TAC `tu = cohcarrier_conj_upper l sg` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `congruence_subgroup_0 (N * m) subgroup_of
    special_linear_group integer_ring`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COHCARRIER_GAMMA_H_TOP] THEN
    MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x IN
         group_carrier
          (FST(cohcarrier_h1 (N * m) hn (ring_module (k:A ring))))`)
  ASSUME_TAC THENL
   [USE_THEN "phin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; hn_t; `l:num`; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`;
    `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x`]
   COHCARRIER_HECKE_T_IN_H1) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_RING_MODULE]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; `m:num`; hn_t; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`; `d:int`;
    `ring_of_int (integer_mod_ring (N * m)) ((tu:int^2^2)$2$2)`;
    ins `cohcarrier_hecke_t (N * m) hn l (ring_module (k:A ring))
          ((ph0:((int^2^2->P->A)->bool)->int^2^2->A) x)`]
   MLSHP_DIAMOND_CLASS) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN REPEAT CONJ_TAC THENL
     [CONV_TAC NUMBER_RULE;
      X_GEN_TAC `h:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`unit_group(integer_mod_ring m)`; `hm:int->bool`]
        IN_SUBGROUP_ID) THEN
      ASM_REWRITE_TAC[UNIT_GROUP];
      MP_TAC(SPEC `N * m` COHCARRIER_GAMMA0_UNITS) THEN
      REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `tu:int^2^2` o CONJUNCT1) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT; GSYM INT_OF_NUM_MUL;
                      INT_REM_REM_MUL] THEN
      UNDISCH_TAC
       `ring_of_int (integer_mod_ring m) ((sg:int^2^2)$2$2) =
        ring_of_int (integer_mod_ring m) d` THEN
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; hn_t; `FST(ring_module (k:A ring))`;
    `SND(ring_module (k:A ring))`;
    `ring_of_int (integer_mod_ring (N * m)) ((tu:int^2^2)$2$2)`;
    `tu:int^2^2`;
    ins `cohcarrier_hecke_t (N * m) hn l (ring_module (k:A ring))
          ((ph0:((int^2^2->P->A)->bool)->int^2^2->A) x)`]
   COHCARRIER_DIAMOND_EQ_RAW) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N * m`; hn_t; `l:num`; `tu:int^2^2`;
    `FST(ring_module (k:A ring))`; `SND(ring_module (k:A ring))`;
    `(ph0:((int^2^2->P->A)->bool)->int^2^2->A) x`]
   COHCARRIER_HECKE_T_DIAMOND_RAW_COMM) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_RING_MODULE]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "hk" (MP_TAC o SPECL
   [`l:num`; x_t; `sg:int^2^2`;
    `group_id(special_linear_group integer_ring):int^2^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gg:int^2^2` THEN
  ASM_CASES_TAC (ins `(gg:int^2^2) IN cohcarrier_gamma_h (N * m) hn`) THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS `ARB:A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`N * m`; hn_t; `ring_module (k:A ring)`]
        MLSHAP_H1_EXTENSIONAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "phin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]]] THEN
  USE_THEN "hk" (MP_TAC o SPECL
   [`l:num`; x_t; `sg:int^2^2`; `gg:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
              MLSHAP_TRANSFER_ELEMENT_SUBGROUP] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `xc:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (ins `group_transfer_element (special_linear_group integer_ring) gg xc IN
         cohcarrier_gamma_h (N * m) hn INTER cohcarrier_gamma0_upper l`)
  MP_TAC THENL
   [MATCH_MP_TAC MLSHAP_TRANSFER_ELEMENT_IN THEN
    EXISTS_TAC (ins `cohcarrier_gamma_h (N * m) hn`) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                 INTER_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `te = group_transfer_element (special_linear_group integer_ring)
           gg (xc:int^2^2->bool)` THEN
  REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N * m`; hn_t; `l:num`; `te:int^2^2`]
    COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[cohcarrier_diamond_raw; RESTRICTION] THEN AP_TERM_TAC THEN
  EXPAND_TAC "tu" THEN MATCH_MP_TAC MLSHP_CONJ_UPPER_CONJ THEN
  EXISTS_TAC `N:num` THEN EXISTS_TAC topn_t THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 6. THE PRODUCT OF THE PROJECTIVE LINES modulo the primes of a finite set  *)
(* sq (the projective line over Z/m, m the product of the primes): Shapiro's *)
(* lemma in the form of systems of eigenvalues.                              *)
(* ========================================================================= *)

(* Finite sets of primes (the product is not 0, every prime of the set       *)
(* divides it, an integer divisible by all the primes is divisible by the    *)
(* product, the Chinese remainder theorem for integers), the reduction       *)
(* modulo q of the reduction modulo a multiple m of q, and the action of a   *)
(* group on a product of sets on which it acts: MGSP_NPRODUCT_PRIMES,        *)
(* MGSP_NPRODUCT_DIVIDES, MGSP_CRT_PRIMES, MGSP_RED_RED, MGSP_PRODUCT_ACTION *)
(* of FLT/mg_s_phi.ml.                                                       *)

(* GL2(Z/m) acts on the pairs of lines modulo a divisor q of m, through the  *)


(* The determinant of an element of SL2(Z) in its entries.                   *)
let MLSHP_SL2_DET = prove
 (`!s:int^2^2. s IN group_carrier(special_linear_group integer_ring)
               ==> s$1$1 * s$2$2 - s$1$2 * s$2$1 = &1`,
  REWRITE_TAC[FORALL_RING_MAT2; IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2;
              RING_MAT2_COMPONENT]);;

(* A family of elements of SL2(Z), one for each prime of a finite set, is    *)
(* congruent, prime by prime, to one element of SL2(Z).                      *)
let MLSHP_SL2_CRT = prove
 (`!sq (sf:num->int^2^2).
        FINITE sq /\ (!r. r IN sq ==> prime r) /\
        (!r. r IN sq
             ==> sf r IN group_carrier(special_linear_group integer_ring))
        ==> ?st. st IN group_carrier(special_linear_group integer_ring) /\
                 !r. r IN sq
                     ==> ring_matrix_map (ring_of_int (integer_mod_ring r))
                           st =
                         (ring_matrix_map (ring_of_int (integer_mod_ring r))
                            (sf r):int^2^2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "sf"))) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$1$1`]
    MGSP_CRT_PRIMES) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$1$2`]
    MGSP_CRT_PRIMES) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$2$1`]
    MGSP_CRT_PRIMES) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `\r:num. ((sf:num->int^2^2) r)$2$2`]
    MGSP_CRT_PRIMES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:int` (LABEL_TAC "d1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:int` (LABEL_TAC "c1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:int` (LABEL_TAC "b1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:int` (LABEL_TAC "a1")) THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dm")) THEN
  SUBGOAL_THEN `(a1 * d1 - b1 * c1 == &1) (mod (&m:int))` MP_TAC THENL
   [REWRITE_TAC[INTEGER_RULE
     `(x:int == y) (mod n) <=> n divides (x - y)`] THEN
    MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `r:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MLSHP_SL2_DET) THEN
    REMOVE_THEN "a1" (MP_TAC o SPEC `r:num`) THEN
    REMOVE_THEN "b1" (MP_TAC o SPEC `r:num`) THEN
    REMOVE_THEN "c1" (MP_TAC o SPEC `r:num`) THEN
    REMOVE_THEN "d1" (MP_TAC o SPEC `r:num`) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$1$1`,`a0:int`) THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$1$2`,`b0:int`) THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$2$1`,`c0:int`) THEN
    SPEC_TAC(`((sf:num->int^2^2) r)$2$2`,`d0:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DET2_LIFT) THEN
  DISCH_THEN(X_CHOOSE_THEN `a3:int` (X_CHOOSE_THEN `b3:int`
   (X_CHOOSE_THEN `c3:int` (X_CHOOSE_THEN `d3:int`
     (CONJUNCTS_THEN2 (LABEL_TAC "a3") (CONJUNCTS_THEN2 (LABEL_TAC "b3")
       (CONJUNCTS_THEN2 (LABEL_TAC "c3") (CONJUNCTS_THEN2 (LABEL_TAC "d3")
         ASSUME_TAC)))))))) THEN
  EXISTS_TAC `ring_mat2 a3 b3 c3 d3:int^2^2` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_SPECIAL_LINEAR_GROUP_INTEGER_MAT2]; ALL_TAC] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ; INTEGER_MOD_RING_OF_INT;
              INT_REM_EQ] THEN
  SUBGOAL_THEN `(&r:int) divides &m` MP_TAC THENL
   [REWRITE_TAC[GSYM num_divides] THEN USE_THEN "dm" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "a1" (MP_TAC o SPEC `r:num`) THEN
  REMOVE_THEN "b1" (MP_TAC o SPEC `r:num`) THEN
  REMOVE_THEN "c1" (MP_TAC o SPEC `r:num`) THEN
  REMOVE_THEN "d1" (MP_TAC o SPEC `r:num`) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "a3" MP_TAC THEN USE_THEN "b3" MP_TAC THEN
  USE_THEN "c3" MP_TAC THEN USE_THEN "d3" MP_TAC THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$1$1`,`a0:int`) THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$1$2`,`b0:int`) THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$2$1`,`c0:int`) THEN
  SPEC_TAC(`((sf:num->int^2^2) r)$2$2`,`d0:int`) THEN
  CONV_TAC INTEGER_RULE);;


(* diag(u,1), u a unit modulo a prime q, fixes the line of the first basis   *)
(* vector (from MLSHAP_DIAG_FIX_LINE1, which has it for the inverse).        *)
let MLSHP_DIAG_LINE1 = prove
 (`!q u. prime q /\ ring_unit (integer_mod_ring q) u
         ==> IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                     (cuspidal_diag_elem q u))
                   {v:int^2 | ring_vector (integer_mod_ring q) v /\
                              v$2 = ring_0 (integer_mod_ring q)} =
             {v:int^2 | ring_vector (integer_mod_ring q) v /\
                        v$2 = ring_0 (integer_mod_ring q)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `kb:bool ring`; `u:int`;
    `\L:int^2->bool.
        L = {v:int^2 | ring_vector (integer_mod_ring q) v /\
                       v$2 = ring_0 (integer_mod_ring q)}`]
   MLSHAP_DIAG_FIX_LINE1) THEN
  ASM_SIMP_TAC[cuspidal_ind; RESTRICTION; MLSHAP_LINE1_IN] THEN
  REWRITE_TAC[MLSHAP_GL_INV] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cuspidal_diag_elem q u IN
    group_carrier(general_linear_group (integer_mod_ring q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `cuspidal_diag_elem q u`;
    `group_inv (general_linear_group (integer_mod_ring q))
               (cuspidal_diag_elem q u)`;
    `{v:int^2 | ring_vector (integer_mod_ring q) v /\
                v$2 = ring_0 (integer_mod_ring q)}`]
   MLSHAP_PROJLINE_ACT_COMPOSE) THEN
  ASM_SIMP_TAC[GROUP_INV; MLSHAP_LINE1_IN; GROUP_MUL_RINV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ACCEPT_TAC));;

(* The facts of the product of the lines: sq a finite set of primes that do  *)
(* not divide N, m their product, the base point the family of the lines of  *)
(* the first basis vector.                                                   *)
let mlshp_lines_hyps =
 `FINITE (sq:num->bool) /\ (!q. q IN sq ==> prime q /\ ~(q divides N))`;;

let mlshp_lines_ins =
  vsubst
   [`RESTRICTION sq
      (\q. {v:int^2 | ring_vector (integer_mod_ring q) v /\
                      v$2 = ring_0 (integer_mod_ring q)})`,
    `x0:num->int^2->bool`;
    `nproduct sq (\r:num. r)`,`m:num`];;

let MLSHP_LINES_ARITH = prove
 (mk_imp(mlshp_lines_hyps,mlshp_lines_ins
   `~(m = 0) /\ coprime(m,N) /\ (!q. q IN sq ==> q divides m) /\
    (!q. q IN sq ==> prime q)`),
  STRIP_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ]);;

let MLSHP_LINES_ACTION = prove
 (mk_imp(mlshp_lines_hyps,mlshp_lines_ins
   `group_action (general_linear_group (integer_mod_ring m))
      (mgs_lines sq) (mgs_lines_act sq) /\
    x0 IN mgs_lines sq`),
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP MLSHP_LINES_ARITH th)) THEN
  REWRITE_TAC[mgs_lines; mgs_lines_act; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_SIMP_TAC[MLSHAP_LINE1_IN] THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring (nproduct sq (\r:num. r)))
     :(int^2^2)group`;
    `sq:num->bool`; `\q:num. cuspidal_projline q`;
    `\(q:num) (s:int^2^2) (L:int^2->bool).
        IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                (ring_matrix_map (ring_of_int (integer_mod_ring q)) s)) L`]
   MGSP_PRODUCT_ACTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `integer_mod_ring q`;
    `general_linear_group (integer_mod_ring (nproduct sq (\r:num. r)))
     :(int^2^2)group`;
    `ring_matrix_map (ring_of_int (integer_mod_ring q)):int^2^2->int^2^2`]
   MLSHAP_PROJLINE_GROUP_ACTION) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                 INTEGER_MOD_RING_CHAR];
    SIMP_TAC[]]);;

let MLSHP_LINES_DIAG_FIX = prove
 (mk_imp(mlshp_lines_hyps,mlshp_lines_ins
   `!l. coprime(l,m)
        ==> mgs_lines_act sq
              (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))
              x0 = x0`),
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP MLSHP_LINES_ARITH th)) THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  REWRITE_TAC[mgs_lines_act; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  REWRITE_TAC[GSYM MLSHAP_DIAG_ELEM_RED] THEN
  ASM_SIMP_TAC[MGSP_RED_RED] THEN REWRITE_TAC[MLSHAP_DIAG_ELEM_RED] THEN
  MATCH_MP_TAC MLSHP_DIAG_LINE1 THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN
  UNDISCH_TAC `coprime(l,nproduct sq (\r:num. r))` THEN
  SUBGOAL_THEN `q divides nproduct sq (\r:num. r)` MP_TAC THENL
   [ASM_SIMP_TAC[]; CONV_TAC NUMBER_RULE]);;

let MLSHP_LINES_TRANSITIVE = prove
 (mk_imp(mlshp_lines_hyps,mlshp_lines_ins
   `!y. y IN mgs_lines sq
        ==> ?s. s IN group_carrier
                      (special_linear_group (integer_mod_ring m)) /\
                mgs_lines_act sq s x0 = y`),
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP MLSHP_LINES_ARITH th)) THEN
  X_GEN_TAC `y:num->int^2->bool` THEN
  REWRITE_TAC[mgs_lines; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!q. q IN sq
        ==> ?t:int^2^2.
              t IN group_carrier(special_linear_group integer_ring) /\
              IMAGE (ring_matrix_vector_mul (integer_mod_ring q)
                      (ring_matrix_map (ring_of_int (integer_mod_ring q)) t))
                    {v:int^2 | ring_vector (integer_mod_ring q) v /\
                               v$2 = ring_0 (integer_mod_ring q)} =
              (y:num->int^2->bool) q`
  MP_TAC THENL
   [X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`1`; `group_carrier(unit_group(integer_mod_ring 1))`;
                  `q:num`; `1`] MLSHAP_GAMMA_UPPER_TRANSITIVE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CARRIER_SUBGROUP_OF; DIVIDES_ONE; ARITH_EQ] THEN
      ASM_MESON_TAC[PRIME_1];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `(y:num->int^2->bool) q`) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:int^2^2` THEN
    REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `tf:num->int^2^2` (LABEL_TAC "tf")) THEN
  MP_TAC(ISPECL [`sq:num->bool`; `tf:num->int^2^2`] MLSHP_SL2_CRT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_matrix_map
      (ring_of_int (integer_mod_ring (nproduct sq (\r:num. r))))
      (t:int^2^2):int^2^2` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `nproduct sq (\r:num. r)`
      GROUP_EPIMORPHISM_SPECIAL_LINEAR_GROUP_INTEGER_MOD) THEN
    REWRITE_TAC[group_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mgs_lines_act; RESTRICTION_UNIQUE] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; MGSP_RED_RED]);;

let MLSHP_LINES_STABILIZER = prove
 (mk_imp(mlshp_lines_hyps,mlshp_lines_ins
   `{t | t IN cohcarrier_gamma_h N
              (group_carrier(unit_group(integer_mod_ring N))) /\
         mgs_lines_act sq
           (ring_matrix_map (ring_of_int (integer_mod_ring m)) t) x0 = x0} =
    cohcarrier_gamma_h (N * m)
      (group_carrier(unit_group(integer_mod_ring (N * m))))`),
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP MLSHP_LINES_ARITH th)) THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; EXTENSION; IN_ELIM_THM;
              congruence_subgroup_0] THEN
  X_GEN_TAC `t:int^2^2` THEN
  ASM_CASES_TAC
   `(t:int^2^2) IN group_carrier(special_linear_group integer_ring)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mlshp_lines_ins
     `mgs_lines_act sq
        (ring_matrix_map (ring_of_int (integer_mod_ring m)) (t:int^2^2))
        x0 = x0 <=>
      &m divides (t:int^2^2)$2$1`)
  SUBST1_TAC THENL
   [REWRITE_TAC[mgs_lines_act; RESTRICTION_EXTENSION] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN
      ASM_SIMP_TAC[RESTRICTION; MGSP_RED_RED; MLSHAP_LINE1_FIX_EQ];
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; MGSP_RED_RED; MLSHAP_LINE1_FIX_EQ] THEN
      SUBGOAL_THEN `(&q:int) divides &(nproduct sq (\r:num. r))` MP_TAC THENL
       [REWRITE_TAC[GSYM num_divides] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `&(nproduct sq (\r:num. r)) divides (t:int^2^2)$2$1` THEN
      CONV_TAC INTEGER_RULE];
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `coprime(nproduct sq (\r:num. r),N)` THEN
    REWRITE_TAC[num_coprime] THEN CONV_TAC INTEGER_RULE]);;

(* Shapiro's lemma for the product of the projective lines, in the form of   *)
(* systems of eigenvalues: a system occurs in H^1(Gamma_0(N), k[the product  *)
(* of the lines modulo the primes of sq]) iff it occurs in                   *)
(* Hom(Gamma_0(N m), k), m the product of sq (the empty set sq is allowed:   *)
(* m = 1 and one point).                                                     *)
let MLSHAP_COEFF_SHAPIRO_LINES_TOP = prove
 (`!N sq (k:A ring) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ FINITE sq /\ (!q. q IN sq ==> prime q /\ ~(q divides N)) /\
     field k /\ (!l. prime l ==> th(INL l) IN ring_carrier k)
     ==> (ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N)))
            (nproduct sq (\r. r))
            (product_module (mgs_lines sq)
                            (\y:num->int^2->bool. ring_module k))
            (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq)
                         (mgs_lines sq)) sp th <=>
          ml_h1_eigen (N * nproduct sq (\r. r))
            (group_carrier(unit_group
              (integer_mod_ring (N * nproduct sq (\r. r))))) k sp th)`,
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and ph0_t = `ph0:((int^2^2->(num->int^2->bool)->A)->bool)->int^2^2->A`
  and x_t = `x:(int^2^2->(num->int^2->bool)->A)->bool`
  and id_t = `group_id(special_linear_group integer_ring):int^2^2` in
  let ins = mlshp_lines_ins o vsubst
   [`cohcarrier_gamma_h (N * m)
      (group_carrier(unit_group(integer_mod_ring (N * m))))`,
    `st:int^2^2->bool`;
    `ml_h1_coeff N (group_carrier(unit_group(integer_mod_ring N))) m
      (product_module (mgs_lines sq)
        (\y:num->int^2->bool. ring_module (k:A ring)))
      (mgs_fun_act m (mgs_lines_act sq) (mgs_lines sq))`,
    `hh:((int^2^2->(num->int^2->bool)->A)->bool)group#
        (A->((int^2^2->(num->int^2->bool)->A)->bool)
          ->((int^2^2->(num->int^2->bool)->A)->bool))`] in
  let iso_t = ins
   `module_isomorphism (k:A ring)
     (hh:((int^2^2->(num->int^2->bool)->A)->bool)group#
         (A->((int^2^2->(num->int^2->bool)->A)->bool)
           ->((int^2^2->(num->int^2->bool)->A)->bool)),
      cohcarrier_h1 (N * m)
        (group_carrier(unit_group(integer_mod_ring (N * m))))
        (ring_module k))
     (ph0:((int^2^2->(num->int^2->bool)->A)->bool)->int^2^2->A)` in
  let use_hk gg =
    USE_THEN "hk" (MP_TAC o SPECL [`l:num`; x_t; id_t; gg]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[IN_SUBGROUP_ID; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                   COHCARRIER_GAMMA_H_SUBGROUP; CARRIER_SUBGROUP_OF];
      ALL_TAC] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC MLSHP_LINES_ARITH THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC MLSHP_LINES_ACTION THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC MLSHP_LINES_TRANSITIVE THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC MLSHP_LINES_STABILIZER THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "stab")] THEN
  MP_TAC MLSHP_LINES_DIAG_FIX THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dfix")] THEN
  MP_TAC(ISPECL
   [`N:num`; topn_t; `nproduct sq (\r:num. r)`; `mgs_lines sq`;
    `mgs_lines_act sq`;
    mlshp_lines_ins `x0:num->int^2->bool`; `k:A ring`]
   MLSHP_GSET_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  USE_THEN "stab" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN ph0_t (CONJUNCTS_THEN2 (LABEL_TAC "iso0")
     (CONJUNCTS_THEN2 (LABEL_TAC "phf") (LABEL_TAC "hk")))))) THEN
  SUBGOAL_THEN iso_t ASSUME_TAC THENL
   [REWRITE_TAC[cohcarrier_h1] THEN USE_THEN "iso0" ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "phin" o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[ml_coeff_eigen; ml_h1_eigen] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    ins `hh:((int^2^2->(num->int^2->bool)->A)->bool)group#
            (A->((int^2^2->(num->int^2->bool)->A)->bool)
              ->((int^2^2->(num->int^2->bool)->A)->bool))`;
    mlshp_lines_ins
     `cohcarrier_h1 (N * m)
        (group_carrier(unit_group(integer_mod_ring (N * m))))
        (ring_module (k:A ring))`;
    ph0_t;
    mlshp_lines_ins
     `\l. prime l /\ ~(l IN (sp:num->bool)) /\ ~(l divides N * m)`;
    mlshp_lines_ins
     `ml_hecke_coeff N (group_carrier(unit_group(integer_mod_ring N))) m
        (product_module (mgs_lines sq)
          (\y:num->int^2->bool. ring_module (k:A ring)))
        (mgs_fun_act m (mgs_lines_act sq) (mgs_lines sq))`;
    mlshp_lines_ins
     `\l. cohcarrier_hecke_t (N * m)
            (group_carrier(unit_group(integer_mod_ring (N * m))))
            l (ring_module (k:A ring))`;
    `\l:num. (th:num+int->A) (INL l)`] MLSHAP_EIGEN_TRANSPORT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ml_h1_coeff] THEN MATCH_MP_TAC MLSHAP_MODULE_H1_SPACE THEN
    MP_TAC(ISPECL
     [`N:num`; topn_t; `nproduct sq (\r:num. r)`; `mgs_lines sq`;
      `mgs_lines_act sq`; `k:A ring`] MLSHP_GSET_FACTS) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; x_t] THEN STRIP_TAC THEN
  SUBGOAL_THEN (mlshp_lines_ins `~(l = 0) /\ coprime(l,m)`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_SMT_TAC[DIVIDES_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mlshp_lines_ins
     `mgs_lines_act sq
       (ring_matrix_map (ring_of_int (integer_mod_ring m))
         (group_id(special_linear_group integer_ring):int^2^2)) x0 = x0`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`nproduct sq (\r:num. r)`;
      `group_carrier(special_linear_group integer_ring:(int^2^2)group)`]
     MLSHAP_RED_HOMOMORPHISM) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID) THEN
    UNDISCH_TAC
     (mlshp_lines_ins
       `group_action (general_linear_group (integer_mod_ring m))
          (mgs_lines sq) (mgs_lines_act sq)`) THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [use_hk id_t THEN SIMP_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `gg:int^2^2` THEN
  ASM_CASES_TAC (ins `(gg:int^2^2) IN (st:int^2^2->bool)`) THENL
   [ALL_TAC;
    TRANS_TAC EQ_TRANS `ARB:A` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [mlshp_lines_ins `N * m`;
        mlshp_lines_ins
         `group_carrier(unit_group(integer_mod_ring (N * m)))`;
        `ring_module (k:A ring)`] MLSHAP_H1_EXTENSIONAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "phin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[cohcarrier_hecke_t; RESTRICTION]]] THEN
  use_hk `gg:int^2^2` THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`special_linear_group integer_ring:(int^2^2)group`;
    `FST(ring_module (k:A ring))`; ins `st:int^2^2->bool`;
    ins `(st:int^2^2->bool) INTER cohcarrier_gamma0_upper l`;
    `(ph0:((int^2^2->(num->int^2->bool)->A)->bool)->int^2^2->A) x`;
    `cohcarrier_conj_upper l`; `gg:int^2^2`] MLSHP_SUM_ID_CONJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_INTER; COHCARRIER_GAMMA0_UPPER_SUBGROUP;
                 INTER_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY] THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
              MLSHAP_TRANSFER_ELEMENT_SUBGROUP]);;

the_interface := ml_aut_shapiro_prod_saved_interface;;
type_invention_error := ml_aut_shapiro_prod_saved_tie;;
