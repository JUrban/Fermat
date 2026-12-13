(* ========================================================================= *)
(* Modularity lifting, the automorphic side: A TWISTED SYSTEM OVER A         *)
(* DISCRETE VALUATION RING AT THE LEVEL GROUP OF A SUBGROUP OF p-POWER INDEX *)
(* OCCURS, MODULO THE MAXIMAL IDEAL, AT Gamma_0.                             *)
(*                                                                           *)
(* Let m be prime to N, hm a subgroup of the units modulo m such that every  *)
(* unit is a square times an element of hm and has a p-power iterate in hm   *)
(* (the units modulo hm are a p-group), hn the units modulo N m whose        *)
(* reduction modulo m lies in hm, ro a discrete valuation ring with residue  *)
(* map pl onto a field k in which p = 0.                                     *)
(*                                                                           *)
(*   ML_TWISTED_LOWER   a nonzero class zeta of Hom(Gamma_hn(N m), ro) with  *)
(*        <d> T_l zeta = cl l zeta for the primes l outside sp and the unit  *)
(*        classes d with d d l in hm gives a nonzero class of                *)
(*        Hom(Gamma_0(N m), k) with T_l = pl (cl l) for the primes l outside *)
(*        sp: ml_h1_eigen (N * m) (all units) k sp th, th (INL l) =          *)
(*        pl (cl l).                                                         *)
(*                                                                           *)
(* How the proof goes. For a subgroup h of the units modulo m let B(h) =     *)
(* gl2_borel_subgroup (Z/m) h and X(h) = mltw_cosets m h the set of its left *)
(* cosets in GL2(Z/m), with the action mltw_act m by multiplication on the   *)
(* left: a finite transitive set whose base point B(h) has the stabilizer    *)
(* {s | s21 = 0, s11 / s22 in h} (MLTW_COSETS_FACTS).                        *)
(* (1) Shapiro's lemma for the stabilizer B_H as an isomorphism              *)
(* (MLSHAP_COEFF_SHAPIRO_BOREL_H_ISO of FLT/ml_aut_shapiro_borel.ml)         *)
(* turns zeta into a nonzero class x of H^1(Gamma_0(N), ro[X(hm)]) with      *)
(* T_l x = cl l x; ML_COEFF_REDUCE (FLT/ml_aut_coeff.ml) reduces it:         *)
(* the system th occurs in H^1(Gamma_0(N), k[X(hm)]) (MLTW_REDUCE; the       *)
(* lattice ro[X] and its reduction: MLTW_LATTICE).                           *)
(* (2) One step (MLTW_STEP): for g outside h with g^p in h and h' = the      *)
(* union of the g^i h, i < p, a system that occurs in k[X(h)] occurs in      *)
(* k[X(h')]. The quotient of the diagonal entries is a homomorphism of the   *)
(* upper triangular matrices to the units (MLTW_RATIO_HOMOMORPHISM), B(h)    *)
(* is the preimage of h, t = diag(g,1) has the ratio g; so                   *)
(* SUBGROUP_PREIMAGE_PRIME_TOWER and LEFT_COSET_CYCLIC_TOWER (FLT/           *)
(* mg_coset_tower.ml) give the hypotheses of PERMUTATION_DIFFERENCE_SEQUENCE *)
(* (FLT/gl2_central_sums.ml) for X(h) -> X(h') and the right                 *)
(* translation by t: exact sequences 0 -> k[X(h')] -> D^j -> D^(j+1) -> 0,   *)
(* j < p, with D^0 = k[X(h)] and D^p = 0; ML_COEFF_MIDDLE puts the system    *)
(* into k[X(h')] or into D^(j+1), and no system occurs in a module with one  *)
(* element (MLTW_ZERO_MODULE).                                               *)
(* (3) The chain (MLTW_CHAIN): SUBGROUP_PRIME_CHAIN_INDUCT from hm up to the *)
(* group of all units.                                                       *)
(* (4) The end: at the group of all units MLSHAP_COEFF_SHAPIRO_BOREL_H maps  *)
(* into Hom(Gamma_0(N m), k), and the diamond operators are the identity     *)
(* there (COHCARRIER_DIAMOND_TOP).                                           *)
(*                                                                           *)
(* Two new constants (mltw_cosets, mltw_act). It pins the numeral            *)
(* priorities after its needs lines and restores the interface and the       *)
(* type invention flag at its end.                                           *)
(* ========================================================================= *)

let ml_aut_twlower_saved_tie = !type_invention_error;;
(* ml_aut_xi_positive2.ml: MLXQ_BOREL_SUBGROUP, MLXQ_BOREL_SUBSET,           *)
(* MLXQ_BOREL_ENTRIES; its closure holds ml_aut_coeff.ml (ML_COEFF_MIDDLE,   *)
(* ML_COEFF_REDUCE), gl2_central_sums.ml (PERMUTATION_DIFFERENCE_SEQUENCE),  *)
(* gl2_projective_line.ml (PERMUTATION_MODULE_FREE) and                      *)
(* ml_aut_shapiro_prod.ml (MLSHAP_COEFF_SHAPIRO_BOREL_H).                    *)
type_invention_error := false;;
needs "FLT/ml_aut_xi_positive2.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_borel.ml";;
type_invention_error := false;;
needs "FLT/mg_coset_tower.ml";;
(* cohcarriercomp.ml: COHCARRIER_DIAMOND_TOP. *)
type_invention_error := false;;
needs "FLT/cohlevelprime.ml";;

let ml_aut_twlower_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. THE COSET SETS OF THE BOREL GROUPS OF GL2(Z/m).                        *)
(* ========================================================================= *)

let mltw_cosets = new_definition
 `mltw_cosets m (h:int->bool) =
        {left_coset (general_linear_group (integer_mod_ring m)) (s:int^2^2)
                    (gl2_borel_subgroup (integer_mod_ring m) h) | s |
         s IN group_carrier(general_linear_group (integer_mod_ring m))}`;;

let mltw_act = new_definition
 `mltw_act m =
        (IMAGE o group_mul (general_linear_group (integer_mod_ring m)))
        :int^2^2->(int^2^2->bool)->(int^2^2->bool)`;;

(* The set of the left cosets of B(h): finite, with the action of GL2(Z/m)   *)
(* by multiplication on the left; the base point B(h); the action is         *)
(* transitive; the stabilizer of the base point by its entries.              *)

let MLTW_COSETS_FACTS = prove
 (`!m (h:int->bool).
        ~(m = 0) /\ h subgroup_of unit_group(integer_mod_ring m)
        ==> FINITE(mltw_cosets m h) /\
            group_action (general_linear_group (integer_mod_ring m))
                         (mltw_cosets m h) (mltw_act m) /\
            gl2_borel_subgroup (integer_mod_ring m) h IN mltw_cosets m h /\
            (!x. x IN mltw_cosets m h
                 ==> ?s. s IN group_carrier
                               (general_linear_group (integer_mod_ring m)) /\
                         mltw_act m s
                           (gl2_borel_subgroup (integer_mod_ring m) h) = x) /\
            (!s. s IN group_carrier
                       (general_linear_group (integer_mod_ring m))
                 ==> (mltw_act m s
                        (gl2_borel_subgroup (integer_mod_ring m) h) =
                      gl2_borel_subgroup (integer_mod_ring m) h <=>
                      s$2$1 = ring_0 (integer_mod_ring m) /\
                      ring_div (integer_mod_ring m) (s$1$1) (s$2$2) IN h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0") (LABEL_TAC "hs")) THEN
  USE_THEN "hs" (LABEL_TAC "bs" o MATCH_MP MLXQ_BOREL_SUBGROUP) THEN
  USE_THEN "bs" (LABEL_TAC "bc" o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[mltw_cosets; mltw_act; o_THM; GSYM LEFT_COSET_AS_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING];
    MATCH_MP_TAC GROUP_ACTION_LEFT_COSET_MULTIPLICATION THEN
    USE_THEN "bc" ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `group_id(general_linear_group (integer_mod_ring m)):int^2^2` THEN
    ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN MESON_TAC[];
    X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ_SUBGROUP] THEN
    MATCH_MP_TAC MLXQ_BOREL_ENTRIES THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 2. THE QUOTIENT OF THE DIAGONAL ENTRIES ON THE UPPER TRIANGULAR MATRICES  *)
(* is a homomorphism to the units; B(h) is the preimage of h; diag(g,1) has  *)
(* the quotient g.                                                           *)
(* ========================================================================= *)

let MLTW_DIV_UNIT = prove
 (`!(f:A ring) a d.
        a IN ring_carrier f /\ ring_unit f d
        ==> ring_div f (ring_mul f a d) d = a`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
               RING_MUL_RINV; RING_MUL_RID]);;

let MLTW_BOREL_CASES = prove
 (`!(f:A ring) h s.
        s IN gl2_borel_subgroup f h
        ==> ?a b d. a IN h /\ b IN ring_carrier f /\ ring_unit f d /\
                    s = ring_mat2 (ring_mul f a d) b (ring_0 f) d`,
  REWRITE_TAC[gl2_borel_subgroup; IN_ELIM_THM] THEN MESON_TAC[]);;

let MLTW_RATIO_HOMOMORPHISM = prove
 (`!(f:A ring).
        group_homomorphism
         (subgroup_generated (general_linear_group f)
            (gl2_borel_subgroup f (group_carrier(unit_group f))),
          unit_group f)
         (\s:A^2^2. ring_div f (s$1$1) (s$2$2))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `group_carrier(unit_group (f:A ring))`]
    MLXQ_BOREL_SUBGROUP) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN(LABEL_TAC "bs") THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  USE_THEN "bs" (fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; GENERAL_LINEAR_GROUP;
              SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:A^2^2` THEN
    DISCH_THEN(MP_TAC o MATCH_MP MLTW_BOREL_CASES) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
     (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT; MLTW_DIV_UNIT; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:A^2^2`; `s':A^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN (MP_TAC o MATCH_MP MLTW_BOREL_CASES)) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `b':A`
   (X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
   (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(a:A) IN ring_carrier f /\ d IN ring_carrier f /\
    a' IN ring_carrier f /\ d' IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; RING_MUL; RING_0;
               RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; MLTW_DIV_UNIT] THEN
  SUBGOAL_THEN
   `ring_mul f (ring_mul f a d) (ring_mul f a' d'):A =
    ring_mul f (ring_mul f a a') (ring_mul f d d')`
  SUBST1_TAC THENL
   [MLSHP_RING_TAC;
    MATCH_MP_TAC MLTW_DIV_UNIT THEN ASM_SIMP_TAC[RING_MUL; RING_UNIT_MUL]]);;

let MLTW_BOREL_PREIMAGE = prove
 (`!(f:A ring) h.
        h subgroup_of unit_group f
        ==> {s | s IN gl2_borel_subgroup f (group_carrier(unit_group f)) /\
                 ring_div f (s$1$1) (s$2$2) IN h} =
            gl2_borel_subgroup f h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `s:A^2^2` THEN
  ASM_CASES_TAC `(s:A^2^2) IN group_carrier(general_linear_group f)` THENL
   [MP_TAC(ISPECL [`f:A ring`; `h:A->bool`; `s:A^2^2`]
      MLXQ_BOREL_ENTRIES) THEN
    MP_TAC(ISPECL
     [`f:A ring`; `group_carrier(unit_group (f:A ring))`; `s:A^2^2`]
     MLXQ_BOREL_ENTRIES) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN ASM SET_TAC[];
    MP_TAC(ISPECL [`f:A ring`; `h:A->bool`] MLXQ_BOREL_SUBSET) THEN
    MP_TAC(ISPECL [`f:A ring`; `group_carrier(unit_group (f:A ring))`]
      MLXQ_BOREL_SUBSET) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ASM SET_TAC[]]);;

let MLTW_DIAG = prove
 (`!(f:A ring) g.
        g IN group_carrier(unit_group f)
        ==> ring_mat2 g (ring_0 f) (ring_0 f) (ring_1 f) IN
            gl2_borel_subgroup f (group_carrier(unit_group f)) /\
            ring_div f ((ring_mat2 g (ring_0 f) (ring_0 f) (ring_1 f))$1$1)
                       ((ring_mat2 g (ring_0 f) (ring_0 f) (ring_1 f))$2$2) =
            g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MAT2_COMPONENT; RING_DIV_1] THEN
  REWRITE_TAC[gl2_borel_subgroup; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`g:A`; `ring_0 f:A`; `ring_1 f:A`] THEN
  ASM_SIMP_TAC[RING_0; RING_UNIT_1; RING_MUL_RID]);;

(* ========================================================================= *)
(* 3. NO SYSTEM OCCURS WITH COEFFICIENTS IN A MODULE WITH ONE ELEMENT: H^1   *)
(* of it has one class.                                                      *)
(* ========================================================================= *)

let MLTW_ZERO_MODULE = prove
 (`!N (H:int->bool) m (k:A ring) (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) (sp:num->bool) (th:num+int->A).
        ml_coeff_module k m vm rho /\
        group_carrier(FST vm) = {group_id(FST vm)}
        ==> ~ml_coeff_eigen N H m vm rho sp th`,
  let grp = `subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h N (H:int->bool))`
  and act = `ml_red_act m (rho:int^2^2->B->B)` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cm") (LABEL_TAC "one")) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_GROUP_MODULE) THEN
  ANTS_TAC THENL [USE_THEN "cm" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "gm")] THEN
  REWRITE_TAC[ml_coeff_eigen; ml_h1_coeff] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(int^2^2->B)->bool` (CONJUNCTS_THEN2
    (LABEL_TAC "xc") (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; grp; `vm:B group#(A->B->B)`; act;
                 `x:(int^2^2->B)->bool`] MLCOEFF_H1_CASES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "gm" ACCEPT_TAC; USE_THEN "xc" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int^2^2->B` (CONJUNCTS_THEN2
    (LABEL_TAC "fc") SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; grp; `vm:B group#(A->B->B)`; act;
                 `c:int^2^2->B`] MLCOEFF_H1PI_EQ_ID) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "gm" ACCEPT_TAC; USE_THEN "fc" ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  EXISTS_TAC `group_id(FST(vm:B group#(A->B->B)))` THEN
  REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier(FST vm)
          ==> y = group_id(FST(vm:B group#(A->B->B)))`
  (LABEL_TAC "all") THENL
   [USE_THEN "one" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `group_id(FST(vm:B group#(A->B->B)))` THEN
  CONJ_TAC THENL
   [USE_THEN "all" MATCH_MP_TAC THEN
    USE_THEN "fc" (fun th -> MATCH_MP_TAC(el 1 (CONJUNCTS
      (REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] th)))) THEN
    FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC SYM_CONV THEN USE_THEN "all" MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_DIV THEN REWRITE_TAC[GROUP_ID] THEN
    USE_THEN "gm" (fun th -> MATCH_MP_TAC(el 1 (CONJUNCTS
      (MATCH_MP GROUP_MODULE_ACTION th)))) THEN
    ASM_REWRITE_TAC[GROUP_ID]]);;

(* ========================================================================= *)
(* 4. ONE STEP OF INDEX p. For a subgroup h of the units modulo m and g      *)
(* outside h with g^p in h: a system that occurs with coefficients in the    *)
(* functions on X(h) occurs with coefficients in the functions on X(h'), h'  *)
(* the set of the g^i c, i < p, c in h.                                      *)
(* ========================================================================= *)

let MLTW_STEP = prove
 (`!N m p (k:A ring) (sp:num->bool) (th:num+int->A) (h:int->bool) g.
     ~(N = 0) /\ ~(m = 0) /\ coprime(N,m) /\ prime p /\ field k /\
     ring_of_num k p = ring_0 k /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     h subgroup_of unit_group(integer_mod_ring m) /\
     g IN group_carrier(unit_group(integer_mod_ring m)) /\ ~(g IN h) /\
     group_pow (unit_group(integer_mod_ring m)) g p IN h /\
     ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) m
       (product_module (mltw_cosets m h) (\x:int^2^2->bool. ring_module k))
       (mgs_fun_act m (mltw_act m) (mltw_cosets m h)) sp th
     ==> ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) m
           (product_module
             (mltw_cosets m
               {group_mul (unit_group(integer_mod_ring m))
                  (group_pow (unit_group(integer_mod_ring m)) g i) c | i,c |
                i < p /\ c IN h})
             (\x:int^2^2->bool. ring_module k))
           (mgs_fun_act m (mltw_act m)
             (mltw_cosets m
               {group_mul (unit_group(integer_mod_ring m))
                  (group_pow (unit_group(integer_mod_ring m)) g i) c | i,c |
                i < p /\ c IN h}))
           sp th`,
  let f_t = `integer_mod_ring m`
  and gl_t = `general_linear_group (integer_mod_ring m):(int^2^2)group`
  and u_t = `unit_group (integer_mod_ring m)`
  and top_t = `group_carrier(unit_group(integer_mod_ring N))`
  and bf_t = `gl2_borel_subgroup (integer_mod_ring m)
                (group_carrier(unit_group (integer_mod_ring m)))`
  and rh_t = `\s:int^2^2. ring_div (integer_mod_ring m) (s$1$1) (s$2$2)`
  and t_t = `ring_mat2 (g:int) (ring_0 (integer_mod_ring m))
               (ring_0 (integer_mod_ring m)) (ring_1 (integer_mod_ring m))`
  and h'_t = `{group_mul (unit_group(integer_mod_ring m))
                 (group_pow (unit_group(integer_mod_ring m)) g i) c | i,c |
               i < p /\ c IN (h:int->bool)}` in
  let bh'_t = mk_comb(`gl2_borel_subgroup (integer_mod_ring m)`,h'_t)
  and xs_t = `mltw_cosets m (h:int->bool)`
  and ys_t = mk_comb(`mltw_cosets m`,h'_t)
  and fun_t = `mgs_fun_act m (mltw_act m)
               :((int^2^2->bool)->bool)->int^2^2->((int^2^2->bool)->A)
                ->((int^2^2->bool)->A)` in
  let actx_t = mk_comb(fun_t,xs_t) and acty_t = mk_comb(fun_t,ys_t) in
  let sg_t = vsubst [t_t,`t:int^2^2`]
   `\y:int^2^2->bool.
      IMAGE (\u:int^2^2.
               group_mul (general_linear_group (integer_mod_ring m)) u t) y`
  and pr_t = vsubst [bh'_t,`bb:int^2^2->bool`]
   `\y:int^2^2->bool.
      group_setmul (general_linear_group (integer_mod_ring m)) y bb` in
  let pds_th = BETA_RULE(ISPECL
   [`k:A ring`; gl_t; xs_t; ys_t; `mltw_act m`; `mltw_act m`; actx_t; acty_t;
    sg_t; pr_t; `p:num`; `1`; `j:num`] PERMUTATION_DIFFERENCE_SEQUENCE) in
  let pcs = conjuncts(rand(concl pds_th)) in
  let kys_t = rand(rator(el 0 pcs)) and dj_t = rand(rator(el 1 pcs))
  and dsj_t = rand(rator(el 2 pcs))
  and u_map = rand(el 6 pcs) and v_map = rand(el 7 pcs) in
  let pds_tm = mk_forall(`j:num`,mk_imp(`j < p`,rand(concl pds_th))) in
  let eig_at md act =
    vsubst [md,`md:((int^2^2->bool)->A)group#
                   (A->((int^2^2->bool)->A)->((int^2^2->bool)->A))`;
            act,`ac:int^2^2->((int^2^2->bool)->A)->((int^2^2->bool)->A)`]
     `ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) m
        (md:((int^2^2->bool)->A)group#
            (A->((int^2^2->bool)->A)->((int^2^2->bool)->A)))
        (ac:int^2^2->((int^2^2->bool)->A)->((int^2^2->bool)->A))
        (sp:num->bool) (th:num+int->A)` in
  let ind_tm = list_mk_forall([`d:num`; `j:num`],
    mk_imp(mk_conj(`j + d = (p:num)`,eig_at dj_t actx_t),
           eig_at kys_t acty_t)) in
  REPEAT GEN_TAC THEN INTRO_TAC "n0 m0 cop pp fk kp tc hs gc gn gp eig" THEN
  (* the units modulo m, the extension h', the full Borel group, t *)
  SUBGOAL_THEN `FINITE(group_carrier(unit_group (integer_mod_ring m)))`
  (LABEL_TAC "ufin") THENL
   [REWRITE_TAC[UNIT_GROUP] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring m)` THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [u_t; `h:int->bool`; `p:num`; `g:int`]
    SUBGROUP_PRIME_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "hs'" o CONJUNCT1) THEN
  MP_TAC(ISPECL [f_t; `group_carrier(unit_group (integer_mod_ring m))`]
    MLXQ_BOREL_SUBGROUP) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_THEN(LABEL_TAC "bfs") THEN
  MP_TAC(ISPECL [f_t; `g:int`] MLTW_DIAG) THEN
  ANTS_TAC THENL [USE_THEN "gc" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tbf") (LABEL_TAC "trt")) THEN
  MP_TAC(ISPECL [`m:num`; `h:int->bool`] MLTW_COSETS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "xfin" o CONJUNCT1) THEN
  (* the tower of the two coset sets *)
  MP_TAC(BETA_RULE(ISPECL
   [gl_t; u_t; bf_t; rh_t; `h:int->bool`; `g:int`; `p:num`; t_t]
   SUBGROUP_PREIMAGE_PRIME_TOWER)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; ISPEC f_t MLTW_RATIO_HOMOMORPHISM];
    ALL_TAC] THEN
  USE_THEN "hs" (fun th ->
    REWRITE_TAC[MATCH_MP MLTW_BOREL_PREIMAGE th]) THEN
  USE_THEN "hs'" (fun th ->
    REWRITE_TAC[MATCH_MP MLTW_BOREL_PREIMAGE th]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP LEFT_COSET_CYCLIC_TOWER) THEN
  REWRITE_TAC[GSYM mltw_cosets; GSYM mltw_act] THEN
  DISCH_THEN(MAP_EVERY (fun (l,c) -> LABEL_TAC l c) o
    zip ["t1"; "t2"; "t3"; "t4"; "t5"; "t6"; "t7"; "t8"; "t9"] o
    CONJUNCTS) THEN
  (* the action on the functions in the form of the filtration *)
  SUBGOAL_THEN
   `!hh gm (fn:(int^2^2->bool)->A).
       mgs_fun_act m (mltw_act m) (mltw_cosets m hh) gm fn =
       RESTRICTION (mltw_cosets m hh)
        (\x. fn (mltw_act m
                  (group_inv (general_linear_group (integer_mod_ring m)) gm)
                  x))`
  (LABEL_TAC "actf") THENL
   [REWRITE_TAC[mgs_fun_act; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  (* the exact sequences 0 -> k[X(h')] -> D^j -> D^(j+1) -> 0, j < p *)
  SUBGOAL_THEN pds_tm (LABEL_TAC "pds") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN MP_TAC pds_th THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[EXP_1]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* a system in D^j occurs in k[X(h')]: induction on p - j *)
  SUBGOAL_THEN ind_tm (LABEL_TAC "ind") THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `j:num` THEN REWRITE_TAC[ADD_CLAUSES] THEN
      ASM_CASES_TAC `j:num = p` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `~a ==> a ==> b`) THEN
      MATCH_MP_TAC MLTW_ZERO_MODULE THEN EXISTS_TAC `k:A ring` THEN
      CONJ_TAC THENL
       [USE_THEN "pds" (MP_TAC o SPEC `p - 1`) THEN
        ANTS_TAC THENL
         [USE_THEN "pp" (MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
         [USE_THEN "pp" (MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
          ALL_TAC] THEN
        REWRITE_TAC[ml_coeff_module] THEN
        DISCH_THEN(ACCEPT_TAC o el 2 o CONJUNCTS);
        MP_TAC(BETA_RULE(ISPECL
         [`k:A ring`; xs_t; sg_t; pr_t; `p:num`; `1`]
         PERMUTATION_DIFFERENCE_MODULE_TOP)) THEN
        ASM_REWRITE_TAC[EXP_1] THEN
        REWRITE_TAC[permutation_difference_module; FST;
                    CONJUNCT2 SUBGROUP_GENERATED]];
      POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `j:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "jd") (LABEL_TAC "ej")) THEN
      USE_THEN "pds" (MP_TAC o SPEC `j:num`) THEN
      ANTS_TAC THENL [USE_THEN "jd" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(LABEL_TAC "pj") THEN
      MP_TAC(ISPECL
       [`N:num`; top_t; `m:num`; `k:A ring`; kys_t; dj_t; dsj_t; acty_t;
        actx_t; actx_t; u_map; v_map; `sp:num->bool`; `th:num+int->A`]
       ML_COEFF_MIDDLE) THEN
      REWRITE_TAC[ml_coeff_module] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC (LABEL_TAC "ej'")) THEN
      USE_THEN "ih" MATCH_MP_TAC THEN EXISTS_TAC `SUC j` THEN
      CONJ_TAC THENL
       [USE_THEN "jd" MP_TAC THEN ARITH_TAC; USE_THEN "ej'" ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "ind" MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC [`p:num`; `0`] THEN
  REWRITE_TAC[ADD_CLAUSES; PERMUTATION_DIFFERENCE_MODULE_0] THEN
  USE_THEN "eig" ACCEPT_TAC);;

(* ========================================================================= *)
(* 5. THE CHAIN. If every unit modulo m has a p-power iterate in hm, a       *)
(* system that occurs with coefficients in the functions on X(hm) occurs     *)
(* with coefficients in the functions on X(all units).                       *)
(* ========================================================================= *)

let MLTW_CHAIN = prove
 (`!N m p (k:A ring) (sp:num->bool) (th:num+int->A) (hm:int->bool).
     ~(N = 0) /\ ~(m = 0) /\ coprime(N,m) /\ prime p /\ field k /\
     ring_of_num k p = ring_0 k /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     hm subgroup_of unit_group(integer_mod_ring m) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring m))
          ==> ?e. group_pow (unit_group(integer_mod_ring m)) u (p EXP e)
                  IN hm) /\
     ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) m
       (product_module (mltw_cosets m hm) (\x:int^2^2->bool. ring_module k))
       (mgs_fun_act m (mltw_act m) (mltw_cosets m hm)) sp th
     ==> ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) m
           (product_module
             (mltw_cosets m (group_carrier(unit_group(integer_mod_ring m))))
             (\x:int^2^2->bool. ring_module k))
           (mgs_fun_act m (mltw_act m)
             (mltw_cosets m (group_carrier(unit_group(integer_mod_ring m)))))
           sp th`,
  let p_t =
   `\h:int->bool.
      ml_coeff_eigen N (group_carrier(unit_group(integer_mod_ring N))) m
       (product_module (mltw_cosets m h)
                       (\x:int^2^2->bool. ring_module (k:A ring)))
       (mgs_fun_act m (mltw_act m) (mltw_cosets m h))
       (sp:num->bool) (th:num+int->A)` in
  REPEAT GEN_TAC THEN INTRO_TAC "n0 m0 cop pp fk kp tc hs pw eig" THEN
  MP_TAC(BETA_RULE(ISPECL
   [`unit_group (integer_mod_ring m)`; `p:num`; p_t]
   SUBGROUP_PRIME_CHAIN_INDUCT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ABELIAN_UNIT_GROUP] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[UNIT_GROUP] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier(integer_mod_ring m)` THEN
      ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING; SUBSET; IN_ELIM_THM] THEN
      REWRITE_TAC[RING_UNIT_IN_CARRIER];
      USE_THEN "pp" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC MLTW_STEP THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `hm:int->bool`) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 6. THE LATTICE OF THE FUNCTIONS WITH VALUES IN A DISCRETE VALUATION RING  *)
(* AND ITS REDUCTION: for a finite set xs with an action of GL2(Z/m), ro[xs] *)
(* and the map u = "the residue of the values" onto k[xs] have the           *)
(* properties that ML_COEFF_REDUCE asks.                                     *)
(* ========================================================================= *)

let MLTW_LATTICE = prove
 (`!m (xs:P->bool) (a:int^2^2->P->P) (ro:R ring) (k:A ring) (pl:R->A).
     FINITE xs /\
     group_action (general_linear_group (integer_mod_ring m)) xs a /\
     DVR ro /\ residue_map (ro,k) pl
     ==> ml_coeff_module ro m (product_module xs (\x:P. ring_module ro))
                         (mgs_fun_act m a xs) /\
         ml_coeff_module k m (product_module xs (\x:P. ring_module k))
                         (mgs_fun_act m a xs) /\
         (?b. FINITE b /\
              module_basis ro (product_module xs (\x:P. ring_module ro)) b) /\
         group_homomorphism
          (FST(product_module xs (\x:P. ring_module ro)),
           FST(product_module xs (\x:P. ring_module k)))
          (\fn. RESTRICTION xs (\x. pl (fn x))) /\
         IMAGE (\fn. RESTRICTION xs (\x. pl (fn x)))
               (group_carrier(FST(product_module xs (\x:P. ring_module ro)))) =
         group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
         (!c y. c IN ring_carrier ro /\
                y IN group_carrier
                      (FST(product_module xs (\x:P. ring_module ro)))
                ==> RESTRICTION xs
                     (\x. pl (SND(product_module xs (\x:P. ring_module ro))
                                c y x)) =
                    SND(product_module xs (\x:P. ring_module k)) (pl c)
                       (RESTRICTION xs (\x. pl (y x)))) /\
         (!s y. s IN group_carrier
                      (general_linear_group (integer_mod_ring m)) /\
                y IN group_carrier
                      (FST(product_module xs (\x:P. ring_module ro)))
                ==> RESTRICTION xs (\x. pl (mgs_fun_act m a xs s y x)) =
                    mgs_fun_act m a xs s (RESTRICTION xs (\x. pl (y x)))) /\
         (!y. y IN group_carrier
                    (FST(product_module xs (\x:P. ring_module ro)))
              ==> (RESTRICTION xs (\x. pl (y x)) =
                   group_id(FST(product_module xs (\x:P. ring_module k))) <=>
                   ?c z. c IN ring_kernel (ro,k) pl /\
                         z IN group_carrier
                               (FST(product_module xs
                                     (\x:P. ring_module ro))) /\
                         y = SND(product_module xs (\x:P. ring_module ro))
                               c z))`,
  REPEAT GEN_TAC THEN INTRO_TAC "fin act dvr res" THEN
  MP_TAC(ISPECL [`ro:R ring`; `k:A ring`; `pl:R->A`]
    MLCOEFF_DVR_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "plh" (el 0 cs) THEN LABEL_TAC "ker" (el 4 cs) THEN
    X_CHOOSE_THEN `unif:R` (fun uth ->
      let us = CONJUNCTS uth in
      LABEL_TAC "uc" (el 0 us) THEN LABEL_TAC "unu" (el 2 us) THEN
      LABEL_TAC "udiv" (el 3 us)) (el 5 cs)) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> ?r. r IN ring_carrier ro /\ (pl:R->A) r = c`
  (LABEL_TAC "sur") THENL
   [USE_THEN "res" MP_TAC THEN REWRITE_TAC[residue_map; ring_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT1) THEN SET_TAC[];
    ALL_TAC] THEN
  USE_THEN "plh" (fun th ->
    LABEL_TAC "pin" (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      RING_HOMOMORPHISM_IN_CARRIER) th) THEN
    LABEL_TAC "padd" (MATCH_MP RING_HOMOMORPHISM_ADD th) THEN
    LABEL_TAC "pmul" (MATCH_MP RING_HOMOMORPHISM_MUL th) THEN
    LABEL_TAC "p0" (MATCH_MP RING_HOMOMORPHISM_0 th)) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
    EXISTS_TAC `a:int^2^2->P->P` THEN
    ASM_REWRITE_TAC[mgs_fun_act; GENERAL_LINEAR_GROUP];
    REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
    EXISTS_TAC `a:int^2^2->P->P` THEN
    ASM_REWRITE_TAC[mgs_fun_act; GENERAL_LINEAR_GROUP];
    USE_THEN "fin" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTATION_MODULE_FREE th]) THEN
    EXISTS_TAC `IMAGE (free_module_basis (ro:R ring) (xs:P->bool)) xs` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; MODULE_BASIS_FREE_MODULE];
    (* additive *)
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:P->R` THEN STRIP_TAC THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`y:P->R`; `z:P->R`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION]];
    (* onto *)
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PERMUTATION_MODULE_CARRIER] THEN
      X_GEN_TAC `y:P->R` THEN STRIP_TAC THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; PERMUTATION_MODULE_CARRIER] THEN
    X_GEN_TAC `g:P->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ge") (LABEL_TAC "gv")) THEN
    SUBGOAL_THEN
     `!x:P. x IN xs
            ==> (@r. r IN ring_carrier ro /\ (pl:R->A) r = g x) IN
                ring_carrier ro /\
                pl (@r. r IN ring_carrier ro /\ pl r = g x) = g x`
    (LABEL_TAC "sel") THENL
     [X_GEN_TAC `x:P` THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN
      USE_THEN "sur" MATCH_MP_TAC THEN USE_THEN "gv" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION xs
       (\x:P. @r. r IN ring_carrier ro /\ (pl:R->A) r = g x)` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
      MAP_EVERY EXISTS_TAC [`xs:P->bool`; `k:A ring`] THEN
      REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[RESTRICTION]];
    (* semilinear *)
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS;
                RESTRICTION_EXTENSION] THEN
    MAP_EVERY X_GEN_TAC [`c:R`; `y:P->R`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC;
    ALL_TAC] THENL
   [(* equivariant *)
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `y:P->R`] THEN
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x:P. x IN xs
            ==> (a:int^2^2->P->P)
                  (ring_matrix_inv (integer_mod_ring m) s) x IN xs`
    (LABEL_TAC "ax") THENL
     [X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      USE_THEN "act" (MATCH_MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_action]) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix_inv (integer_mod_ring m) s =
        group_inv (general_linear_group (integer_mod_ring m)) (s:int^2^2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ASM_SIMP_TAC[GROUP_INV]];
      ALL_TAC] THEN
    REWRITE_TAC[mgs_fun_act; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    (* the kernel *)
    X_GEN_TAC `y:P->R` THEN
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS;
                RESTRICTION_EXTENSION] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ye") (LABEL_TAC "yv")) THEN
    EQ_TAC THENL
     [DISCH_THEN(LABEL_TAC "y0") THEN
      SUBGOAL_THEN
       `!x:P. x IN xs
              ==> (@b. b IN ring_carrier ro /\
                       (y:P->R) x = ring_mul ro unif b) IN ring_carrier ro /\
                  ring_mul ro unif
                   (@b. b IN ring_carrier ro /\ y x = ring_mul ro unif b) =
                  y x`
      (LABEL_TAC "sel") THENL
       [X_GEN_TAC `x:P` THEN DISCH_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [EQ_SYM_EQ] THEN
        CONV_TAC SELECT_CONV THEN USE_THEN "udiv" MATCH_MP_TAC THEN
        USE_THEN "ker" (fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`unif:R`;
        `RESTRICTION xs
          (\x:P. @b. b IN ring_carrier ro /\
                     (y:P->R) x = ring_mul ro unif b)`] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "ker" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RESTRICTION];
        MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
        MAP_EVERY EXISTS_TAC [`xs:P->bool`; `ro:R ring`] THEN
        REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
        ASM_SIMP_TAC[RESTRICTION]];
      DISCH_THEN(X_CHOOSE_THEN `c:R` (X_CHOOSE_THEN `z:P->R`
       (CONJUNCTS_THEN2 (LABEL_TAC "ck") (CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 (LABEL_TAC "ze") (LABEL_TAC "zv"))
         SUBST1_TAC)))) THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      USE_THEN "ck" (STRIP_ASSUME_TAC o
        REWRITE_RULE[ring_kernel; IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_LZERO]]]);;

(* ========================================================================= *)
(* 7. A UNIT CLASS d WITH d d l IN hm, for l prime to m: 1 / l is a square   *)
(* w w times an element of hm, and w lifts to a unit modulo N m              *)
(* (COHCARRIER_UNITS_LIFT_COPRIME of FLT/iatwcoinv2.ml).                     *)
(* ========================================================================= *)

let MLTW_SQUARE_UNIT = prove
 (`!N m (hm:int->bool) l.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ coprime(l,m) /\
     hm subgroup_of unit_group(integer_mod_ring m) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring m))
          ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                    c IN hm /\
                    u = ring_mul (integer_mod_ring m)
                          (ring_mul (integer_mod_ring m) w w) c)
     ==> ?d. d IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
             ring_of_int (integer_mod_ring m) (d * d * &l) IN hm`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 m0 cop lm hs sq" THEN
  ABBREV_TAC `u0 = ring_of_int (integer_mod_ring m) (&l)` THEN
  SUBGOAL_THEN `ring_unit (integer_mod_ring m) u0` (LABEL_TAC "u0u") THENL
   [EXPAND_TAC "u0" THEN REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC MLCOEFF_RING_OF_NUM_UNIT THEN USE_THEN "lm" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "sq" (MP_TAC o SPEC `ring_inv (integer_mod_ring m) u0`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:int` (X_CHOOSE_THEN `c:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "wu") (CONJUNCTS_THEN2 (LABEL_TAC "ch")
     (LABEL_TAC "veq"))))) THEN
  USE_THEN "hs" (fun th ->
    let cs = CONJUNCTS(REWRITE_RULE[subgroup_of; UNIT_GROUP; SUBSET;
                                    IN_ELIM_THM] th) in
    LABEL_TAC "hu" (el 0 cs) THEN LABEL_TAC "hinv" (el 2 cs)) THEN
  SUBGOAL_THEN
   `(w:int) IN ring_carrier(integer_mod_ring m) /\
    u0 IN ring_carrier(integer_mod_ring m) /\
    c IN ring_carrier(integer_mod_ring m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  (* w w u0 = 1 / c *)
  SUBGOAL_THEN
   `ring_inv (integer_mod_ring m) c =
    ring_mul (integer_mod_ring m) (ring_mul (integer_mod_ring m) w w) u0`
  (LABEL_TAC "wwu") THENL
   [MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_SIMP_TAC[RING_MUL] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (integer_mod_ring m)
       (ring_mul (integer_mod_ring m) (ring_mul (integer_mod_ring m) w w) c)
       u0` THEN
    CONJ_TAC THENL
     [MLSHP_RING_TAC;
      USE_THEN "veq" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_MUL_LINV THEN USE_THEN "u0u" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `N:num`; `w:int`] COHCARRIER_UNITS_LIFT_COPRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "du") (LABEL_TAC "dw")) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `N * m = m * N` SUBST1_TAC THENL
     [MATCH_ACCEPT_TAC MULT_SYM;
      USE_THEN "du" MP_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_OF_INT_MUL] THEN
  SUBGOAL_THEN `ring_of_int (integer_mod_ring m) d = w` SUBST1_TAC THENL
   [REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN USE_THEN "dw" ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC] THEN
  USE_THEN "wwu" (SUBST1_TAC o SYM) THEN
  USE_THEN "hinv" MATCH_MP_TAC THEN USE_THEN "ch" ACCEPT_TAC);;

(* The reduction modulo m of a unit modulo N m is a unit. *)

let MLTW_UNIT_REDUCE = prove
 (`!N m u. ring_unit (integer_mod_ring (N * m)) u
           ==> ring_unit (integer_mod_ring m)
                         (ring_of_int (integer_mod_ring m) u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MOD_RING_UNIT; INTEGER_MOD_RING_OF_INT] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT; RING_OF_INT];
    REWRITE_TAC[INT_COPRIME_LREM] THEN
    UNDISCH_TAC `coprime(u:int,&(N * m))` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* 8. THE THEOREM.                                                           *)
(* ========================================================================= *)

let ML_TWISTED_LOWER = prove
 (`!N m p (hm:int->bool) (hn:int->bool) (ro:R ring) (k:A ring) (pl:R->A)
    (cl:num->R) (sp:num->bool) (th:num+int->A) zeta.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ prime p /\
     DVR ro /\ residue_map (ro,k) pl /\ field k /\
     ring_of_num k p = ring_0 k /\
     hm subgroup_of unit_group(integer_mod_ring m) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring m))
          ==> ?w c. w IN group_carrier(unit_group(integer_mod_ring m)) /\
                    c IN hm /\
                    u = ring_mul (integer_mod_ring m)
                          (ring_mul (integer_mod_ring m) w w) c) /\
     (!u. u IN group_carrier(unit_group(integer_mod_ring m))
          ==> ?e. group_pow (unit_group(integer_mod_ring m)) u (p EXP e)
                  IN hm) /\
     hn = {u | u IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
               ring_of_int (integer_mod_ring m) u IN hm} /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     (!q. prime q /\ q divides N * m ==> q IN sp) /\
     zeta IN group_carrier(FST(cohcarrier_h1 (N * m) hn (ring_module ro))) /\
     ~(zeta = group_id(FST(cohcarrier_h1 (N * m) hn (ring_module ro)))) /\
     (!l. prime l /\ ~(l IN sp)
          ==> cl l IN ring_carrier ro /\ pl (cl l) = th(INL l)) /\
     (!l d. prime l /\ ~(l IN sp) /\
            d IN group_carrier(unit_group(integer_mod_ring (N * m))) /\
            ring_of_int (integer_mod_ring m) (d * d * &l) IN hm
            ==> cohcarrier_diamond (N * m) hn d
                 (cohcarrier_hecke_t (N * m) hn l (ring_module ro) zeta) =
                SND(cohcarrier_h1 (N * m) hn (ring_module ro)) (cl l) zeta)
     ==> ml_h1_eigen (N * m)
           (group_carrier(unit_group(integer_mod_ring (N * m)))) k sp th`,
  let topn = `group_carrier(unit_group(integer_mod_ring N))`
  and gl_t = `general_linear_group (integer_mod_ring m):(int^2^2)group`
  and x_t = `mltw_cosets m (hm:int->bool)`
  and b_t = `gl2_borel_subgroup (integer_mod_ring m) (hm:int->bool)`
  and um_t = `group_carrier(unit_group(integer_mod_ring m))` in
  let xu_t = mk_comb(`mltw_cosets m`,um_t)
  and bu_t = mk_comb(`gl2_borel_subgroup (integer_mod_ring m)`,um_t) in
  let lm_t =
   `product_module (mltw_cosets m (hm:int->bool))
      (\x:int^2^2->bool. ring_module (ro:R ring))`
  and rl_t =
   `mgs_fun_act m (mltw_act m) (mltw_cosets m (hm:int->bool))
    :int^2^2->((int^2^2->bool)->R)->((int^2^2->bool)->R)`
  and u_t =
   `\fn:(int^2^2->bool)->R.
      RESTRICTION (mltw_cosets m (hm:int->bool))
        (\x:int^2^2->bool. (pl:R->A) (fn x))` in
  let h1l_t = list_mk_icomb "ml_h1_coeff"
     [`N:num`; topn; `m:num`; lm_t; rl_t] in
  let xv = mk_var("x",hd(snd(dest_type(hd(snd(dest_type(type_of h1l_t))))))) in
  let heck l x = list_mk_icomb "ml_hecke_coeff"
     [`N:num`; topn; `m:num`; lm_t; rl_t; l; x] in
  let vm_t =
   `product_module (mltw_cosets m (hm:int->bool))
      (\x:int^2^2->bool. ring_module (k:A ring))`
  and rk_t =
   `mgs_fun_act m (mltw_act m) (mltw_cosets m (hm:int->bool))
    :int^2^2->((int^2^2->bool)->A)->((int^2^2->bool)->A)`
  and vmu_t =
   `product_module
      (mltw_cosets m (group_carrier(unit_group(integer_mod_ring m))))
      (\x:int^2^2->bool. ring_module (k:A ring))`
  and rku_t =
   `mgs_fun_act m (mltw_act m)
      (mltw_cosets m (group_carrier(unit_group(integer_mod_ring m))))
    :int^2^2->((int^2^2->bool)->A)->((int^2^2->bool)->A)`
  and topnm = `group_carrier(unit_group(integer_mod_ring (N * m)))`
  and coh_t =
   `cohcarrier_h1 (N * m)
      (group_carrier(unit_group(integer_mod_ring (N * m))))
      (ring_module (k:A ring))` in
  let h1u_t = list_mk_icomb "ml_h1_coeff"
     [`N:num`; topn; `m:num`; vmu_t; rku_t] in
  let yv = mk_var("y",hd(snd(dest_type(hd(snd(dest_type(type_of h1u_t))))))) in
  let qv = mk_var("qs",mk_fun_ty (type_of yv) `:int^2^2->A`) in
  let tl_t = mk_comb(
   `cohcarrier_hecke_t (N * m)
      (group_carrier(unit_group(integer_mod_ring (N * m)))) l
      (ring_module (k:A ring))`,mk_comb(qv,yv)) in
  REPEAT GEN_TAC THEN
  INTRO_TAC "n0 m0 cop pp dvr res fk kp hs sq pw hneq tc psp zc znz clc zeig"
  THEN
  USE_THEN "cop" (LABEL_TAC "cop'" o ONCE_REWRITE_RULE[COPRIME_SYM]) THEN
  MP_TAC(ISPECL [`m:num`; `hm:int->bool`] MLTW_COSETS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["c1"; "c2"; "c3"; "c4"; "c5"] cs)) THEN
  (* the lattice ro[X(hm)] and its reduction *)
  MP_TAC(ISPECL [`m:num`; x_t; `mltw_act m`; `ro:R ring`; `k:A ring`;
                 `pl:R->A`] MLTW_LATTICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["l1"; "l2"; "l3"; "l4"; "l5"; "l6"; "l7"; "l8"] cs)) THEN
  (* Shapiro's isomorphism over ro, and the class x over zeta *)
  MP_TAC(ISPECL [`N:num`; `m:num`; `hm:int->bool`; `hn:int->bool`; x_t;
                 `mltw_act m`; b_t; `ro:R ring`]
    MLSHAP_COEFF_SHAPIRO_BOREL_H_ISO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    (mk_var("ps",mk_fun_ty (type_of xv) `:int^2^2->R`))
    (fun th -> let cs = CONJUNCTS th in
      LABEL_TAC "iso" (el 0 cs) THEN LABEL_TAC "pshom" (el 1 cs) THEN
      LABEL_TAC "pshk" (el 4 cs))) THEN
  USE_THEN "iso" (LABEL_TAC "gi" o
    MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM) THEN
  SUBGOAL_THEN
   (mk_exists(xv,mk_conj(
      list_mk_icomb "IN" [xv; list_mk_icomb "group_carrier"
        [list_mk_icomb "FST" [h1l_t]]],
      mk_eq(mk_comb(mk_var("ps",mk_fun_ty (type_of xv) `:int^2^2->R`),xv),
            `zeta:int^2^2->R`))))
  (X_CHOOSE_THEN xv (CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "xz")))
  THENL
   [USE_THEN "gi" (MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_epimorphism] o
      MATCH_MP GROUP_ISOMORPHISM_IMP_EPIMORPHISM) THEN
    DISCH_THEN(fun eq ->
      USE_THEN "zc" (MP_TAC o REWRITE_RULE[GSYM eq])) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_neg(mk_eq(xv,list_mk_icomb "group_id" [list_mk_icomb "FST" [h1l_t]])))
  (LABEL_TAC "xnz") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "znz" MP_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "xz" (SUBST1_TAC o SYM) THEN
    USE_THEN "pshom" (MATCH_ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN);
    ALL_TAC] THEN
  (* x is an eigenclass with the eigenvalues cl l *)
  SUBGOAL_THEN
   (mk_forall(`l:num`,mk_imp(
      `prime l /\ ~(l IN (sp:num->bool)) /\ ~(l divides N * m)`,
      mk_eq(heck `l:num` xv,
            list_mk_comb(list_mk_icomb "SND" [h1l_t],
                         [`(cl:num->R) l`; xv])))))
  (LABEL_TAC "xeig") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `m:num`; `hm:int->bool`; `l:num`]
      MLTW_SQUARE_UNIT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:int`
      (CONJUNCTS_THEN2 (LABEL_TAC "du") (LABEL_TAC "dh"))) THEN
    USE_THEN "gi" (MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_monomorphism] o
      MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ro:R ring`; `N:num`; topn; `m:num`; lm_t; rl_t;
                     `l:num`] MLCOEFF_HECKE_ENDO) THEN
      ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      USE_THEN "xc" ACCEPT_TAC;
      MP_TAC(ISPECL [`ro:R ring`; `N:num`; topn; `m:num`; lm_t; rl_t]
        MLCOEFF_H1_MODULE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_GEN) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "pshk" (MP_TAC o SPECL [`l:num`; `d:int`; xv]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "xz" SUBST1_TAC THEN
    USE_THEN "zeig" (MP_TAC o SPECL [`l:num`; `d:int`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pshom" (MP_TAC o SPECL [`(cl:num->R) l`; xv] o CONJUNCT2 o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "xz" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  (* the system occurs in k[X(hm)]: the reduction modulo the maximal ideal *)
  SUBGOAL_THEN
   (list_mk_icomb "ml_coeff_eigen"
     [`N:num`; topn; `m:num`; vm_t; rk_t; `sp:num->bool`; `th:num+int->A`])
  (LABEL_TAC "e1") THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL
     [`N:num`; topn; `m:num`; `ro:R ring`; `k:A ring`; `pl:R->A`; lm_t; rl_t;
      vm_t; rk_t; u_t; `cl:num->R`; `sp:num->bool`; `th:num+int->A`; xv]
     ML_COEFF_REDUCE)) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the chain: the system occurs in k[X(all units)] *)
  MP_TAC(ISPECL [`N:num`; `m:num`; `p:num`; `k:A ring`; `sp:num->bool`;
                 `th:num+int->A`; `hm:int->bool`] MLTW_CHAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ml_coeff_eigen] THEN
  DISCH_THEN(X_CHOOSE_THEN yv (CONJUNCTS_THEN2 (LABEL_TAC "yc")
    (CONJUNCTS_THEN2 (LABEL_TAC "ynz") (LABEL_TAC "yeig")))) THEN
  (* the end: Shapiro's map of k[X(all units)] into Hom(Gamma_0(N m), k) *)
  MP_TAC(ISPECL [`m:num`; um_t] MLTW_COSETS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    MAP_EVERY (fun (l,c) -> LABEL_TAC l c)
     (zip ["d1"; "d2"; "d3"; "d4"; "d5"] cs)) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; um_t; topnm; xu_t; `mltw_act m`; bu_t;
                 `k:A ring`] MLSHAP_COEFF_SHAPIRO_BOREL_H) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN CONJ_TAC THENL
     [X_GEN_TAC `u:int` THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`ring_1 (integer_mod_ring m)`; `u:int`] THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_MUL_LID; RING_1; RING_UNIT_IN_CARRIER];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; UNIT_GROUP] THEN
      MESON_TAC[MLTW_UNIT_REDUCE]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN qv (fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "qhom" (el 0 cs) THEN LABEL_TAC "qinj" (el 1 cs) THEN
    LABEL_TAC "qhk" (el 3 cs))) THEN
  SUBGOAL_THEN
   (list_mk_icomb "IN" [mk_comb(qv,yv);
      list_mk_icomb "group_carrier" [list_mk_icomb "FST" [coh_t]]])
  (LABEL_TAC "qc") THENL
   [USE_THEN "qhom" (MATCH_MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    USE_THEN "yc" ACCEPT_TAC;
    ALL_TAC] THEN
  (* the class qs y is the witness *)
  REWRITE_TAC[ml_h1_eigen] THEN EXISTS_TAC (mk_comb(qv,yv)) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "qc" ACCEPT_TAC;
    DISCH_TAC THEN USE_THEN "ynz" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "qinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* the unit class 1 modulo N m (the integer 1 is no element of Z/1) *)
  ABBREV_TAC `d = ring_1 (integer_mod_ring (N * m))` THEN
  SUBGOAL_THEN `d IN group_carrier(unit_group(integer_mod_ring (N * m)))`
  (LABEL_TAC "dc") THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (integer_mod_ring m) (ring_of_int (integer_mod_ring m) d)`
  (LABEL_TAC "dm") THENL
   [MATCH_MP_TAC MLTW_UNIT_REDUCE THEN EXISTS_TAC `N:num` THEN
    USE_THEN "dc" MP_TAC THEN REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "qhk" (MP_TAC o SPECL [`l:num`; `d:int`; yv]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_OF_INT_MUL] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
    MATCH_MP_TAC MLCOEFF_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "hk1")] THEN
  (* the diamond operators of the group of all units are the identity *)
  SUBGOAL_THEN
   (list_mk_icomb "IN" [tl_t;
      list_mk_icomb "group_carrier" [list_mk_icomb "FST" [coh_t]]])
  (LABEL_TAC "tlc") THENL
   [MP_TAC(ISPECL [`k:A ring`; `N * m`; topnm; `l:num`]
      MLLIFT_HECKE_T_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    USE_THEN "qc" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N * m`; `FST(ring_module (k:A ring))`;
                 `SND(ring_module (k:A ring))`; `d:int`; tl_t]
    COHCARRIER_DIAMOND_TOP) THEN
  REWRITE_TAC[PAIR; MODULE_RING_MODULE; MULT_EQ_0] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dtop")] THEN
  USE_THEN "hk1" MP_TAC THEN USE_THEN "dtop" SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "yeig" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "qhom" (MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  ASM_SIMP_TAC[]);;

the_interface := ml_aut_twlower_saved_interface;;
type_invention_error := ml_aut_twlower_saved_tie;;
