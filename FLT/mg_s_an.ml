(* ========================================================================= *)
(* A cusp form that is an eigenform modulo the maximal ideal of a discrete   *)
(* valuation ring gives an eigenclass in the cohomology of the reduction.    *)
(*                                                                           *)
(* Let os be a discrete valuation ring inside the complex numbers with the   *)
(* residue map pl onto the field kf (mgs_res_ring of FLT/mg_s_defs.ml),      *)
(* (xs, a, x0) a torus set modulo m, n prime to m, wt a submodule of the     *)
(* complex functions on xs with a stable os-lattice la whose reduction is    *)
(* the module vm over kf with the action ra (mgs_lattice_reduction), and fw  *)
(* a cusp form of weight 2 on Gamma_0(n m^2) with coefficients in os, first  *)
(* coefficient 1, all PHI(z) in wt, and T_l fw congruent to tl(l) fw modulo  *)
(* the kernel of pl for the primes l outside sp not dividing n m. Then       *)
(*                                                                           *)
(*   MG_S_LEMMA_AN   every system th with th(INL l) = pl(tl l) at these      *)
(*                   primes occurs in H^1(Gamma_0(n), vm) (ml_coeff_eigen).  *)
(*                                                                           *)
(* How the proof goes. Write X for H^1(Gamma_0(n), la), a finitely generated *)
(* module over os with the commuting operators t_l = T_l - tl(l), and Z for  *)
(* H^1(Gamma_0(n), wt). By the proof of ML_COEFF_REDUCE (FLT/                *)
(* ml_aut_coeff.ml), repeated here with a proper submodule in the place of   *)
(* an eigenclass (MGSN_REDUCE_PROPER), it is enough to find a proper         *)
(* submodule of X that contains the multiples by nonunits and all t_l X.     *)
(* Suppose there is none. By Nakayama's lemma every submodule of X that      *)
(* contains all t_l X is X (MGSN_NAKAYAMA_FAMILY). Then every class x of Z   *)
(* that is a finite sum of complex multiples of classes from X has this      *)
(* property: a submodule n of Z over os, stable under the t_l, that holds    *)
(* all t_l x holds x (MGSN_COINVARIANT_SPAN, from NOETHERIAN_MODULE_         *)
(* COMMUTING_FAMILY_COINVARIANTS for one multiple of the image of X, and a   *)
(* direct argument for sums). Every class of Z is such a sum                 *)
(* (MGSN_BASE_CHANGE): Gamma_0(n) is finitely generated; the coordinates of  *)
(* the values of a cocycle at generators lie in the span over os of a finite *)
(* set of complex numbers that is independent over os                        *)
(* (MGSN_INDEPENDENT_SPAN); the sums of multiples of lattice vectors by      *)
(* these numbers form a stable subgroup, so it holds all values of the       *)
(* cocycle; the components of the values are unique, hence cocycles with     *)
(* values in la. Take for n the classes of the cocycles of the cusp forms    *)
(* with PHI in wt whose coefficients lie in the kernel of pl: it is a        *)
(* submodule over os, stable under the T_l (MG_S_B_HECKE and the formula for *)
(* the coefficients of T_l G), and it holds t_l of the class of fw by the    *)
(* hypothesis. So the class of fw is the class of such a form G; then        *)
(* fw = G (MG_S_B_NONZERO), and the first coefficient 1 of fw would lie in   *)
(* the kernel of pl.                                                         *)
(*                                                                           *)
(* The sections 1 to 5 are general. No new constant.                         *)
(*                                                                           *)
(* Loading. The one needs line brings FLT/mg_s_class.ml, whose own           *)
(* needs block reads every chain as its own fresh load does. The text of     *)
(* this file is read under prioritize_num with every numeral typed and       *)
(* type_invention_error on; the interface and the flag are restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

let mg_s_an_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_class.ml";;
type_invention_error := mg_s_an_saved_tie;;

let mg_s_an_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* 1. Modules over a subring.                                                *)
(* ------------------------------------------------------------------------- *)

let MGSN_SUBRING_CARRIER = prove
 (`!(r:A ring) h a.
        h subring_of r /\ a IN ring_carrier(subring_generated r h)
        ==> a IN h /\ a IN ring_carrier r`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [subring_of]) THEN
  SET_TAC[]);;

let MGSN_SUBRING_MODULE = prove
 (`!(r:A ring) h (M:B group#(A->B->B)).
        h subring_of r /\ module r M
        ==> module (subring_generated r h) M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `h:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `h:A->bool`] MGSN_SUBRING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "car") THEN
  UNDISCH_TAC `module (r:A ring) (G:B group,e:A->B->B)` THEN
  REWRITE_TAC[module_def; CONJUNCT2 SUBRING_GENERATED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let MGSN_SUBRING_GROUP_MODULE = prove
 (`!(r:A ring) h (G:K group) (M:B group#(A->B->B)) (act:K->B->B).
        h subring_of r /\ group_module r G M act
        ==> group_module (subring_generated r h) G M act`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `h:A->bool`] MGSN_SUBRING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "car") THEN
  ASM_SIMP_TAC[MGSN_SUBRING_MODULE] THEN
  X_GEN_TAC `gk:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `gk:K`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN ASM_MESON_TAC[]);;

let MGSN_SUBRING_SUBMODULE = prove
 (`!(r:A ring) h (M:B group#(A->B->B)) s.
        h subring_of r /\ submodule r M s
        ==> submodule (subring_generated r h) M s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `h:A->bool`] MGSN_SUBRING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2. The reduction of a lattice with a proper submodule of H^1 in the place *)
(* of an eigenclass: the statement and the proof of ML_COEFF_REDUCE          *)
(* (FLT/ml_aut_coeff.ml), which uses its eigenclass only to make the         *)
(* proper submodule zs of H^1 of the lattice that contains the multiples by  *)
(* nonunits and the images of the T_l - c(l).                                *)
(* ------------------------------------------------------------------------- *)

let MGSN_REDUCE_PROPER = prove
 (`!N (H:int->bool) m (ro:R ring) (k:A ring) (pl:R->A)
   (lm:C group#(R->C->C)) (rhol:int^2^2->C->C)
   (vm:B group#(A->B->B)) (rho:int^2^2->B->B) (u:C->B) (c:num->R)
   (sp:num->bool) (th:num+int->A) zs.
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     ~(m = 0) /\ coprime(N,m) /\ DVR ro /\ residue_map (ro,k) pl /\ field k /\
     ml_coeff_module ro m lm rhol /\ ml_coeff_module k m vm rho /\
     (?b. FINITE b /\ module_basis ro lm b) /\
     group_homomorphism (FST lm,FST vm) u /\
     IMAGE u (group_carrier(FST lm)) = group_carrier(FST vm) /\
     (!a y. a IN ring_carrier ro /\ y IN group_carrier(FST lm)
            ==> u(SND lm a y) = SND vm (pl a) (u y)) /\
     (!s y. s IN group_carrier(general_linear_group (integer_mod_ring m)) /\
            y IN group_carrier(FST lm)
            ==> u(rhol s y) = rho s (u y)) /\
     (!y. y IN group_carrier(FST lm)
          ==> (u y = group_id(FST vm) <=>
               ?a z. a IN ring_kernel (ro,k) pl /\
                     z IN group_carrier(FST lm) /\ y = SND lm a z)) /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
          ==> c l IN ring_carrier ro /\ pl(c l) = th(INL l)) /\
     submodule ro (ml_h1_coeff N H m lm rhol) zs /\
     ~(zs = group_carrier(FST(ml_h1_coeff N H m lm rhol))) /\
     (!a y. a IN ring_carrier ro /\ ~(ring_unit ro a) /\
            y IN group_carrier(FST(ml_h1_coeff N H m lm rhol))
            ==> SND(ml_h1_coeff N H m lm rhol) a y IN zs) /\
     (!l y. prime l /\ ~(l IN sp) /\ ~(l divides N * m) /\
            y IN group_carrier(FST(ml_h1_coeff N H m lm rhol))
            ==> group_div (FST(ml_h1_coeff N H m lm rhol))
                 (ml_hecke_coeff N H m lm rhol l y)
                 (SND(ml_h1_coeff N H m lm rhol) (c l) y) IN zs)
     ==> ml_coeff_eigen N H m vm rho sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "usm") (CONJUNCTS_THEN2 (LABEL_TAC "ueq")
         (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 (LABEL_TAC "eig")
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "zsm")
             (LABEL_TAC "zst")))))))))))))))))))) THEN
  (* The ring: homomorphism, the maximal ideal, a uniformizer. *)
  MP_TAC(ISPECL [`ro:R ring`; `k:A ring`; `pl:R->A`]
    MLCOEFF_DVR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "kerpl")
     (X_CHOOSE_THEN `unif:R` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "undiv")))))))))) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier ro ==> (pl:R->A) a IN ring_carrier k) /\
    (!d. d IN ring_carrier k
         ==> ?a. a IN ring_carrier ro /\ (pl:R->A) a = d) /\
    ring_epimorphism (ro,k) pl`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `residue_map (ro:R ring,k:A ring) pl` THEN
    SIMP_TAC[residue_map; ring_epimorphism] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* The module vm as a module over ro; u as a homomorphism over ro. *)
  SUBGOAL_THEN
   `ml_coeff_module ro m
     (restrict_scalars (pl:R->A) (vm:B group#(A->B->B))) rho`
  ASSUME_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[GSYM ml_coeff_module];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism ro (general_linear_group (integer_mod_ring m))
     (lm:C group#(R->C->C),
      restrict_scalars (pl:R->A) (vm:B group#(A->B->B)))
     (rhol:int^2^2->C->C,rho:int^2^2->B->B) (u:C->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                RESTRICT_SCALARS] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module ro (lm:C group#(R->C->C)) /\ module k (vm:B group#(A->B->B)) /\
    module ro (restrict_scalars (pl:R->A) vm)`
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_coeff_module])) THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module ro (lm:C group#(R->C->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
    EXISTS_TAC `b:C->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finitely_generated_module k (vm:B group#(A->B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `k:A ring`; `pl:R->A`;
                   `vm:B group#(A->B->B)`]
      FINITELY_GENERATED_MODULE_OF_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `lm:C group#(R->C->C)`;
      `restrict_scalars (pl:R->A) (vm:B group#(A->B->B))`; `u:C->B`]
      FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; RESTRICT_SCALARS] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module_homomorphism]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* u at the level of the lattice: onto, the kernel is unif times lm. *)
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(vm:B group#(A->B->B)))
        ==> ?y. y IN group_carrier(FST(lm:C group#(R->C->C))) /\
                (u:C->B) y = z`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (u:C->B) (group_carrier(FST(lm:C group#(R->C->C)))) =
      group_carrier(FST(vm:B group#(A->B->B)))` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(lm:C group#(R->C->C))) /\
        (u:C->B) y = group_id(FST(vm:B group#(A->B->B)))
        ==> ?z. z IN group_carrier(FST lm) /\ SND lm (unif:R) z = y`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:C` THEN STRIP_TAC THEN
    USE_THEN "ker" (MP_TAC o SPEC `p:C`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["ker"] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:R` (X_CHOOSE_THEN `z:C`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "undiv" (MP_TAC o SPEC `a:R`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["undiv"] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:R` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SND (lm:C group#(R->C->C)) (d:R) (z:C)` THEN
    MP_TAC(ISPECL [`ro:R ring`; `lm:C group#(R->C->C)`] MODULE_SMUL_GEN) THEN
    MP_TAC(ISPECL [`ro:R ring`; `lm:C group#(R->C->C)`]
      MODULE_MUL_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The modules H^1(lm) over ro and H^1(vm) over k. *)
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`;
                 `lm:C group#(R->C->C)`; `rhol:int^2^2->C->C`]
    MLCOEFF_H1_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_H1_NOETHERIAN) THEN
  ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `k:A ring`; `pl:R->A`;
                 `ml_h1_coeff N H m (vm:B group#(A->B->B)) rho`]
    MODULE_RESTRICT_SCALARS_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`;
                 `ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol`]
    MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(zs:((int^2^2->C)->bool)->bool) subgroup_of
    FST(ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule ro (ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol) zs` THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. submodule ro
         (restrict_scalars (pl:R->A)
           (ml_h1_coeff N H m (vm:B group#(A->B->B)) rho)) n
        ==> submodule k (ml_h1_coeff N H m vm rho) n`
  (LABEL_TAC "subk") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `k:A ring`; `pl:R->A`;
      `ml_h1_coeff N H m (vm:B group#(A->B->B)) rho`;
      `n:((int^2^2->B)->bool)->bool`] SUBMODULE_RESTRICT_SCALARS_EPI) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The map induced by u on H^1, in terms of H^1(vm). *)
  MP_TAC(ISPECL
   [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`; `lm:C group#(R->C->C)`;
    `restrict_scalars (pl:R->A) (vm:B group#(A->B->B))`;
    `rhol:int^2^2->C->C`; `rho:int^2^2->B->B`; `u:C->B`]
    MLCOEFF_H1_MAP_COEFF) THEN
  ASM_REWRITE_TAC[MLCOEFF_COEFF_RESTRICT_SCALARS] THEN
  DISCH_THEN(LABEL_TAC "uhom") THEN
  USE_THEN "uhom" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  REWRITE_TAC[RESTRICT_SCALARS] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "uin" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "udiv" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "usmul" (el 5 (CONJUNCTS th))) THEN
  USE_THEN "uhom" (MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  REWRITE_TAC[RESTRICT_SCALARS] THEN DISCH_TAC THEN
  (* A class that dies in H^1(vm) is a multiple of unif, so lies in zs. *)
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(ml_h1_coeff N H m (lm:C group#(R->C->C))
                                 rhol)) /\
        hcoh_h1_map
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         (restrict_scalars (pl:R->A) (vm:B group#(A->B->B)))
         (ml_red_act m rho) (u:C->B) y =
        group_id(FST(ml_h1_coeff N H m vm rho))
        ==> y IN zs`
  (LABEL_TAC "kz") THENL
   [X_GEN_TAC `y:(int^2^2->C)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`; `lm:C group#(R->C->C)`;
      `rhol:int^2^2->C->C`;
      `restrict_scalars (pl:R->A) (vm:B group#(A->B->B))`;
      `rho:int^2^2->B->B`; `u:C->B`; `unif:R`; `b:C->bool`;
      `y:(int^2^2->C)->bool`] MLCOEFF_REDUCE_KERNEL) THEN
    ASM_REWRITE_TAC[MLCOEFF_COEFF_RESTRICT_SCALARS; RESTRICT_SCALARS] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:(int^2^2->C)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "zsm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The eigenvector in the image of H^1(lm) in H^1(vm). *)
  MP_TAC(ISPECL
   [`k:A ring`; `ml_h1_coeff N H m (vm:B group#(A->B->B)) rho`;
    `ml_hecke_coeff N H m (vm:B group#(A->B->B)) rho`;
    `\l. (th:num+int->A) (INL l)`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides N * m)}`;
    `IMAGE
      (hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
        (restrict_scalars (pl:R->A) (vm:B group#(A->B->B)))
        (ml_red_act m rho) (u:C->B))
      (group_carrier(FST(ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol)))`;
    `IMAGE
      (hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
        (restrict_scalars (pl:R->A) (vm:B group#(A->B->B)))
        (ml_red_act m rho) (u:C->B))
      (zs:((int^2^2->C)->bool)->bool)`]
    MODULE_COMMUTING_FAMILY_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ml_coeff_eigen; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:(int^2^2->B)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:(int^2^2->C)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    USE_THEN "uin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLCOEFF_HECKE_ENDO THEN ASM_REWRITE_TAC[];
      USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["eig"] [] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`l:num`; `l':num`; `w:(int^2^2->B)->bool`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l':num`] MLCOEFF_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLCOEFF_HECKE_COMMUTE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THENL
   [USE_THEN "subk" MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`ro:R ring`; `ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol`;
      `restrict_scalars (pl:R->A)
        (ml_h1_coeff N H m (vm:B group#(A->B->B)) rho)`;
      `hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
        (restrict_scalars (pl:R->A) (vm:B group#(A->B->B)))
        (ml_red_act m rho) (u:C->B)`] SUBMODULE_GROUP_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[group_image; RESTRICT_SCALARS];
    USE_THEN "subk" MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol` THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC
     `~((zs:((int^2^2->C)->bool)->bool) =
        group_carrier
         (FST(ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol)))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y0:(int^2^2->C)->bool` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`FST(ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol)`;
      `FST(ml_h1_coeff N H m (vm:B group#(A->B->B)) rho)`;
      `hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
        (restrict_scalars (pl:R->A) (vm:B group#(A->B->B)))
        (ml_red_act m rho) (u:C->B)`;
      `zs:((int^2^2->C)->bool)->bool`; `y0:(int^2^2->C)->bool`]
      GROUP_HOMOMORPHISM_KERNEL_IN_SUBGROUP_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Stability: T_l maps the image of H^1(lm) into itself, and T_l - th(l)  *)
  (* maps it into the image of zs.                                           *)
  MAP_EVERY X_GEN_TAC [`l:num`; `w:(int^2^2->B)->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(int^2^2->C)->bool`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["eig"] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`; `lm:C group#(R->C->C)`;
    `restrict_scalars (pl:R->A) (vm:B group#(A->B->B))`;
    `rhol:int^2^2->C->C`; `rho:int^2^2->B->B`; `u:C->B`; `l:num`;
    `z:(int^2^2->C)->bool`] MLCOEFF_HECKE_NATURAL) THEN
  ASM_REWRITE_TAC[MLCOEFF_COEFF_RESTRICT_SCALARS] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`;
                 `lm:C group#(R->C->C)`; `rhol:int^2^2->C->C`; `l:num`]
    MLCOEFF_HECKE_ENDO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(int^2^2->C)->bool` o CONJUNCT1 o
    MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SND (ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol) ((c:num->R) l) z IN
    group_carrier(FST(ml_h1_coeff N H m lm rhol))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "usmul" (fun th ->
    MLCOEFF_ASM_SIMP_TAC ["usmul"; "udiv"] [GSYM th]) THEN
  USE_THEN "udiv" (fun th ->
    MLCOEFF_ASM_SIMP_TAC ["usmul"; "udiv"] [GSYM th]) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "zst" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 3. Nakayama's lemma for a family of maps, and sums of images.             *)
(* ------------------------------------------------------------------------- *)

(* Over a local ring, for a finitely generated module: if every submodule    *)
(* that contains the multiples by nonunits and the images of a family of     *)
(* maps is the whole module, so is every submodule that contains the images. *)
let MGSN_NAKAYAMA_FAMILY = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (s:I->B->B) (ix:I->bool).
        local_ring r /\ module r M /\ finitely_generated_module r M /\
        (!z. submodule r M z /\
             (!a y. a IN ring_carrier r /\ ~(ring_unit r a) /\
                    y IN group_carrier(FST M)
                    ==> SND M a y IN z) /\
             (!i y. i IN ix /\ y IN group_carrier(FST M) ==> s i y IN z)
             ==> z = group_carrier(FST M))
        ==> !q. submodule r M q /\
                (!i y. i IN ix /\ y IN group_carrier(FST M) ==> s i y IN q)
                ==> q = group_carrier(FST M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "all")))) THEN
  X_GEN_TAC `q:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qs")) THEN
  ABBREV_TAC
   `jm = module_ideal_product r (M:B group#(A->B->B))
           {a | a IN ring_carrier r /\ ~ring_unit r a}
           (group_carrier(FST M))` THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) (jm:B->bool) /\
    ring_ideal r {a:A | a IN ring_carrier r /\ ~ring_unit r a}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
    EXPAND_TAC "jm" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `q:B->bool`;
                 `jm:B->bool`] SUBMODULE_GROUP_SETMUL_SUPERSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sup1") (LABEL_TAC "sup2")) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `q:B->bool`] MODULE_NAKAYAMA_LOCAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "all" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `q:B->bool`; `jm:B->bool`] SUBMODULE_GROUP_SETMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "sup2" MATCH_MP_TAC THEN EXPAND_TAC "jm" THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `{a:A | a IN ring_carrier r /\ ~ring_unit r a}`;
      `group_carrier(FST(M:B group#(A->B->B)))`; `a:A`; `y:B`]
     MODULE_IDEAL_PRODUCT_INC) THEN
    ASM_REWRITE_TAC[PAIR; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`i:I`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "sup1" MATCH_MP_TAC THEN USE_THEN "qs" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The subgroup laws of a submodule.                                         *)
let MGSN_SUBMODULE_GROUP = prove
 (`!(r:A ring) (N:C group#(A->C->C)) h.
        submodule r N h
        ==> (!y. y IN h ==> y IN group_carrier(FST N)) /\
            group_id(FST N) IN h /\
            (!y. y IN h ==> group_inv (FST N) y IN h) /\
            (!y z. y IN h /\ z IN h ==> group_mul (FST N) y z IN h)`,
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN MESON_TAC[]);;

(* The sum of two submodules that are stable under a family of               *)
(* endomorphisms is a stable submodule.                                      *)
let MGSN_STABLE_SETMUL = prove
 (`!(r:A ring) (N:C group#(A->C->C)) (t:I->C->C) (ix:I->bool) p q.
        module r N /\
        (!i. i IN ix ==> module_homomorphism r (N,N) (t i)) /\
        submodule r N p /\ (!i y. i IN ix /\ y IN p ==> t i y IN p) /\
        submodule r N q /\ (!i y. i IN ix /\ y IN q ==> t i y IN q)
        ==> submodule r N (group_setmul (FST N) p q) /\
            (!i y. i IN ix /\ y IN group_setmul (FST N) p q
                   ==> t i y IN group_setmul (FST N) p q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "homt")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ps")
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qs")))))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                   `SND(N:C group#(A->C->C))`; `p:C->bool`; `q:C->bool`]
      SUBMODULE_GROUP_SETMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `y:C`] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y1:C` (X_CHOOSE_THEN `y2:C`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`(t:I->C->C) i y1`; `(t:I->C->C) i y2`] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ps" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "qs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `N:C group#(A->C->C)`;
                   `(t:I->C->C) i`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `p:C->bool`]
      MGSN_SUBMODULE_GROUP) THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `q:C->bool`]
      MGSN_SUBMODULE_GROUP) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* Let M be a noetherian module with a commuting family s of endomorphisms   *)
(* such that every submodule containing all s i M is M, and N a module with  *)
(* a family t of endomorphisms. Then the classes x of N with the following   *)
(* property hold 0, are closed under sums and hold the images of all         *)
(* homomorphisms j of M into N with j o s i = t i o j: every submodule n of  *)
(* N, stable under the t i, that holds all t i x holds x. (The class x lies  *)
(* in a stable submodule yy of N for which this is so for all of its         *)
(* elements; for the image of j it is the theorem NOETHERIAN_MODULE_         *)
(* COMMUTING_FAMILY_COINVARIANTS at the preimage of n, and for the sum of    *)
(* yy1 and yy2 one passes to n + yy2 first.)                                 *)
let MGSN_COINVARIANT_SPAN = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (N:C group#(A->C->C)) (s:I->B->B)
    (t:I->C->C) (ix:I->bool).
        module r M /\ noetherian_module r M /\ module r N /\
        (!i. i IN ix ==> module_homomorphism r (M,M) (s i)) /\
        (!i j x. i IN ix /\ j IN ix /\ x IN group_carrier(FST M)
                 ==> s i (s j x) = s j (s i x)) /\
        (!i. i IN ix ==> module_homomorphism r (N,N) (t i)) /\
        (!q. submodule r M q /\
             (!i y. i IN ix /\ y IN group_carrier(FST M) ==> s i y IN q)
             ==> q = group_carrier(FST M))
        ==> ?z0. group_id(FST N) IN z0 /\
                 (!x y. x IN z0 /\ y IN z0 ==> group_mul (FST N) x y IN z0) /\
                 (!j x. module_homomorphism r (M,N) j /\
                        (!i y. i IN ix /\ y IN group_carrier(FST M)
                               ==> j (s i y) = t i (j y)) /\
                        x IN group_carrier(FST M)
                        ==> j x IN z0) /\
                 (!n x. x IN z0 /\ submodule r N n /\
                        (!i y. i IN ix /\ y IN n ==> t i y IN n) /\
                        (!i. i IN ix ==> t i x IN n)
                        ==> x IN n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "homs")
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") (CONJUNCTS_THEN2 (LABEL_TAC "homt")
      (LABEL_TAC "all"))))))) THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> (!y. y IN group_carrier(FST N)
                 ==> (t:I->C->C) i y IN
                     group_carrier(FST(N:C group#(A->C->C)))) /\
            t i (group_id(FST N)) = group_id(FST N) /\
            (!y z. y IN group_carrier(FST N) /\ z IN group_carrier(FST N)
                   ==> t i (group_mul (FST N) y z) =
                       group_mul (FST N) (t i y) (t i z)) /\
            (!y. y IN group_carrier(FST N)
                 ==> t i (group_inv (FST N) y) = group_inv (FST N) (t i y))`
  (LABEL_TAC "tf") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `N:C group#(A->C->C)`;
                   `(t:I->C->C) i`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> !y. y IN group_carrier(FST M)
                ==> (s:I->B->B) i y IN
                    group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "sin") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(s:I->B->B) i`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{x:C | ?yy. submodule r (N:C group#(A->C->C)) yy /\
               (!i y. i IN ix /\ y IN yy ==> (t:I->C->C) i y IN yy) /\
               (!n. submodule r N n /\
                    (!i y. i IN ix /\ y IN n ==> t i y IN n)
                    ==> !y. y IN yy /\ (!i. i IN ix ==> t i y IN n)
                            ==> y IN n) /\
               x IN yy}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [(* The trivial submodule. *)
    EXISTS_TAC `{group_id(FST(N:C group#(A->C->C)))}` THEN
    REWRITE_TAC[IN_SING] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `FST(N:C group#(A->C->C))`;
                     `SND(N:C group#(A->C->C))`] SUBMODULE_TRIVIAL) THEN
      ASM_REWRITE_TAC[PAIR];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "tf" (MP_TAC o SPEC `i:I`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["tf"] [] THEN SIMP_TAC[];
      X_GEN_TAC `n:C->bool` THEN STRIP_TAC THEN X_GEN_TAC `y:C` THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `n:C->bool`]
        MGSN_SUBMODULE_GROUP) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC; ALL_TAC;
    (* The property of the elements. *)
    MAP_EVERY X_GEN_TAC [`n:C->bool`; `x:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `yy:C->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "gy") ASSUME_TAC))))
     STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "gy" (MP_TAC o SPEC `n:C->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THENL
   [ALL_TAC;
    (* The image of a homomorphism that commutes with the families. *)
    MAP_EVERY X_GEN_TAC [`j:B->C`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "jt") ASSUME_TAC)) THEN
    EXISTS_TAC `IMAGE (j:B->C) (group_carrier(FST(M:B group#(A->B->B))))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                     `SND(M:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
      ASM_REWRITE_TAC[PAIR];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `i:I` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "jt" (MP_TAC o SPECL [`i:I`; `y:B`]) THEN
      MLCOEFF_ASM_REWRITE_TAC ["jt"] [] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      USE_THEN "sin" (MP_TAC o SPEC `i:I`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["sin"] [] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC;
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC] THEN
    X_GEN_TAC `n:C->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nst")) THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "ty") THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `s:I->B->B`;
                   `ix:I->bool`]
      NOETHERIAN_MODULE_COMMUTING_FAMILY_COINVARIANTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{z:B | z IN group_carrier(FST(M:B group#(A->B->B))) /\
             (j:B->C) z IN n}`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE_GEN THEN
        EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`i:I`; `z:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [USE_THEN "sin" (MP_TAC o SPEC `i:I`) THEN
          MLCOEFF_ASM_REWRITE_TAC ["sin"] [] THEN
          DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "jt" (MP_TAC o SPECL [`i:I`; `z:B`]) THEN
          MLCOEFF_ASM_REWRITE_TAC ["jt"] [] THEN
          DISCH_THEN SUBST1_TAC THEN USE_THEN "nst" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]];
        X_GEN_TAC `q:B->bool` THEN STRIP_TAC THEN
        USE_THEN "all" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "sin" (MP_TAC o SPEC `i:I`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["sin"] [] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "jt" (MP_TAC o SPECL [`i:I`; `y:B`]) THEN
      MLCOEFF_ASM_REWRITE_TAC ["jt"] [] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "ty" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC]] THEN
  (* The sum of two such submodules. *)
  MAP_EVERY X_GEN_TAC [`x1:C`; `x2:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `y1:C->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s1")
       (CONJUNCTS_THEN2 (LABEL_TAC "g1") ASSUME_TAC))))
   (X_CHOOSE_THEN `y2:C->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "s2")
       (CONJUNCTS_THEN2 (LABEL_TAC "g2") ASSUME_TAC))))) THEN
  EXISTS_TAC `group_setmul (FST(N:C group#(A->C->C))) y1 y2` THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `t:I->C->C`;
                 `ix:I->bool`; `y1:C->bool`; `y2:C->bool`]
    MGSN_STABLE_SETMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`x1:C`; `x2:C`] THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `n:C->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nst")) THEN
  X_GEN_TAC `y:C` THEN REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:C` (X_CHOOSE_THEN `p2:C`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
  DISCH_THEN(LABEL_TAC "ty") THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `n:C->bool`]
    MGSN_SUBMODULE_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `y1:C->bool`]
    MGSN_SUBMODULE_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `y2:C->bool`]
    MGSN_SUBMODULE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c2") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "i2") (LABEL_TAC "m2")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cn") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "in") (LABEL_TAC "mn")))) THEN
  SUBGOAL_THEN
   `p1 IN group_carrier(FST(N:C group#(A->C->C))) /\
    p2 IN group_carrier(FST N) /\
    group_inv (FST N) p2 IN y2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "c1" MATCH_MP_TAC; USE_THEN "c2" MATCH_MP_TAC;
      USE_THEN "i2" MATCH_MP_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* The first summand lies in n + y2. *)
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `t:I->C->C`;
                 `ix:I->bool`; `n:C->bool`; `y2:C->bool`]
    MGSN_STABLE_SETMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REMOVE_THEN "g1" (MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(MP_TAC o SPEC `p1:C`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`(t:I->C->C) i (group_mul (FST(N:C group#(A->C->C))) p1 p2)`;
      `(t:I->C->C) i (group_inv (FST(N:C group#(A->C->C))) p2)`] THEN
    USE_THEN "tf" (MP_TAC o SPEC `i:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["tf"] [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "tm") (K ALL_TAC)))) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "ty" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "s2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST(N:C group#(A->C->C)))
        ((t:I->C->C) i (group_mul (FST N) p1 p2))
        (t i (group_inv (FST N) p2)) =
      t i (group_mul (FST N) (group_mul (FST N) p1 p2)
                     (group_inv (FST N) p2))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "tm" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      AP_TERM_TAC THEN GROUP_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:C` (X_CHOOSE_THEN `w:C`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN
   `v IN group_carrier(FST(N:C group#(A->C->C))) /\
    w IN group_carrier(FST N) /\
    group_mul (FST N) w p2 IN y2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cn" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "c2" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "m2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The rest w p2 lies in y2 and its images lie in n. *)
  REMOVE_THEN "g2" (MP_TAC o SPEC `n:C->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `group_mul (FST(N:C group#(A->C->C))) w p2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "tf" (MP_TAC o SPEC `i:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["tf"] [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2
      (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "tm") (LABEL_TAC "ti")))) THEN
    SUBGOAL_THEN
     `(t:I->C->C) i (group_mul (FST N) w p2) =
      group_mul (FST(N:C group#(A->C->C)))
        (group_inv (FST N) (t i v))
        (t i (group_mul (FST N) (group_mul (FST N) v w) p2))`
    SUBST1_TAC THENL
     [REMOVE_THEN "ti" (fun th ->
        MLCOEFF_ASM_SIMP_TAC ["tf"; "tm"] [GSYM th]) THEN
      REMOVE_THEN "tm" (fun th ->
        MLCOEFF_ASM_SIMP_TAC ["tf"] [GSYM th; GROUP_MUL; GROUP_INV]) THEN
      AP_TERM_TAC THEN GROUP_TAC;
      USE_THEN "mn" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "in" MATCH_MP_TAC THEN USE_THEN "nst" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ty" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST N) (group_mul (FST N) v w) p2 =
    group_mul (FST(N:C group#(A->C->C))) v (group_mul (FST N) w p2)`
  SUBST1_TAC THENL
   [GROUP_TAC; USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 4. The complex functions on a set: finite sums in subgroups and in        *)
(* submodules over a subring, the coordinates in a finite basis.             *)
(* ------------------------------------------------------------------------- *)

let MGSN_FUN_MODULE = prove
 (`!(xs:P->bool).
        module complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) /\
        abelian_group
          (FST(product_module xs (\x:P. ring_module complex_ring)))`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[MODULE_IMP_ABELIAN_GROUP_GEN] THEN
  MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE]);;

let MGSN_SUBGROUP_VSUM = prove
 (`!(xs:P->bool) h (fam:I->P->complex) s.
        h subgroup_of
          FST(product_module xs (\x:P. ring_module complex_ring)) /\
        FINITE s /\ (!i. i IN s ==> fam i IN h)
        ==> RESTRICTION xs (\x. vsum s (\i. fam i x)) IN h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `RESTRICTION xs (\x:P. (fam:I->P->complex) j x + vsum s (\i. fam i x)) =
    group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
      (fam j) (RESTRICTION xs (\x. vsum s (\i. fam i x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Combinations with coefficients in a subring stay in a submodule over it.  *)
let MGSN_LATTICE_VSUM = prove
 (`!(xs:P->bool) os la (rho:I->complex) (fam:I->P->complex) s.
        os subring_of complex_ring /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        FINITE s /\ (!i. i IN s ==> rho i IN os /\ fam i IN la)
        ==> RESTRICTION xs (\x. vsum s (\i. rho i * fam i x)) IN la`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm")) STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `la:(P->complex)->bool`;
    `\i:I. SND(product_module xs (\x:P. ring_module complex_ring))
            ((rho:I->complex) i) ((fam:I->P->complex) i)`;
    `s:I->bool`] MGSN_SUBGROUP_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN USE_THEN "sm" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* A finite sum in a subgroup of the functions, at a point.                  *)
let MGSN_GROUP_SUM_AT = prove
 (`!(xs:P->bool) h (bs:I->bool) (f:I->P->complex) x.
        h subgroup_of
          FST(product_module xs (\x:P. ring_module complex_ring)) /\
        FINITE bs /\ (!i. i IN bs ==> f i IN h) /\ x IN xs
        ==> group_sum
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) h)
             bs f x =
            vsum bs (\i. f i x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(product_module xs (\x:P. ring_module complex_ring))`;
    `h:(P->complex)->bool`; `bs:I->bool`; `f:I->P->complex`]
   GROUP_SUM_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[MGSN_FUN_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!i. i IN bs
        ==> (f:I->P->complex) i IN
            group_carrier
             (FST(product_module xs (\x:P. ring_module complex_ring)))`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `FINITE(bs:I->bool)` THEN
  SPEC_TAC(`bs:I->bool`,`t:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `t:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  MP_TAC(ISPECL
   [`FST(product_module xs (\x:P. ring_module complex_ring))`;
    `j:I`; `t:I->bool`; `f:I->P->complex`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[MGSN_FUN_MODULE; FINITE_RESTRICT] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
  USE_THEN "ih" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let MGSN_GROUP_SUM_IN = prove
 (`!(xs:P->bool) h (bs:I->bool) (f:I->P->complex).
        group_sum
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) h)
         bs f IN
        group_carrier
         (FST(product_module xs (\x:P. ring_module complex_ring)))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(SET_RULE `!s. (x:A) IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC
   `group_carrier
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) h)` THEN
  REWRITE_TAC[GROUP_SUM; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;

(* A finite basis bs, over a ring r of complex numbers, of a subgroup h of   *)
(* the functions that is a module over r: the elements of h are the          *)
(* combinations of bs with coefficients in r, pointwise, and a combination   *)
(* that vanishes has the coefficients 0.                                     *)
let MGSN_BASIS_COORDINATES = prove
 (`!(r:complex ring) (xs:P->bool) h bs.
        module r
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) h,
          SND(product_module xs (\x:P. ring_module complex_ring))) /\
        h subgroup_of
          FST(product_module xs (\x:P. ring_module complex_ring)) /\
        FINITE bs /\
        module_basis r
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) h,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs
        ==> (!b. b IN bs ==> b IN h) /\
            (!y. y IN h
                 ==> ?k. (!b. b IN bs ==> k b IN ring_carrier r) /\
                         !x. x IN xs ==> y x = vsum bs (\b. k b * b x)) /\
            (!k. (!b. b IN bs ==> k b IN ring_carrier r) /\
                 Cx(&0) IN ring_carrier r /\
                 (!x. x IN xs ==> vsum bs (\b. k b * b x) = Cx(&0))
                 ==> !b. b IN bs ==> k b = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) h) =
    (h:(P->complex)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!b:P->complex. b IN bs ==> b IN h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN h
          ==> SND(product_module xs (\x:P. ring_module complex_ring)) a b
              IN (h:(P->complex)->bool)`
  (LABEL_TAC "sm") THENL
   [MP_TAC(ISPECL
     [`r:complex ring`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) h,
        SND(product_module xs (\x:P. ring_module complex_ring)))`]
     MODULE_SMUL_GEN) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. (!b. b IN bs ==> k b IN ring_carrier r) /\ x IN xs
          ==> group_sum
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) h)
               bs
               (\b. SND(product_module xs (\x:P. ring_module complex_ring))
                       (k b) b) x =
              vsum bs (\b:P->complex. k b * b x)`
  (LABEL_TAC "comb") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`xs:P->bool`; `h:(P->complex)->bool`; `bs:(P->complex)->bool`;
      `\b:P->complex.
          SND(product_module xs (\x:P. ring_module complex_ring))
             ((k:(P->complex)->complex) b) b`; `x:P`] MGSN_GROUP_SUM_AT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `b:P->complex` THEN DISCH_TAC THEN
      USE_THEN "sm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:P->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:P->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:complex ring`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) h,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `bs:(P->complex)->bool`; `w:P->complex`] MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:(P->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `k:(P->complex)->complex` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    USE_THEN "comb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `k:(P->complex)->complex` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:complex ring`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) h,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `bs:(P->complex)->bool`; `k:(P->complex)->complex`;
    `\b:P->complex. Cx(&0)`] MODULE_BASIS_COORDINATES_UNIQUE) THEN
  REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
  REWRITE_TAC[MGSN_GROUP_SUM_IN] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  USE_THEN "comb" (MP_TAC o SPECL [`k:(P->complex)->complex`; `x:P`]) THEN
  USE_THEN "comb" (MP_TAC o SPECL [`\b:P->complex. Cx(&0)`; `x:P`]) THEN
  MLCOEFF_ASM_REWRITE_TAC ["comb"] [] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]);;

(* ------------------------------------------------------------------------- *)
(* 5. Base change of H^1 from a lattice to the complex functions.            *)
(* ------------------------------------------------------------------------- *)

let MGSN_SUBRING_COMPLEX = prove
 (`!os. os subring_of complex_ring
        ==> Cx(&0) IN os /\ Cx(&1) IN os /\
            (!x. x IN os ==> --x IN os) /\
            (!x y. x IN os /\ y IN os ==> x + y IN os) /\
            (!x y. x IN os /\ y IN os ==> x * y IN os)`,
  GEN_TAC THEN REWRITE_TAC[subring_of; COMPLEX_RING_CLAUSES] THEN
  SIMP_TAC[]);;

let MGSN_SCALE_SUM = prove
 (`!b d (k:complex->complex).
        FINITE b /\ ~(d = Cx(&0))
        ==> vsum (IMAGE (\mc. mc / d) b) (\nu. k nu * nu) =
            vsum b (\mc. k (mc / d) * mc) / d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\mc:complex. mc / d`; `\nu:complex. (k:complex->complex) nu * nu`;
    `b:complex->bool`] VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `~(d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; complex_div; COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL]);;

let MGSN_VSUM_DELTA = prove
 (`!b (z0:complex).
        FINITE b /\ z0 IN b
        ==> vsum b (\mc. (if mc = z0 then Cx(&1) else Cx(&0)) * mc) = z0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!mc:complex. (if mc = z0 then Cx(&1) else Cx(&0)) * mc =
                 if mc = z0 then z0 else vec 0`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

(* Every finite set of complex numbers lies in the span, over a subring os,  *)
(* of a finite set that is independent over os. (Induction: a new number z0  *)
(* either has a nonzero multiple d z0 in the span of the set b found so far, *)
(* and b / d serves, or it can be added to b.)                               *)
let MGSN_INDEPENDENT_SPAN = prove
 (`!os e.
        os subring_of complex_ring /\ FINITE e
        ==> ?b. FINITE b /\
                (!k. (!mc. mc IN b ==> k mc IN os) /\
                     vsum b (\mc. k mc * mc) = Cx(&0)
                     ==> !mc. mc IN b ==> k mc = Cx(&0)) /\
                (!z. z IN e
                     ==> ?k. (!mc. mc IN b ==> k mc IN os) /\
                             z = vsum b (\mc. k mc * mc))`,
  GEN_TAC THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSN_SUBRING_COMPLEX) THEN
  SPEC_TAC(`e:complex->bool`,`e:complex->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [EXISTS_TAC `{}:complex->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z0:complex`; `e:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:complex->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind")
       (LABEL_TAC "sp"))))
   STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC
   `?d k. d IN os /\ ~(d = Cx(&0)) /\ (!mc. mc IN b ==> k mc IN os) /\
          d * z0 = vsum b (\mc:complex. k mc * mc)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `d:complex`
     (X_CHOOSE_THEN `k0:complex->complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `IMAGE (\mc:complex. mc / d) b` THEN
    MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"] [FINITE_IMAGE] THEN CONJ_TAC THENL
     [X_GEN_TAC `k:complex->complex` THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
      MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"] [MGSN_SCALE_SUM] THEN STRIP_TAC THEN
      USE_THEN "ind" (MP_TAC o SPEC
       `\mc:complex. (k:complex->complex) (mc / d)`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      POP_ASSUM(MP_TAC o MATCH_MP (COMPLEX_FIELD
       `x / d = Cx(&0) ==> ~(d = Cx(&0)) ==> x = Cx(&0)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
     [EXISTS_TAC `\nu:complex. (k0:complex->complex) (nu * d)` THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"]
       [COMPLEX_DIV_RMUL; MGSN_SCALE_SUM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `~(d = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "sp" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    EXISTS_TAC `\nu:complex. (k1:complex->complex) (nu * d) * d` THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"] [COMPLEX_DIV_RMUL; MGSN_SCALE_SUM] THEN
    SUBGOAL_THEN
     `!mc:complex. ((k1:complex->complex) mc * d) * mc = d * (k1 mc * mc)`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"] [VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(d = Cx(&0)) /\ y = x ==> x = (d * y) / d`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "nd" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN `~((z0:complex) IN b)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    USE_THEN "nd" (MP_TAC o SPECL
     [`Cx(&1)`; `\mc:complex. if mc = z0 then Cx(&1) else Cx(&0)`]) THEN
    MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"; "nd"]
     [MGSN_VSUM_DELTA; COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(z0:complex) INSERT b` THEN
  ASM_REWRITE_TAC[FINITE_INSERT] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:complex->complex` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
    MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"; "nd"] [VSUM_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "sum")) THEN
    ASM_CASES_TAC `(k:complex->complex) z0 = Cx(&0)` THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "ind" MATCH_MP_TAC THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REMOVE_THEN "sum" MP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID];
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      USE_THEN "nd" (MP_TAC o SPECL
       [`(k:complex->complex) z0`;
        `\mc:complex. --((k:complex->complex) mc)`]) THEN
      MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"; "nd"; "sum"]
       [COMPLEX_MUL_LNEG; VSUM_NEG] THEN
      REMOVE_THEN "sum" (ACCEPT_TAC o MATCH_MP (COMPLEX_RING
       `a + s = Cx(&0) ==> a = --s`))];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [EXISTS_TAC `\mc:complex. if mc = z0 then Cx(&1) else Cx(&0)` THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN
    MLCOEFF_ASM_SIMP_TAC ["ind"; "sp"; "nd"] [VSUM_CLAUSES] THEN
    SUBGOAL_THEN
     `vsum b (\mc:complex. (if mc = z0 then Cx(&1) else Cx(&0)) * mc) =
      vec 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "sp" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC
   `\mc:complex. if mc = z0 then Cx(&0) else (k1:complex->complex) mc` THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  MLCOEFF_ASM_SIMP_TAC ["ind"; "nd"]
   [VSUM_CLAUSES; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL [ASM_SMT_TAC[]; REFL_TAC]]);;

let MGSN_DOUBLE_SUM = prove
 (`!(b:complex->bool) (bs:I->bool) (d:complex->I->complex) (gk:I->complex).
        FINITE b /\ FINITE bs
        ==> vsum bs (\c. vsum b (\mc. mc * d mc c) * gk c) =
            vsum b (\mc. mc * vsum bs (\c. d mc c * gk c))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_COMPLEX_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* The sum of the multiples mc la of a lattice la, mc in a set b that is     *)
(* independent over os, is direct: a vanishing sum of mc times lattice       *)
(* vectors has all its terms 0. (The lattice has a basis over os that is a   *)
(* complex basis of wt.)                                                     *)
let MGSN_SUMS_INDEPENDENT = prove
 (`!(xs:P->bool) os wt la bs b (z:complex->P->complex).
        os subring_of complex_ring /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        FINITE bs /\
        module_basis (subring_generated complex_ring os)
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        module_basis complex_ring
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        FINITE b /\
        (!k. (!mc. mc IN b ==> k mc IN os) /\
             vsum b (\mc. k mc * mc) = Cx(&0)
             ==> !mc. mc IN b ==> k mc = Cx(&0)) /\
        (!mc. mc IN b ==> z mc IN la) /\
        (!x. x IN xs ==> vsum b (\mc. mc * z mc x) = Cx(&0))
        ==> !mc x. mc IN b /\ x IN xs ==> z mc x = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind")
      (CONJUNCTS_THEN2 (LABEL_TAC "zla") (LABEL_TAC "zsum")))))))))) THEN
  SUBGOAL_THEN
   `module (subring_generated complex_ring os)
     (product_module xs (\x:P. ring_module complex_ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSN_SUBRING_MODULE THEN ASM_REWRITE_TAC[MGSN_FUN_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring os`; `xs:P->bool`;
    `la:(P->complex)->bool`; `bs:(P->complex)->bool`]
   MGSN_BASIS_COORDINATES) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `xs:P->bool`;
    `wt:(P->complex)->bool`; `bs:(P->complex)->bool`]
   MGSN_BASIS_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `wt:(P->complex)->bool`] MODULE_SUBMODULE) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring os`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `la:(P->complex)->bool`] MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR; MGSN_FUN_MODULE] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [SUBMODULE_GEN] th)))) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(LABEL_TAC "wind" o CONJUNCT2 o CONJUNCT2) THEN
  MLCOEFF_ASM_SIMP_TAC ["ind"; "wind"; "zla"; "zsum"]
   [CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(LABEL_TAC "lspan" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `?rho. !mc. mc IN b
               ==> (!c:P->complex. c IN bs ==> rho mc c IN os) /\
                   (!x. x IN xs
                        ==> (z:complex->P->complex) mc x =
                            vsum bs (\c. rho mc c * c x))`
  (X_CHOOSE_THEN `rho:complex->(P->complex)->complex` (LABEL_TAC "rho"))
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `mc:complex` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "lspan" (MP_TAC o SPEC `(z:complex->P->complex) mc`) THEN
    USE_THEN "zla" (MP_TAC o SPEC `mc:complex`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["lspan"; "zla"] [] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* The coordinates of the sum vanish. *)
  SUBGOAL_THEN
   `!c:P->complex.
        c IN bs
        ==> vsum b (\mc. mc * (rho:complex->(P->complex)->complex) mc c) =
            Cx(&0)`
  (LABEL_TAC "kap") THENL
   [REMOVE_THEN "wind" (MP_TAC o SPEC
     `\c:P->complex.
         vsum b (\mc. mc * (rho:complex->(P->complex)->complex) mc c)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:complex->bool`; `bs:(P->complex)->bool`;
                   `rho:complex->(P->complex)->complex`;
                   `\c:P->complex. c (x:P)`] MGSN_DOUBLE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "zsum" (MP_TAC o SPEC `x:P`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["zsum"] [] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "rho" (MP_TAC o SPEC `mc:complex`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["rho"] [] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* So do the coordinates of the lattice vectors. *)
  SUBGOAL_THEN
   `!c:P->complex.
        c IN bs
        ==> !mc. mc IN b
                 ==> (rho:complex->(P->complex)->complex) mc c = Cx(&0)`
  (LABEL_TAC "rz") THENL
   [X_GEN_TAC `c:P->complex` THEN DISCH_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\mc:complex. (rho:complex->(P->complex)->complex) mc c`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
      USE_THEN "rho" (MP_TAC o SPEC `mc:complex`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["rho"] [] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
      USE_THEN "kap" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`mc:complex`; `x:P`] THEN STRIP_TAC THEN
  USE_THEN "rho" (MP_TAC o SPEC `mc:complex`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["rho"] [] THEN
  DISCH_THEN(MP_TAC o SPEC `x:P` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `c:P->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN
  USE_THEN "rz" (MP_TAC o SPEC `c:P->complex`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["rz"] [] THEN
  DISCH_THEN(MP_TAC o SPEC `mc:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO]);;

(* The action on a function that is, pointwise, a combination of functions.  *)
let MGSN_ACT_SUM = prove
 (`!(G:K group) (xs:P->bool) act b s (y:complex->P->complex) w.
        group_module complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act /\
        FINITE b /\ s IN group_carrier G /\
        (!mc. mc IN b
              ==> y mc IN
                  group_carrier
                  (FST(product_module xs (\x:P. ring_module complex_ring)))) /\
        w IN group_carrier
              (FST(product_module xs (\x:P. ring_module complex_ring))) /\
        (!x. x IN xs ==> w x = vsum b (\mc. mc * y mc x))
        ==> !x. x IN xs ==> act s w x = vsum b (\mc. mc * act s (y mc) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `(w:P->complex) =
    RESTRICTION xs
     (\x. vsum b
           (\mc. SND(product_module xs (\x:P. ring_module complex_ring))
                    mc ((y:complex->P->complex) mc) x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
    ASM_REWRITE_TAC[MGSA_IN_CARRIER] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `(act:K->(P->complex)->(P->complex)) s`;
    `\mc:complex. SND(product_module xs (\x:P. ring_module complex_ring))
                     mc ((y:complex->P->complex) mc)`;
    `b:complex->bool`] MGSA_HOM_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `s:K` o last o CONJUNCTS o
        GEN_REWRITE_RULE I [group_module]) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
      REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER]];
    DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* The value of a crossed homomorphism at an inverse.                        *)
let MGSN_CROSSED_INV = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h y.
        group_module r G M act /\ h IN crossed_homomorphisms G M act /\
        y IN group_carrier G
        ==> h(group_inv G y) =
            group_inv (FST M) (act (group_inv G y) (h y))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `h:K->B`] CROSSED_HOMOMORPHISM_ID) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(h:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`group_inv G (y:K)`; `y:K`]) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_RINV_EQ o snd) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* What the bases give: the basis lies in the lattice, and the elements of   *)
(* wt are the complex combinations of the basis.                             *)
let MGSN_LATTICE_FACTS = prove
 (`!(xs:P->bool) os wt la bs.
        os subring_of complex_ring /\
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        FINITE bs /\
        module_basis (subring_generated complex_ring os)
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        module_basis complex_ring
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs
        ==> (!c. c IN bs ==> c IN la) /\
            (!y. y IN wt
                 ==> ?k. !x. x IN xs ==> y x = vsum bs (\c. k c * c x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (subring_generated complex_ring os)
     (product_module xs (\x:P. ring_module complex_ring))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSN_SUBRING_MODULE THEN ASM_REWRITE_TAC[MGSN_FUN_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring os`; `xs:P->bool`;
    `la:(P->complex)->bool`; `bs:(P->complex)->bool`]
   MGSN_BASIS_COORDINATES) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `xs:P->bool`;
    `wt:(P->complex)->bool`; `bs:(P->complex)->bool`]
   MGSN_BASIS_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `wt:(P->complex)->bool`] MODULE_SUBMODULE) THEN
  MP_TAC(ISPECL
   [`subring_generated complex_ring os`;
    `FST(product_module xs (\x:P. ring_module complex_ring))`;
    `SND(product_module xs (\x:P. ring_module complex_ring))`;
    `la:(P->complex)->bool`] MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[PAIR; MGSN_FUN_MODULE] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    ASSUME_TAC(CONJUNCT1(GEN_REWRITE_RULE I [SUBMODULE_GEN] th)))) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* The values of a crossed homomorphism of a finitely generated group in wt  *)
(* are sums of multiples mc y(mc) of lattice vectors, mc in one finite set   *)
(* that is independent over os.                                              *)
let MGSN_COCYCLE_SUMS = prove
 (`!(G:K group) (xs:P->bool) act os wt la bs c.
        finitely_generated_group G /\ os subring_of complex_ring /\
        group_module complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act /\
        group_submodule complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act wt /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        (!s y. s IN group_carrier G /\ y IN la ==> act s y IN la) /\
        FINITE bs /\
        module_basis (subring_generated complex_ring os)
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        module_basis complex_ring
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        c IN crossed_homomorphisms G
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
               SND(product_module xs (\x:P. ring_module complex_ring))) act
        ==> ?b. FINITE b /\
                (!k. (!mc. mc IN b ==> k mc IN os) /\
                     vsum b (\mc. k mc * mc) = Cx(&0)
                     ==> !mc. mc IN b ==> k mc = Cx(&0)) /\
                (!s. s IN group_carrier G
                     ==> ?y. (!mc. mc IN b ==> y mc IN la) /\
                             (!x. x IN xs
                                  ==> c s x = vsum b (\mc. mc * y mc x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  SUBGOAL_THEN
   `la subgroup_of FST(product_module xs (\x:P. ring_module complex_ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (subring_generated complex_ring os)
        (product_module xs (\x:P. ring_module complex_ring)) la` THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `product_module xs (\x:P. ring_module complex_ring)`;
    `act:K->(P->complex)->(P->complex)`; `wt:(P->complex)->bool`;
    `c:K->P->complex`] CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
      MP_TAC(REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] th))
   (LABEL_TAC "cwt")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cmul"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!y:P->complex.
        y IN la
        ==> y IN group_carrier
                  (FST(product_module xs (\x:P. ring_module complex_ring)))`
  (LABEL_TAC "lac") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `os:complex->bool`; `wt:(P->complex)->bool`;
    `la:(P->complex)->bool`; `bs:(P->complex)->bool`]
   MGSN_LATTICE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bsla") (LABEL_TAC "wspan")) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `gs:K->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [finitely_generated_group]) THEN
  (* The coordinates of the values, and an independent set for them. *)
  SUBGOAL_THEN
   `?kap. !gk:K. gk IN group_carrier G
               ==> !x:P. x IN xs
                         ==> (c:K->P->complex) gk x =
                             vsum bs (\b. kap gk b * b x)`
  (X_CHOOSE_THEN `kap:K->(P->complex)->complex` (LABEL_TAC "kap")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `gk:K` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    USE_THEN "wspan" (MP_TAC o SPEC `(c:K->P->complex) gk`) THEN
    USE_THEN "cwt" (MP_TAC o SPEC `gk:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["wspan"; "cwt"] [] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\p:K#(P->complex).
                     (kap:K->(P->complex)->complex) (FST p) (SND p))
                 (gs CROSS bs)) /\
    (!gk c0. gk IN gs /\ c0 IN bs
            ==> kap gk c0 IN
                IMAGE (\p:K#(P->complex).
                          (kap:K->(P->complex)->complex) (FST p) (SND p))
                      (gs CROSS bs))`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY EXISTS_TAC [`gk:K`; `c0:P->complex`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC
   (`IMAGE (\p:K#(P->complex).
              (kap:K->(P->complex)->complex) (FST p) (SND p))
           (gs CROSS bs)`,`ee:complex->bool`) THEN
  X_GEN_TAC `ee:complex->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eem")) THEN
  MP_TAC(ISPECL [`os:complex->bool`; `ee:complex->bool`]
    MGSN_INDEPENDENT_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (LABEL_TAC "espan")))) THEN
  EXISTS_TAC `b:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `?kx. !e. e IN ee
             ==> (!mc. mc IN b ==> kx e mc IN os) /\
                 e = vsum b (\mc:complex. kx e mc * mc)`
  (X_CHOOSE_THEN `kx:complex->complex->complex` (LABEL_TAC "kk")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    USE_THEN "espan" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`;
    `\s:K. ?y. (!mc. mc IN b ==> y mc IN la) /\
               (!x:P. x IN xs
                      ==> (c:K->P->complex) s x =
                          vsum b (\mc:complex. mc * y mc x))`;
    `gs:K->bool`] SUBGROUP_GENERATED_INDUCT_STRONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* Generators. *)
    X_GEN_TAC `gk:K` THEN STRIP_TAC THEN
    EXISTS_TAC
     `\mc:complex.
         RESTRICTION xs
          (\x:P. vsum bs
                  (\c0:P->complex.
                      (kx:complex->complex->complex)
                       ((kap:K->(P->complex)->complex) gk c0) mc * c0 x))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`xs:P->bool`; `os:complex->bool`; `la:(P->complex)->bool`;
        `\c0:P->complex.
            (kx:complex->complex->complex)
              ((kap:K->(P->complex)->complex) gk c0) mc`;
        `\c0:P->complex. c0`; `bs:(P->complex)->bool`]
       MGSN_LATTICE_VSUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `c0:P->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "kk" (MP_TAC o SPEC
         `(kap:K->(P->complex)->complex) gk c0`) THEN
        ANTS_TAC THENL
         [USE_THEN "eem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "bsla" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`b:complex->bool`; `bs:(P->complex)->bool`;
      `\mc:complex (c0:P->complex).
          (kx:complex->complex->complex)
            ((kap:K->(P->complex)->complex) gk c0) mc`;
      `\c0:P->complex. c0 (x:P)`] MGSN_DOUBLE_SUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "kap" (MP_TAC o SPEC `gk:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["kap"] [] THEN
    DISCH_THEN(MP_TAC o SPEC `x:P`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `c0:P->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "kk" (MP_TAC o SPEC `(kap:K->(P->complex)->complex) gk c0`) THEN
    ANTS_TAC THENL
     [USE_THEN "eem" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 th]) THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC; ALL_TAC; ALL_TAC] THENL
   [(* The identity. *)
    EXISTS_TAC
     `\mc:complex.
         group_id(FST(product_module xs (\x:P. ring_module complex_ring)))`
    THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `G:K group`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `act:K->(P->complex)->(P->complex)`; `c:K->P->complex`]
     CROSSED_HOMOMORPHISM_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[RESTRICTION; COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0];
    (* Inverses. *)
    X_GEN_TAC `s:K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:complex->P->complex`
       (CONJUNCTS_THEN2 (LABEL_TAC "yla") (LABEL_TAC "ysum")))) THEN
    EXISTS_TAC
     `\mc:complex.
         group_inv (FST(product_module xs (\x:P. ring_module complex_ring)))
          ((act:K->(P->complex)->(P->complex)) (group_inv G s)
            ((y:complex->P->complex) mc))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_inv G (s:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "yla" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `G:K group`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `act:K->(P->complex)->(P->complex)`; `c:K->P->complex`; `s:K`]
     MGSN_CROSSED_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `xs:P->bool`; `act:K->(P->complex)->(P->complex)`;
      `b:complex->bool`; `group_inv G (s:K)`; `y:complex->P->complex`;
      `(c:K->P->complex) s`] MGSN_ACT_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "as") THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_MUL_RNEG; VSUM_NEG];
    (* Products. *)
    MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `ys:complex->P->complex`
         (CONJUNCTS_THEN2 (LABEL_TAC "ysla") (LABEL_TAC "yssum")))
       (X_CHOOSE_THEN `yt:complex->P->complex`
         (CONJUNCTS_THEN2 (LABEL_TAC "ytla") (LABEL_TAC "ytsum")))))) THEN
    EXISTS_TAC
     `\mc:complex.
         group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
          ((ys:complex->P->complex) mc)
          ((act:K->(P->complex)->(P->complex)) s
            ((yt:complex->P->complex) mc))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "ysla" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "ytla" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "cmul" (MP_TAC o SPECL [`s:K`; `t:K`]) THEN
    MLCOEFF_ASM_REWRITE_TAC ["cmul"] [] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `xs:P->bool`; `act:K->(P->complex)->(P->complex)`;
      `b:complex->bool`; `s:K`; `yt:complex->P->complex`;
      `(c:K->P->complex) t`] MGSN_ACT_SUM) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "as") THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_ADD_LDISTRIB; VSUM_ADD]]);;

(* The components of the values are crossed homomorphisms with values in the *)
(* lattice: every crossed homomorphism into wt is a finite sum of complex    *)
(* multiples of crossed homomorphisms into the lattice.                      *)
let MGSN_COCYCLE_COMPONENTS = prove
 (`!(G:K group) (xs:P->bool) act os wt la bs c.
        finitely_generated_group G /\ os subring_of complex_ring /\
        group_module complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act /\
        group_submodule complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act wt /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        (!s y. s IN group_carrier G /\ y IN la ==> act s y IN la) /\
        FINITE bs /\
        module_basis (subring_generated complex_ring os)
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        module_basis complex_ring
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        c IN crossed_homomorphisms G
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
               SND(product_module xs (\x:P. ring_module complex_ring))) act
        ==> ?b cm. FINITE b /\
                   (!mc. mc IN b
                         ==> cm mc IN
                             crossed_homomorphisms G
                              (subgroup_generated
                                (FST(product_module xs
                                      (\x:P. ring_module complex_ring))) la,
                               SND(product_module xs
                                    (\x:P. ring_module complex_ring))) act) /\
                   (!s x. s IN group_carrier G /\ x IN xs
                          ==> c s x = vsum b (\mc. mc * cm mc s x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP MGSN_COCYCLE_SUMS th) THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  SUBGOAL_THEN
   `la subgroup_of FST(product_module xs (\x:P. ring_module complex_ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (subring_generated complex_ring os)
        (product_module xs (\x:P. ring_module complex_ring)) la` THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `product_module xs (\x:P. ring_module complex_ring)`;
    `act:K->(P->complex)->(P->complex)`; `wt:(P->complex)->bool`;
    `c:K->P->complex`] CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
      MP_TAC(REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] th))
   (LABEL_TAC "cwt")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cmul"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!y:P->complex.
        y IN la
        ==> y IN group_carrier
                  (FST(product_module xs (\x:P. ring_module complex_ring)))`
  (LABEL_TAC "lac") THENL
   [REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ind")
     (LABEL_TAC "q")))) THEN
  SUBGOAL_THEN
   `?yy. !s:K. s IN group_carrier G
              ==> (!mc. mc IN b ==> yy s mc IN la) /\
                  (!x:P. x IN xs
                         ==> (c:K->P->complex) s x =
                             vsum b (\mc:complex. mc * yy s mc x))`
  (X_CHOOSE_THEN `yy:K->complex->P->complex` (LABEL_TAC "yy")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    USE_THEN "q" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s:K mc. s IN group_carrier G /\ mc IN b
              ==> (yy:K->complex->P->complex) s mc IN la) /\
    (!s:K x:P. s IN group_carrier G /\ x IN xs
               ==> vsum b (\mc:complex. mc * yy s mc x) =
                   (c:K->P->complex) s x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "yla") (LABEL_TAC "ysum")) THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "yy" (MP_TAC o SPEC `s:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["yy"] [] THENL
     [DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `x:P` o CONJUNCT2) THEN
      MLCOEFF_ASM_REWRITE_TAC ["yy"] [] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  REMOVE_THEN "yy" (K ALL_TAC) THEN REMOVE_THEN "q" (K ALL_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`b:complex->bool`;
    `\mc:complex. RESTRICTION (group_carrier G)
                    (\s:K. (yy:K->complex->P->complex) s mc)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`s:K`; `x:P`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "ysum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* A component is a crossed homomorphism with values in the lattice. *)
  X_GEN_TAC `mu0:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `product_module xs (\x:P. ring_module complex_ring)`;
    `act:K->(P->complex)->(P->complex)`; `la:(P->complex)->bool`;
    `RESTRICTION (group_carrier G)
      (\s:K. (yy:K->complex->P->complex) s mu0)`]
   CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `!s:K. s IN group_carrier G
          ==> (yy:K->complex->P->complex) s mu0 IN la`
  (LABEL_TAC "y0") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "yla" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "y0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "lac" MATCH_MP_TAC THEN USE_THEN "y0" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G (s:K) t IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
  SUBGOAL_THEN
   `(yy:K->complex->P->complex) s mu0 IN la /\ yy t mu0 IN la /\
    yy (group_mul G s t) mu0 IN la /\
    (act:K->(P->complex)->(P->complex)) s (yy t mu0) IN la`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    USE_THEN "y0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "lac" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "lac" MATCH_MP_TAC THEN MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  (* The differences of the two sides are lattice vectors with sum 0. *)
  MP_TAC(ISPECL
   [`xs:P->bool`; `os:complex->bool`; `wt:(P->complex)->bool`;
    `la:(P->complex)->bool`; `bs:(P->complex)->bool`; `b:complex->bool`;
    `\mc:complex.
        group_div (FST(product_module xs (\x:P. ring_module complex_ring)))
         ((yy:K->complex->P->complex) (group_mul G s t) mc)
         (group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
           (yy s mc) ((act:K->(P->complex)->(P->complex)) s (yy t mc)))`]
   MGSN_SUMS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `mc:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "yla" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [USE_THEN "yla" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "yla" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `x':P` THEN DISCH_TAC THEN
      REWRITE_TAC[group_div; PERMUTATION_MODULE_OPERATIONS;
                  COMPLEX_RING_CLAUSES] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[COMPLEX_RING
       `(m:complex) * (a + --(b' + c')) = m * a - (m * b' + m * c')`] THEN
      MLCOEFF_ASM_SIMP_TAC ["ind"; "ysum"] [VSUM_SUB; VSUM_ADD] THEN
      MP_TAC(ISPECL
       [`G:K group`; `xs:P->bool`; `act:K->(P->complex)->(P->complex)`;
        `b:complex->bool`; `s:K`; `(yy:K->complex->P->complex) t`;
        `(c:K->P->complex) t`] MGSN_ACT_SUM) THEN
      ANTS_TAC THENL [MLCOEFF_ASM_SIMP_TAC ["ind"] []; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `x':P`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MLCOEFF_ASM_SIMP_TAC ["ind"; "cmul"] [] THEN
      USE_THEN "cmul" (MP_TAC o SPECL [`s:K`; `t:K`]) THEN
      MLCOEFF_ASM_REWRITE_TAC ["cmul"] [] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
      ASM_REWRITE_TAC[RESTRICTION; COMPLEX_SUB_REFL]];
    DISCH_THEN(MP_TAC o SPECL [`mu0:complex`; `x:P`]) THEN
    ASM_REWRITE_TAC[group_div; PERMUTATION_MODULE_OPERATIONS;
                    COMPLEX_RING_CLAUSES; RESTRICTION] THEN
    CONV_TAC COMPLEX_RING]);;

let MGSN_CROSSED_IN_FUN = prove
 (`!(G:K group) (xs:P->bool) h act f s.
        f IN crossed_homomorphisms G
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) h,
               SND(product_module xs (\x:P. ring_module complex_ring))) act /\
        s IN group_carrier G
        ==> f s IN
            group_carrier
             (FST(product_module xs (\x:P. ring_module complex_ring)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) h,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `act:K->(P->complex)->(P->complex)`; `f:K->P->complex`; `s:K`]
   CROSSED_HOMOMORPHISMS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[FST] THEN
  MP_TAC(ISPECL
   [`FST(product_module xs (\x:P. ring_module complex_ring))`;
    `h:(P->complex)->bool`] GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
  SET_TAC[]);;

(* Base change: let z0 be a set of classes of H^1(G, wt) that holds 0, is    *)
(* closed under sums and holds the complex multiples of the classes of the   *)
(* crossed homomorphisms with values in the lattice. Then z0 holds every     *)
(* class. (Induction on the number of the components of a cocycle.)          *)
let MGSN_BASE_CHANGE = prove
 (`!(G:K group) (xs:P->bool) act os wt la bs z0.
        finitely_generated_group G /\ os subring_of complex_ring /\
        group_module complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act /\
        group_submodule complex_ring G
          (product_module xs (\x:P. ring_module complex_ring)) act wt /\
        la SUBSET wt /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        (!s y. s IN group_carrier G /\ y IN la ==> act s y IN la) /\
        FINITE bs /\
        module_basis (subring_generated complex_ring os)
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        module_basis complex_ring
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
          SND(product_module xs (\x:P. ring_module complex_ring))) bs /\
        group_id(FST(hcoh_h1_space G
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring))) act))
        IN z0 /\
        (!x y. x IN z0 /\ y IN z0
               ==> group_mul (FST(hcoh_h1_space G
                     (subgroup_generated
                       (FST(product_module xs
                             (\x:P. ring_module complex_ring))) wt,
                      SND(product_module xs
                           (\x:P. ring_module complex_ring))) act)) x y
                   IN z0) /\
        (!mc f. f IN crossed_homomorphisms G
                      (subgroup_generated
                        (FST(product_module xs
                              (\x:P. ring_module complex_ring))) la,
                       SND(product_module xs
                            (\x:P. ring_module complex_ring))) act
                ==> SND(hcoh_h1_space G
                     (subgroup_generated
                       (FST(product_module xs
                             (\x:P. ring_module complex_ring))) wt,
                      SND(product_module xs
                           (\x:P. ring_module complex_ring))) act) mc
                     (hcoh_h1pi G
                       (subgroup_generated
                         (FST(product_module xs
                               (\x:P. ring_module complex_ring))) wt,
                        SND(product_module xs
                             (\x:P. ring_module complex_ring))) act f)
                    IN z0)
        ==> !c. c IN crossed_homomorphisms G
                      (subgroup_generated
                        (FST(product_module xs
                              (\x:P. ring_module complex_ring))) wt,
                       SND(product_module xs
                            (\x:P. ring_module complex_ring))) act
                ==> hcoh_h1pi G
                     (subgroup_generated
                       (FST(product_module xs
                             (\x:P. ring_module complex_ring))) wt,
                      SND(product_module xs
                           (\x:P. ring_module complex_ring))) act c
                    IN z0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zmul")
        (LABEL_TAC "zgen"))))))))))))) THEN
  SUBGOAL_THEN
   `group_module complex_ring (G:K group)
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (act:K->(P->complex)->(P->complex))`
  (LABEL_TAC "gmw") THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `G:K group`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `act:K->(P->complex)->(P->complex)`; `wt:(P->complex)->bool`]
     GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN
   `la subgroup_of FST(product_module xs (\x:P. ring_module complex_ring))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `submodule (subring_generated complex_ring os)
        (product_module xs (\x:P. ring_module complex_ring)) la` THEN
    SIMP_TAC[SUBMODULE_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:K->P->complex.
        f IN crossed_homomorphisms G
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) la,
               SND(product_module xs (\x:P. ring_module complex_ring))) act
        ==> f IN crossed_homomorphisms G
                  (subgroup_generated
                    (FST(product_module xs (\x:P. ring_module complex_ring)))
                    wt,
                   SND(product_module xs (\x:P. ring_module complex_ring)))
                  act`
  (LABEL_TAC "lmw") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`G:K group`; `product_module xs (\x:P. ring_module complex_ring)`;
      `act:K->(P->complex)->(P->complex)`; `la:(P->complex)->bool`;
      `f:K->P->complex`] CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
    MP_TAC(ISPECL
     [`G:K group`; `product_module xs (\x:P. ring_module complex_ring)`;
      `act:K->(P->complex)->(P->complex)`; `wt:(P->complex)->bool`;
      `f:K->P->complex`] CROSSED_HOMOMORPHISMS_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    UNDISCH_TAC `(la:(P->complex)->bool) SUBSET wt` THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:K->P->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`G:K group`; `xs:P->bool`; `act:K->(P->complex)->(P->complex)`;
    `os:complex->bool`; `wt:(P->complex)->bool`; `la:(P->complex)->bool`;
    `bs:(P->complex)->bool`; `c:K->P->complex`] MGSN_COCYCLE_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:complex->bool`
   (X_CHOOSE_THEN `cm:complex->K->P->complex` STRIP_ASSUME_TAC)) THEN
  (* Induction on the set of the multipliers, for all cocycles at once. *)
  SUBGOAL_THEN
   `!b. FINITE b
        ==> (!mc. mc IN b
                  ==> (cm:complex->K->P->complex) mc IN
                      crossed_homomorphisms G
                       (subgroup_generated
                         (FST(product_module xs
                               (\x:P. ring_module complex_ring))) la,
                        SND(product_module xs
                             (\x:P. ring_module complex_ring))) act)
            ==> !c0. c0 IN crossed_homomorphisms G
                            (subgroup_generated
                              (FST(product_module xs
                                    (\x:P. ring_module complex_ring))) wt,
                             SND(product_module xs
                                  (\x:P. ring_module complex_ring))) act /\
                     (!s x. s IN group_carrier G /\ x IN xs
                            ==> c0 s x = vsum b (\mc. mc * cm mc s x))
                     ==> hcoh_h1pi G
                          (subgroup_generated
                            (FST(product_module xs
                                  (\x:P. ring_module complex_ring))) wt,
                           SND(product_module xs
                                (\x:P. ring_module complex_ring))) act c0
                         IN z0`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `b:complex->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [(* No multiplier: the cocycle vanishes, its class is 0. *)
    DISCH_THEN(K ALL_TAC) THEN X_GEN_TAC `c0:K->P->complex` THEN
    REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `hcoh_h1pi G
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring))) act
       (c0:K->P->complex) =
      group_id(FST(hcoh_h1_space G
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring))) act))`
    SUBST1_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `G:K group`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `act:K->(P->complex)->(P->complex)`; `c0:K->P->complex`]
     MLCOEFF_H1PI_EQ_ID) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC
     `group_id(subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt)` THEN
    REWRITE_TAC[GROUP_ID] THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    USE_THEN "gmw" (MP_TAC o SPEC `s:K` o el 6 o CONJUNCTS o
      MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GROUP_DIV_REFL; GROUP_ID] THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
    REWRITE_TAC[GROUP_ID] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MGSN_CROSSED_IN_FUN THEN
      MAP_EVERY EXISTS_TAC
       [`G:K group`; `wt:(P->complex)->bool`;
        `act:K->(P->complex)->(P->complex)`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  (* One more multiplier mu0: c' = c - mu0 (cm mu0) has the other ones. *)
  MAP_EVERY X_GEN_TAC [`mu0:complex`; `b0:complex->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> REMOVE_THEN "ih" (LABEL_TAC "ih" o C MP th))) THEN
  X_GEN_TAC `c0:K->P->complex` THEN
  MLCOEFF_ASM_SIMP_TAC ["ih"; "zmul"; "zgen"; "lmw"] [VSUM_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0in") (LABEL_TAC "csum")) THEN
  SUBGOAL_THEN
   `(cm:complex->K->P->complex) mu0 IN
    crossed_homomorphisms G
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring))) act`
  ASSUME_TAC THENL
   [USE_THEN "lmw" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `G:K group`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `act:K->(P->complex)->(P->complex)`; `mu0:complex`;
    `(cm:complex->K->P->complex) mu0`] MLCOEFF_H1PI_SMUL) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `G:K group`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `act:K->(P->complex)->(P->complex)`; `--(mu0:complex)`;
    `(cm:complex->K->P->complex) mu0`] MLCOEFF_H1PI_SMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; SND] THEN
  DISCH_THEN(LABEL_TAC "fnin" o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1in") (LABEL_TAC "f1c")) THEN
  USE_THEN "fnin" (fun th ->
    MP_TAC(ISPECL
     [`complex_ring`; `G:K group`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `act:K->(P->complex)->(P->complex)`; `c0:K->P->complex`;
      lhand(concl th)] MLCOEFF_H1PI_MUL)) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th ->
    let th1 = CONJUNCT1 th in
    LABEL_TAC "cp" th1 THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC (lhand(concl th1)))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:K`; `x:P`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; CONJUNCT2 SUBGROUP_GENERATED;
                    PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(c:complex) = m * a + s ==> c + --m * a = s`) THEN
    USE_THEN "csum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  (* The class of c is the sum of the classes of c' and of mu0 (cm mu0). *)
  USE_THEN "cp" (fun th1 -> USE_THEN "f1in" (fun th2 ->
    MP_TAC(ISPECL
     [`complex_ring`; `G:K group`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `act:K->(P->complex)->(P->complex)`;
      lhand(concl th1); lhand(concl th2)] MLCOEFF_H1PI_MUL))) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  W(fun (asl,w) ->
      SUBGOAL_THEN (mk_eq(rand(lhand(lhand w)),`c0:K->P->complex`))
        SUBST1_TAC) THENL
   [REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
     [USE_THEN "c0in" (MP_TAC o CONJUNCT1 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
      REWRITE_TAC[IN];
      ALL_TAC] THEN
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; CONJUNCT2 SUBGROUP_GENERATED] THEN
    MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
    MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MGSN_CROSSED_IN_FUN THEN
      MAP_EVERY EXISTS_TAC
       [`G:K group`; `wt:(P->complex)->bool`;
        `act:K->(P->complex)->(P->complex)`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; COMPLEX_RING_CLAUSES] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "zmul" MATCH_MP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "f1c" SUBST1_TAC THEN USE_THEN "zgen" MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* 6. The cusp forms with coefficients in the kernel of the residue map and  *)
(* their classes.                                                            *)
(* ------------------------------------------------------------------------- *)

let MGSN_MODULE_ARITH = prove
 (`!(M:B group#(complex->B->B)) x.
        module complex_ring M /\ x IN group_carrier(FST M)
        ==> SND M (Cx(&1)) x = x /\
            SND M (Cx(&0)) x = group_id(FST M) /\
            (!a. SND M (--a) x = group_inv (FST M) (SND M a x)) /\
            (!a. SND M a x IN group_carrier(FST M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:complex->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`]
    MODULE_1_SMUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`]
    MODULE_0_SMUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`]
    MODULE_NEG_SMUL) THEN
  MP_TAC(ISPECL [`complex_ring`; `G:B group`; `e:complex->B->B`]
    MODULE_SMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN ASM_SIMP_TAC[]);;

let MGSN_SUBRING_HOMOMORPHISM = prove
 (`!(r:A ring) h (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        h subring_of r /\ module_homomorphism r (M,N) f
        ==> module_homomorphism (subring_generated r h) (M,N) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `h:A->bool`] MGSN_SUBRING_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* The kernel of a ring homomorphism of a subring of the complex numbers.    *)
let MGSN_KERNEL = prove
 (`!os (kf:K ring) pl.
        os subring_of complex_ring /\
        ring_homomorphism (subring_generated complex_ring os,kf) pl
        ==> pl(Cx(&0)) = ring_0 kf /\ pl(Cx(&1)) = ring_1 kf /\
            (!x y. x IN os /\ y IN os /\
                   pl x = ring_0 kf /\ pl y = ring_0 kf
                   ==> pl(x + y) = ring_0 kf) /\
            (!x y. x IN os /\ y IN os /\ pl y = ring_0 kf
                   ==> pl(x * y) = ring_0 kf)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_0; RING_MUL_RZERO]);;

let MGSN_SUBRING_NUM = prove
 (`!os. os subring_of complex_ring ==> !a. Cx(&a) IN os`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSN_SUBRING_COMPLEX) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[GSYM REAL_OF_NUM_SUC; CX_ADD] THEN
  ASM_SIMP_TAC[]);;

let MGSN_KERNEL_VSUM = prove
 (`!os (kf:K ring) pl (s:I->bool) f.
        os subring_of complex_ring /\
        ring_homomorphism (subring_generated complex_ring os,kf) pl /\
        FINITE s /\ (!i. i IN s ==> f i IN os /\ pl(f i) = ring_0 kf)
        ==> vsum s f IN os /\ pl(vsum s f) = ring_0 kf`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`os:complex->bool`; `kf:K ring`; `pl:complex->K`]
    MGSN_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSN_SUBRING_COMPLEX) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  REMOVE_THEN "ih" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_SIMP_TAC[]);;

(* The Hecke operators keep the cusp forms with coefficients in the kernel:  *)
(* the coefficients of T_l gw are sums of integer multiples of those of gw.  *)
let MGSN_HECKE_KERNEL = prove
 (`!os (kf:K ring) pl N l gw.
        os subring_of complex_ring /\
        ring_homomorphism (subring_generated complex_ring os,kf) pl /\
        ~(l = 0) /\ cusp_form 2 (congruence_subgroup_0 N) gw /\
        (!j. qcoefficient (&1) gw j IN os /\
         pl(qcoefficient (&1) gw j) = ring_0 kf)
        ==> !j. qcoefficient (&1) (hecke l 2 gw) j IN os /\
                pl(qcoefficient (&1) (hecke l 2 gw) j) = ring_0 kf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `l:num`; `2`; `gw:complex->complex`]
    HECKE_QCOEFF_GAMMA0) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[heckecoeff] THEN
  MATCH_MP_TAC MGSN_KERNEL_VSUM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:num | a divides l}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_POW_1] THEN
  MP_TAC(ISPECL [`os:complex->bool`; `kf:K ring`; `pl:complex->K`]
    MGSN_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`Cx(&a)`; `qcoefficient (&1) gw ((l DIV a) * (j DIV a))`] o
   last o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSN_SUBRING_COMPLEX) THEN
  ASM_SIMP_TAC[MGSN_SUBRING_NUM]);;

(* Linear combinations of cusp forms whose PHI has its values in wt: the     *)
(* combination is such a form again, and its coefficients and its class are  *)
(* the combinations of the coefficients and of the classes.                  *)
let MGSN_CLASS_LINEAR = prove
 (`!m n (xs:P->bool) a x0 wt g1 g2 c1 c2.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) g1 /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 g1 z IN wt) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) g2 /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 g2 z IN wt)
        ==> cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
            (\z. c1 * g1 z + c2 * g2 z) /\
            (!z. z IN upper_halfplane
                 ==> mgs_phi m n (&2) (chi_0 n) xs a x0
                       (\z. c1 * g1 z + c2 * g2 z) z IN wt) /\
            (!j. qcoefficient (&1) (\z. c1 * g1 z + c2 * g2 z) j =
                 c1 * qcoefficient (&1) g1 j + c2 * qcoefficient (&1) g2 j) /\
            hcoh_h1pi
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
              SND(product_module xs (\x:P. ring_module complex_ring)))
             (ml_red_act m (mgs_fun_act m a xs))
             (mgs_cocycle m n xs a x0 (\z. c1 * g1 z + c2 * g2 z)) =
            group_mul
             (FST(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))))
             (SND(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))) c1
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 g1)))
             (SND(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))) c2
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 g2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* The combination is a cusp form. *)
  MP_TAC(ISPECL [`2`; `congruence_subgroup_0 (n * m EXP 2)`; `c1:complex`;
                 `g1:complex->complex`] CUSP_FORM_CMUL) THEN
  MP_TAC(ISPECL [`2`; `congruence_subgroup_0 (n * m EXP 2)`; `c2:complex`;
                 `g2:complex->complex`] CUSP_FORM_CMUL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
       (\z. c1 * g1 z + c2 * g2 z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`2`; `congruence_subgroup_0 (n * m EXP 2)`; `\z:complex. c1 *
      (g1:complex->complex) z`;
      `\z:complex. c2 * (g2:complex->complex) z`] CUSP_FORM_ADD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Its PHI is the combination of the two PHI, so it lies in wt. *)
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0
              (\z. c1 * g1 z + c2 * g2 z) z IN wt`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0
        (\z. c1 * g1 z + c2 * g2 z) z =
      group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
       (SND(product_module xs (\x:P. ring_module complex_ring)) c1
         (mgs_phi m n (&2) (chi_0 n) xs a x0 g1 z))
       (SND(product_module xs (\x:P. ring_module complex_ring)) c2
         (mgs_phi m n (&2) (chi_0 n) xs a x0 g2 z))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
      MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
      REWRITE_TAC[MGSA_PHI_IN_CARRIER; PERMUTATION_MODULE_OPERATIONS;
                  MGSA_IN_CARRIER] THEN
      X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MGSC_PHI_LINEAR; RESTRICTION; COMPLEX_RING_CLAUSES];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN] o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_submodule]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL
     [`2`; `n * m EXP 2`; `\z:complex. c1 * (g1:complex->complex) z`;
      `\z:complex. c2 * (g2:complex->complex) z`; `c1:complex`; `j:num`]
     CUSP_FORM_GAMMA0_QCOEFF_LINEAR) THEN
    MP_TAC(ISPECL
     [`2`; `n * m EXP 2`; `g1:complex->complex`; `g1:complex->complex`;
      `c1:complex`; `j:num`] CUSP_FORM_GAMMA0_QCOEFF_LINEAR) THEN
    MP_TAC(ISPECL
     [`2`; `n * m EXP 2`; `g2:complex->complex`; `g2:complex->complex`;
      `c2:complex`; `j:num`] CUSP_FORM_GAMMA0_QCOEFF_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC;
    ALL_TAC] THEN
  (* The three cocycles and the module of wt. *)
  SUBGOAL_THEN
   `group_module complex_ring
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (ml_red_act m (mgs_fun_act m a xs))`
  (LABEL_TAC "gmw") THENL
   [MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `g1:complex->complex`; `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `g2:complex->complex`; `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `\z:complex. c1 * (g1:complex->complex) z + c2 * g2 z`;
    `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "c12") THEN DISCH_THEN(LABEL_TAC "c2in") THEN
  DISCH_THEN(LABEL_TAC "c1in") THEN
  (* The multiples of the two cocycles and their sum. *)
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `c1:complex`; `mgs_cocycle m n (xs:P->bool) a x0 g1`]
   MLCOEFF_H1PI_SMUL) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `c2:complex`; `mgs_cocycle m n (xs:P->bool) a x0 g2`]
   MLCOEFF_H1PI_SMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s2in") (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s1in") (SUBST1_TAC o SYM)) THEN
  USE_THEN "s1in" (fun th1 -> USE_THEN "s2in" (fun th2 ->
    MP_TAC(ISPECL
     [`complex_ring`;
      `(subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h n
           (group_carrier(unit_group(integer_mod_ring n)))))`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
       int^2^2->(P->complex)->P->complex`;
      lhand(concl th1); lhand(concl th2)] MLCOEFF_H1PI_MUL))) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
  (* The cocycle of the combination is that sum, as a function. *)
  CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
  CONJ_TAC THENL
   [USE_THEN "c12" (MP_TAC o CONJUNCT1 o
      REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
    REWRITE_TAC[IN];
    ALL_TAC] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; CONJUNCT2 SUBGROUP_GENERATED] THEN
  MATCH_MP_TAC PERMUTATION_MODULE_EQ THEN
  MAP_EVERY EXISTS_TAC [`xs:P->bool`; `complex_ring`] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER] THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV
   [CONJUNCT1(SPEC `n:num` MGSC_GAMMA)]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MGSC_COCYCLE_IN_CARRIER THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; COMPLEX_RING_CLAUSES] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `g1:complex->complex`; `g2:complex->complex`; `c1:complex`;
    `c2:complex`; `s:int^2^2`; `x:P`] MG_S_B_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* 7. Lemma AN.                                                              *)
(* ------------------------------------------------------------------------- *)

(* For a cusp form gw with PHI in wt and a prime l not dividing n m: T_l gw  *)
(* is such a form, and T_l - t on the class of gw gives the class of the     *)
(* form T_l gw - t gw.                                                       *)
let MGSN_SHIFT_CLASS = prove
 (`!m n (xs:P->bool) a x0 wt gw l t.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) gw /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 gw z IN wt) /\
        prime l /\ ~(l divides n * m)
        ==> cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) (hecke l 2 gw) /\
            (!z. z IN upper_halfplane
                 ==> mgs_phi m n (&2) (chi_0 n) xs a x0 (hecke l 2 gw) z
                     IN wt) /\
            group_div
             (FST(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))))
             (ml_hecke_coeff n
               (group_carrier(unit_group(integer_mod_ring n))) m
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (mgs_fun_act m a xs) l
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 gw)))
             (SND(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))) t
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 gw))) =
            hcoh_h1pi
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
              SND(product_module xs (\x:P. ring_module complex_ring)))
             (ml_red_act m (mgs_fun_act m a xs))
             (mgs_cocycle m n xs a x0
               (\z. Cx(&1) * hecke l 2 gw z + --t * gw z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `gw:complex->complex`; `wt:(P->complex)->bool`; `l:num`]
   MG_S_B_HECKE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n * m EXP 2 = 0) /\ ~(l divides n * m EXP 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
    ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
      (hecke l 2 gw)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`; `hecke l 2 (gw:complex->complex)`;
    `gw:complex->complex`; `Cx(&1)`; `--(t:complex)`]
   MGSN_CLASS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  (* The two classes lie in the module H^1, a module over the complex field. *)
  SUBGOAL_THEN
   `group_module complex_ring
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (ml_red_act m (mgs_fun_act m a xs))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `mgs_cocycle m n (xs:P->bool) a x0 gw`] MLCOEFF_H1PI_IN) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `mgs_cocycle m n (xs:P->bool) a x0 (hecke l 2 gw)`] MLCOEFF_H1PI_IN) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `gw:complex->complex`; `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `hecke l 2 (gw:complex->complex)`; `wt:(P->complex)->bool`]
   MG_S_B_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  W(fun (asl,w) ->
      let lt = lhand w in
      let aa = lhand lt and bb = rand(rand lt) in
      let zz = rand(rand(rator(rator lt))) in
      MP_TAC(ISPECL [zz; aa] MGSN_MODULE_ARITH) THEN
      MP_TAC(ISPECL [zz; bb] MGSN_MODULE_ARITH)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[group_div]);;

(* The classes of the cusp forms with PHI in wt and coefficients in the      *)
(* kernel of pl form a submodule over os of H^1 of wt, stable under the      *)
(* T_l - t for the primes l not dividing n m and t in os. (The set nn of     *)
(* these classes is given by its membership condition.)                      *)
let MGSN_FORM_CLASSES = prove
 (`!m n (xs:P->bool) a x0 os (kf:K ring) pl wt fw nn.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        os subring_of complex_ring /\
        ring_homomorphism (subring_generated complex_ring os,kf) pl /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
        (!x. x IN nn <=>
             ?gw. cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) gw /\
                 (!z. z IN upper_halfplane
                      ==> mgs_phi m n (&2) (chi_0 n) xs a x0 gw z IN wt) /\
                 (!j. qcoefficient (&1) gw j IN os /\
                      pl(qcoefficient (&1) gw j) = ring_0 kf) /\
                 x = hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 gw))
        ==> submodule (subring_generated complex_ring os)
             (hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))) nn /\
            (!l t y.
                prime l /\ ~(l divides n * m) /\ t IN os /\ y IN nn
                ==> group_div
                     (FST(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))))
                     (ml_hecke_coeff n
                (group_carrier(unit_group(integer_mod_ring n))) m
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (mgs_fun_act m a xs) l y)
                     (SND(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))) t y)
                    IN nn)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nnd")))))))))) THEN
  MP_TAC(ISPECL [`os:complex->bool`; `kf:K ring`; `pl:complex->K`]
    MGSN_KERNEL) THEN
  MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSN_SUBRING_COMPLEX) THEN
  SUBGOAL_THEN
   `!c1 c2 x y.
        c1 IN (os:complex->bool) /\ c2 IN os /\
        x IN os /\ pl x = ring_0 (kf:K ring) /\
        y IN os /\ pl y = ring_0 kf
        ==> c1 * x + c2 * y IN os /\ pl(c1 * x + c2 * y) = ring_0 kf`
  (LABEL_TAC "kc") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module complex_ring
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (ml_red_act m (mgs_fun_act m a xs))`
  (LABEL_TAC "gmw") THENL
   [MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "gmw" (ASSUME_TAC o CONJUNCT1 o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  SUBGOAL_THEN
   `!gw. cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) gw /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 gw z IN wt)
        ==> hcoh_h1pi
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
              SND(product_module xs (\x:P. ring_module complex_ring)))
             (ml_red_act m (mgs_fun_act m a xs))
             (mgs_cocycle m n xs a x0 gw) IN
            group_carrier(FST(hcoh_h1_space
             (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h n
                 (group_carrier(unit_group(integer_mod_ring n)))))
             (subgroup_generated
               (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
              SND(product_module xs (\x:P. ring_module complex_ring)))
             (ml_red_act m (mgs_fun_act m a xs))))`
  (LABEL_TAC "kin") THENL
   [X_GEN_TAC `gw:complex->complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `complex_ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MG_S_B_COCYCLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* A combination whose coefficients lie in the kernel has its class in nn. *)
  SUBGOAL_THEN
   `!x g1 g2 c1 c2.
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) g1 /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 g1 z IN wt) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) g2 /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 g2 z IN wt) /\
        (!j. c1 * qcoefficient (&1) g1 j + c2 * qcoefficient (&1) g2 j IN os /\
             pl(c1 * qcoefficient (&1) g1 j + c2 * qcoefficient (&1) g2 j) =
             ring_0 (kf:K ring)) /\
        x = group_mul
             (FST(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))))
             (SND(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))) c1
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 g1)))
             (SND(hcoh_h1_space
               (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h n
                   (group_carrier(unit_group(integer_mod_ring n)))))
               (subgroup_generated
                 (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                SND(product_module xs (\x:P. ring_module complex_ring)))
               (ml_red_act m (mgs_fun_act m a xs))) c2
              (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                (mgs_cocycle m n xs a x0 g2)))
        ==> x IN nn`
  (LABEL_TAC "K") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `wt:(P->complex)->bool`; `g1:complex->complex`; `g2:complex->complex`;
      `c1:complex`; `c2:complex`] MGSN_CLASS_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qc") (SUBST1_TAC o SYM)))) THEN
    USE_THEN "nnd" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `\z:complex. c1 * (g1:complex->complex) z + c2 * g2 z` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN
      USE_THEN "nnd" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `gw:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
      USE_THEN "kin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "K" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`fw:complex->complex`; `fw:complex->complex`; `Cx(&0)`; `Cx(&0)`] THEN
      MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"]
       [COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; MGSN_MODULE_ARITH;
        GROUP_MUL_LID; GROUP_ID];
      GEN_TAC THEN
      USE_THEN "nnd" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
      DISCH_THEN(X_CHOOSE_THEN `gw:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
      USE_THEN "K" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`gw:complex->complex`; `gw:complex->complex`; `--Cx(&1)`;
        `Cx(&0)`] THEN
      MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"] [MGSN_MODULE_ARITH] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      MATCH_MP_TAC GROUP_INV THEN USE_THEN "kin" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN GEN_TAC THEN
      USE_THEN "nnd" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g1:complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
       (X_CHOOSE_THEN `g2:complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      USE_THEN "K" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`g1:complex->complex`; `g2:complex->complex`; `Cx(&1)`; `Cx(&1)`] THEN
      MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"] [MGSN_MODULE_ARITH];
      X_GEN_TAC `d:complex` THEN GEN_TAC THEN
      MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"]
       [CARRIER_SUBRING_GENERATED_SUBRING] THEN
      USE_THEN "nnd" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `gw:complex->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      USE_THEN "K" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`gw:complex->complex`; `gw:complex->complex`; `d:complex`;
        `Cx(&0)`] THEN
      MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"] [MGSN_MODULE_ARITH] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
      MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"] [MGSN_MODULE_ARITH]];
    ALL_TAC] THEN
  (* The stability under T_l - t. *)
  MAP_EVERY X_GEN_TAC [`l:num`; `t:complex`] THEN GEN_TAC THEN
  USE_THEN "nnd" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o funpow 3 RAND_CONV) [th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `gw:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))))) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`; `gw:complex->complex`; `l:num`; `t:complex`]
   MGSN_SHIFT_CLASS) THEN
  MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`; `hecke l 2 (gw:complex->complex)`;
    `gw:complex->complex`; `Cx(&1)`; `--(t:complex)`] MGSN_CLASS_LINEAR) THEN
  MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "qc") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`os:complex->bool`; `kf:K ring`; `pl:complex->K`; `n * m EXP 2`;
    `l:num`; `gw:complex->complex`] MGSN_HECKE_KERNEL) THEN
  MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_0]; DISCH_TAC] THEN
  USE_THEN "nnd" (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC
   `\z:complex. Cx(&1) * hecke l 2 (gw:complex->complex) z + --t * gw z` THEN
  MLCOEFF_ASM_SIMP_TAC ["nnd"; "K"] []);;

(* The inclusion of the lattice in wt, followed by the multiplication by a   *)
(* complex number mc: a homomorphism over os of H^1 of the lattice into H^1  *)
(* of wt that commutes with the T_l - tl l, and carries the class of a       *)
(* crossed homomorphism f into the lattice to mc times the class of f.       *)
let MGSN_INCLUSION_SCALED = prove
 (`!m n (xs:P->bool) a x0 os wt la tl (ix:num->bool) mc.
        mgs_torus_set m xs a x0 /\ ~(n = 0) /\
        os subring_of complex_ring /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        la SUBSET wt /\
        submodule (subring_generated complex_ring os)
          (product_module xs (\x:P. ring_module complex_ring)) la /\
        (!s y. s IN group_carrier
                     (general_linear_group (integer_mod_ring m)) /\
               y IN la
               ==> mgs_fun_act m a xs s y IN la) /\
        (!l. l IN ix ==> prime l /\ ~(l divides n * m) /\ tl l IN os)
        ==> ?j. module_homomorphism (subring_generated complex_ring os)
                 (hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs)),
                  hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))) j /\
                (!l y. l IN ix /\
                       y IN group_carrier(FST(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))))
                       ==> j (group_div
                               (FST(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))))
                               (ml_hecke_coeff n
                (group_carrier(unit_group(integer_mod_ring n))) m
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (mgs_fun_act m a xs) l y)
                               (SND(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))) (tl l) y)) =
                           group_div
                            (FST(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))))
                            (ml_hecke_coeff n
                (group_carrier(unit_group(integer_mod_ring n))) m
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (mgs_fun_act m a xs) l (j y))
                            (SND(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))) (tl l) (j y))) /\
                (!f. f IN crossed_homomorphisms
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))
                     ==> j (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) la,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs)) f) =
                         SND(hcoh_h1_space
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs))) mc
                          (hcoh_h1pi
                (subgroup_generated (special_linear_group integer_ring)
                  (cohcarrier_gamma_h n
                    (group_carrier(unit_group(integer_mod_ring n)))))
                (subgroup_generated
                  (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
                 SND(product_module xs (\x:P. ring_module complex_ring)))
                (ml_red_act m (mgs_fun_act m a xs)) f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ml_h1_coeff] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "stab") (LABEL_TAC "good")))))))) THEN
  (* The modules: all functions, wt and the lattice, over os. *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGSA_FUN_MODULE) THEN
  SUBGOAL_THEN
   `group_module (subring_generated complex_ring os)
     (general_linear_group (integer_mod_ring m))
     (product_module xs (\x:P. ring_module complex_ring))
     (mgs_fun_act m a xs)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSN_SUBRING_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_submodule (subring_generated complex_ring os)
     (general_linear_group (integer_mod_ring m))
     (product_module xs (\x:P. ring_module complex_ring))
     (mgs_fun_act m a xs) wt /\
    group_submodule (subring_generated complex_ring os)
     (general_linear_group (integer_mod_ring m))
     (product_module xs (\x:P. ring_module complex_ring))
     (mgs_fun_act m a xs) la`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_submodule]) THEN
    ASM_SIMP_TAC[MGSN_SUBRING_SUBMODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_coeff_module (subring_generated complex_ring os) m
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (mgs_fun_act m a xs) /\
    ml_coeff_module (subring_generated complex_ring os) m
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (mgs_fun_act m a xs) /\
    ml_coeff_module complex_ring m
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (mgs_fun_act m a xs)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism (subring_generated complex_ring os)
     (general_linear_group (integer_mod_ring m))
     ((subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) la,
       SND(product_module xs (\x:P. ring_module complex_ring))),
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring))))
     (mgs_fun_act m a xs,mgs_fun_act m a xs) (\y:P->complex. y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                group_homomorphism; FST; SND;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    REPEAT(FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP)) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID];
    ALL_TAC] THEN
  (* The map of H^1 induced by the inclusion; the multiplication by mc. *)
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`;
    `\y:P->complex. y`] MLCOEFF_H1_MAP_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `mc:complex`] MODULE_HOMOMORPHISM_SCALAR_GEN) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `os:complex->bool`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `SND (ml_h1_coeff n
           (group_carrier(unit_group(integer_mod_ring n))) m
           (subgroup_generated
             (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
            SND(product_module xs (\x:P. ring_module complex_ring)))
           (mgs_fun_act m a xs)) (mc:complex)`]
   MGSN_SUBRING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "eh") THEN
  EXISTS_TAC
   `SND (ml_h1_coeff n
          (group_carrier(unit_group(integer_mod_ring n))) m
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs)) (mc:complex) o
    hcoh_h1_map
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (ml_red_act m (mgs_fun_act m a xs)) (\y:P->complex. y)` THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `(ml_h1_coeff n
        (group_carrier(unit_group(integer_mod_ring n))) m
        (subgroup_generated
          (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
         SND(product_module xs (\x:P. ring_module complex_ring)))
        (mgs_fun_act m a xs))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* The commutation with T_l - tl l. *)
    GEN_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "good" (MP_TAC o SPEC `l:num`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["good"] [] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(group_carrier(unit_group(integer_mod_ring n)))
      subgroup_of unit_group(integer_mod_ring n)`
    ASSUME_TAC THENL [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(tl:num->complex) l IN ring_carrier (subring_generated complex_ring os)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(subring_generated complex_ring os)`; `n:num`;
      `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:
       int^2^2->(P->complex)->P->complex`;
      `l:num`] MLCOEFF_HECKE_ENDO) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `n:num`;
      `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:
       int^2^2->(P->complex)->P->complex`;
      `l:num`] MLCOEFF_HECKE_ENDO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "tz5" o el 5 o CONJUNCTS o
      MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
    DISCH_THEN(LABEL_TAC "tx0" o el 0 o CONJUNCTS o
      MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
    USE_THEN "ih" (fun th ->
      let cl = CONJUNCTS(MATCH_MP MODULE_HOMOMORPHISM_CLAUSES th) in
      LABEL_TAC "i0" (el 0 cl) THEN LABEL_TAC "i4" (el 4 cl) THEN
      LABEL_TAC "i5" (el 5 cl)) THEN
    USE_THEN "eh" (fun th ->
      let cl = CONJUNCTS(MATCH_MP MODULE_HOMOMORPHISM_CLAUSES th) in
      LABEL_TAC "e4" (el 4 cl) THEN LABEL_TAC "e5" (el 5 cl)) THEN
    MP_TAC(ISPECL
     [`(subring_generated complex_ring os)`; `n:num`;
      `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:
       int^2^2->(P->complex)->P->complex`] MLCOEFF_H1_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "xsm" o MATCH_MP MODULE_SMUL_GEN) THEN
    MP_TAC(ISPECL
     [`(subring_generated complex_ring os)`; `n:num`;
      `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:
       int^2^2->(P->complex)->P->complex`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:
       int^2^2->(P->complex)->P->complex`;
      `\y:P->complex. y`; `l:num`; `y:(int^2^2->P->complex)->bool`]
     MLCOEFF_HECKE_NATURAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nat") THEN
    SUBGOAL_THEN
     `ml_hecke_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs) l y IN
      group_carrier(FST
       (ml_h1_coeff n
         (group_carrier(unit_group(integer_mod_ring n))) m
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring)))
         (mgs_fun_act m a xs))) /\
      SND
       (ml_h1_coeff n
         (group_carrier(unit_group(integer_mod_ring n))) m
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring)))
         (mgs_fun_act m a xs))
       ((tl:num->complex) l) y IN
      group_carrier(FST
       (ml_h1_coeff n
         (group_carrier(unit_group(integer_mod_ring n))) m
         (subgroup_generated
           (FST(product_module xs (\x:P. ring_module complex_ring))) la,
          SND(product_module xs (\x:P. ring_module complex_ring)))
         (mgs_fun_act m a xs)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "tx0" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "xsm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    W(fun (asl,w) ->
      let dv = rand(rand(lhand w)) in
      let aa = lhand dv and bb = rand dv in
      let yv = rand bb in
      MAP_EVERY (fun t ->
        USE_THEN "i0" (MP_TAC o SPEC t) THEN
        MLCOEFF_ASM_REWRITE_TAC ["i0"] [] THEN DISCH_TAC) [yv; aa; bb]) THEN
    USE_THEN "ih" (fun ihth -> W(fun (asl,w) ->
      let ist = rand(concl ihth) in
      let dv = rand(rand(lhand w)) in
      let aa = lhand dv and bb = rand dv in
      let yv = rand bb and tlv = rand(rator bb) in
      USE_THEN "i4" (MP_TAC o SPECL [aa; bb]) THEN
      USE_THEN "e4" (MP_TAC o SPECL [mk_comb(ist,aa); mk_comb(ist,bb)]) THEN
      USE_THEN "i5" (MP_TAC o SPECL [tlv; yv]) THEN
      USE_THEN "e5" (MP_TAC o SPECL [tlv; mk_comb(ist,yv)]) THEN
      USE_THEN "tz5" (MP_TAC o SPECL [`mc:complex`; mk_comb(ist,yv)]))) THEN
    MLCOEFF_ASM_REWRITE_TAC ["i4"; "e4"; "i5"; "e5"; "tz5"; "nat"]
     [COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(LABEL_TAC "q5") THEN DISCH_THEN(LABEL_TAC "q4") THEN
    DISCH_THEN(LABEL_TAC "q3") THEN DISCH_THEN(LABEL_TAC "q2") THEN
    DISCH_THEN SUBST1_TAC THEN REMOVE_THEN "q2" SUBST1_TAC THEN
    REMOVE_THEN "q3" SUBST1_TAC THEN REMOVE_THEN "q4" SUBST1_TAC THEN
    USE_THEN "nat" (SUBST1_TAC o SYM) THEN REMOVE_THEN "q5" SUBST1_TAC THEN
    REFL_TAC;
    ALL_TAC] THEN
  (* The class of a crossed homomorphism into the lattice. *)
  X_GEN_TAC `f:int^2^2->P->complex` THEN DISCH_THEN(LABEL_TAC "fin") THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `\y:P->complex. y`; `f:int^2^2->P->complex`] MLCOEFF_H1_MAP_H1PI) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCOEFF_GROUP_MODULE_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ETA_AX; RESTRICTION_FIXPOINT] THEN
  USE_THEN "fin" (MP_TAC o CONJUNCT1 o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
  REWRITE_TAC[]);;

(* Lemma AN: a cusp form with coefficients in os, first coefficient 1 and    *)
(* PHI in wt that is an eigenform of the T_l modulo the kernel of pl gives   *)
(* the system of its eigenvalues modulo the kernel in H^1 of the reduction   *)
(* of the lattice.                                                           *)
let MG_S_LEMMA_AN = prove
 (`!m n (xs:P->bool) a x0 os (kf:K ring) pl wt (vm:B group#(K->B->B)) ra
  fw tl sp th.
     mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
       mgs_res_ring os kf pl /\
     group_submodule complex_ring (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module complex_ring))
       (mgs_fun_act m a xs) wt /\
     mgs_lattice_reduction m xs a os kf pl wt vm ra /\
     cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
     (!j. qcoefficient (&1) fw j IN os) /\ qcoefficient (&1) fw 1 = Cx(&1) /\
     (!z. z IN upper_halfplane
          ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides n * m)
          ==> tl l IN os /\ pl(tl l) = th(INL l) /\
              !j. qcoefficient (&1) (hecke l 2 fw) j -
                  tl l * qcoefficient (&1) fw j
                  IN os /\
                  pl(qcoefficient (&1) (hecke l 2 fw) j -
                     tl l * qcoefficient (&1) fw j) =
                  ring_0 kf)
     ==> ml_coeff_eigen n (group_carrier(unit_group(integer_mod_ring (n)))) m
       vm ra sp th`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mgs_res_ring; mgs_lattice_reduction] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "qos")
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "cong")))))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `la:(P->complex)->bool`
   (X_CHOOSE_THEN `bs:(P->complex)->bool`
    (X_CHOOSE_THEN `u:(P->complex)->B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "usm") (CONJUNCTS_THEN2 (LABEL_TAC "ueq")
          (LABEL_TAC "uker")))))))))))))) THEN
  (* The ring, the modules over it, the group of units. *)
  SUBGOAL_THEN `coprime(n:num,m)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COPRIME_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `ml_coeff_module (kf:K ring) m (vm:B group#(K->B->B)) ra`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ml_coeff_module]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`; `kf:K ring`; `pl:complex->K`]
   MLCOEFF_DVR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGSA_FUN_MODULE) THEN
  SUBGOAL_THEN
   `group_module (subring_generated complex_ring os)
     (general_linear_group (integer_mod_ring m))
     (product_module xs (\x:P. ring_module complex_ring))
     (mgs_fun_act m a xs)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MGSN_SUBRING_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_coeff_module (subring_generated complex_ring os) m
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (mgs_fun_act m a xs)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN
    ASM_REWRITE_TAC[group_submodule];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(product_module xs (\x:P. ring_module complex_ring))`;
    `la:(P->complex)->bool`] SUBMODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(group_carrier(unit_group(integer_mod_ring n)))
    subgroup_of unit_group(integer_mod_ring n)`
  ASSUME_TAC THENL [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  (* Either there is a proper submodule of H^1 of the lattice that holds   *)
  (* the multiples by nonunits and the images of the T_l - tl l, or not.   *)
  ASM_CASES_TAC
   `?zs. submodule (subring_generated complex_ring os)
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)) zs /\
         ~(zs = group_carrier(FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))) /\
         (!c y. c IN ring_carrier (subring_generated complex_ring os) /\
                ~(ring_unit (subring_generated complex_ring os) c) /\
                y IN group_carrier(FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))
                ==> SND
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)) c y IN zs) /\
         (!l y. prime l /\ ~(l IN sp) /\ ~(l divides n * m) /\
                y IN group_carrier(FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))
                ==> group_div (FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))
                     (ml_hecke_coeff n
          (group_carrier(unit_group(integer_mod_ring n))) m
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) la,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs) l y)
                     (SND
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)) ((tl:num->complex) l) y) IN zs)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `zs:((int^2^2->P->complex)->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`n:num`;
      `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
      `(subring_generated complex_ring os)`; `kf:K ring`; `pl:complex->K`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:
       int^2^2->(P->complex)->P->complex`;
      `vm:B group#(K->B->B)`; `ra:int^2^2->B->B`;
      `u:(P->complex)->B`; `tl:num->complex`; `sp:num->bool`;
      `th:num+int->K`; `zs:((int^2^2->P->complex)->bool)->bool`]
     MGSN_REDUCE_PROPER) THEN
    ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    REWRITE_TAC[FST; SND] THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MLCOEFF_ASM_SIMP_TAC ["usm"; "ueq"; "uker"; "cong"]
     [CARRIER_SUBGROUP_GENERATED_SUBGROUP; CARRIER_SUBRING_GENERATED_SUBRING;
      ring_kernel; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(EXISTS_TAC `bs:(P->complex)->bool` THEN ASM_REWRITE_TAC[] THEN NO_TAC)
    THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["cong"] [] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* No such submodule: a contradiction. *)
  POP_ASSUM(LABEL_TAC "nozs" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `group_submodule (subring_generated complex_ring os)
     (general_linear_group (integer_mod_ring m))
     (product_module xs (\x:P. ring_module complex_ring))
     (mgs_fun_act m a xs) wt`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_submodule] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_submodule]) THEN
    ASM_SIMP_TAC[MGSN_SUBRING_SUBMODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ml_coeff_module (subring_generated complex_ring os) m
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (mgs_fun_act m a xs) /\
    ml_coeff_module complex_ring m
     (subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))
     (mgs_fun_act m a xs)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ml_coeff_module] THEN CONJ_TAC THEN
    MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `bs:(P->complex)->bool`] MODULE_BASIS_IMP_FINITELY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_H1_NOETHERIAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Nakayama: every submodule with the images of the T_l - tl l is all. *)
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `\l y. group_div (FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))
          (ml_hecke_coeff n
          (group_carrier(unit_group(integer_mod_ring n))) m
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) la,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs) l y)
          (SND
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)) ((tl:num->complex) l) y)`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides n * m)}`]
   MGSN_NAKAYAMA_FAMILY) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:((int^2^2->P->complex)->bool)->bool` THEN STRIP_TAC THEN
    USE_THEN "nozs" (MP_TAC o
      SPEC `z:((int^2^2->P->complex)->bool)->bool`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["nozs"] [];
    DISCH_THEN(LABEL_TAC "hh")] THEN
  (* The operators T_l - tl l on H^1 of the lattice and on H^1 of wt. *)
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `ml_hecke_coeff n
      (group_carrier(unit_group(integer_mod_ring n))) m
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) la,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (mgs_fun_act m a xs)`;
    `tl:num->complex`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides n * m)}`]
   MODULE_COMMUTING_FAMILY_SHIFT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCOEFF_HECKE_ENDO THEN ASM_REWRITE_TAC[];
        USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
        MLCOEFF_ASM_REWRITE_TAC ["cong"] [] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
      MAP_EVERY X_GEN_TAC
       [`l:num`; `l':num`; `y:(int^2^2->P->complex)->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
      MP_TAC(SPECL [`n:num`; `m:num`; `l':num`] MLCOEFF_GOOD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MLCOEFF_HECKE_COMMUTE THEN
      EXISTS_TAC `(subring_generated complex_ring os)` THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `ml_hecke_coeff n
      (group_carrier(unit_group(integer_mod_ring n))) m
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (mgs_fun_act m a xs)`;
    `tl:num->complex`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides n * m)}`]
   MODULE_COMMUTING_FAMILY_SHIFT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCOEFF_HECKE_ENDO THEN ASM_REWRITE_TAC[];
        USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
        MLCOEFF_ASM_REWRITE_TAC ["cong"] [] THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
      MAP_EVERY X_GEN_TAC
       [`l:num`; `l':num`; `y:(int^2^2->P->complex)->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
      MP_TAC(SPECL [`n:num`; `m:num`; `l':num`] MLCOEFF_GOOD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MLCOEFF_HECKE_COMMUTE THEN
      EXISTS_TAC `(subring_generated complex_ring os)` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* The classes of H^1 of wt that are sums of multiples of lattice classes. *)
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `(ml_h1_coeff n
       (group_carrier(unit_group(integer_mod_ring n))) m
       (subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
        SND(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_fun_act m a xs))`;
    `\l y. group_div (FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))
          (ml_hecke_coeff n
          (group_carrier(unit_group(integer_mod_ring n))) m
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) la,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs) l y)
          (SND
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) la,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)) ((tl:num->complex) l) y)`;
    `\l y. group_div (FST
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)))
          (ml_hecke_coeff n
          (group_carrier(unit_group(integer_mod_ring n))) m
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs) l y)
          (SND
          (ml_h1_coeff n
            (group_carrier(unit_group(integer_mod_ring n))) m
            (subgroup_generated
              (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
             SND(product_module xs (\x:P. ring_module complex_ring)))
            (mgs_fun_act m a xs)) ((tl:num->complex) l) y)`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides n * m)}`]
   MGSN_COINVARIANT_SPAN) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:((int^2^2->P->complex)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "z0mul")
     (CONJUNCTS_THEN2 (LABEL_TAC "z0j") (LABEL_TAC "z0n"))))) THEN
  (* Every class of H^1 of wt lies in z0: base change from the lattice. *)
  SUBGOAL_THEN
   `finitely_generated_group
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COHCARRIER_GAMMA_H_FINITELY_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(product_module xs (\x:P. ring_module complex_ring))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[ml_coeff_module] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`(subring_generated complex_ring os)`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) la,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_submodule complex_ring
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))
     (product_module xs (\x:P. ring_module complex_ring))
     (ml_red_act m (mgs_fun_act m a xs)) wt /\
    (!s (y:P->complex). s IN group_carrier
            (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h n
                (group_carrier(unit_group(integer_mod_ring n))))) /\
           y IN la
           ==> (ml_red_act m (mgs_fun_act m a xs)) s y IN la)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_submodule complex_ring
       (general_linear_group (integer_mod_ring m))
       (product_module xs (\x:P. ring_module complex_ring))
       (mgs_fun_act m a xs) wt`
    MP_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_submodule; ml_red_act] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wst")) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `y:P->complex`] THEN STRIP_TAC THENL
     [USE_THEN "wst" MATCH_MP_TAC; USE_THEN "stab" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLCOEFF_RED_IN_GL THEN
    MP_TAC(ISPECL
     [`special_linear_group integer_ring:(int^2^2)group`;
      `cohcarrier_gamma_h n
        (group_carrier(unit_group(integer_mod_ring n)))`]
     GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `xs:P->bool`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `os:complex->bool`;
    `wt:(P->complex)->bool`;
    `la:(P->complex)->bool`;
    `bs:(P->complex)->bool`;
    `z0:((int^2^2->P->complex)->bool)->bool`] MGSN_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[GSYM ml_h1_coeff] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`mc:complex`; `f:int^2^2->P->complex`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `os:complex->bool`; `wt:(P->complex)->bool`;
      `la:(P->complex)->bool`; `tl:num->complex`;
      `{l | prime l /\ ~(l IN sp) /\ ~(l divides n * m)}`;
      `mc:complex`] MGSN_INCLUSION_SCALED) THEN
    ASM_REWRITE_TAC[GSYM ml_h1_coeff; IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "cong" (MP_TAC o SPEC `l:num`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["cong"] [] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `j:((int^2^2->P->complex)->bool)->(int^2^2->P->complex)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPEC `f:int^2^2->P->complex`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "z0j" (MP_TAC o SPECL
     [`j:((int^2^2->P->complex)->bool)->(int^2^2->P->complex)->bool`;
      `hcoh_h1pi
        (subgroup_generated (special_linear_group integer_ring)
          (cohcarrier_gamma_h n
            (group_carrier(unit_group(integer_mod_ring n)))))
        (subgroup_generated
          (FST(product_module xs (\x:P. ring_module complex_ring))) la,
         SND(product_module xs (\x:P. ring_module complex_ring)))
        (ml_red_act m (mgs_fun_act m a xs))
        (f:int^2^2->P->complex)`]) THEN
    MLCOEFF_ASM_REWRITE_TAC ["z0j"] [] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`(subring_generated complex_ring os)`;
      `(subgroup_generated (special_linear_group integer_ring)
         (cohcarrier_gamma_h n
           (group_carrier(unit_group(integer_mod_ring n)))))`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring))) la,
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
       int^2^2->(P->complex)->P->complex`;
      `f:int^2^2->P->complex`] MLCOEFF_H1PI_IN) THEN
    ASM_REWRITE_TAC[GSYM ml_h1_coeff];
    DISCH_THEN(LABEL_TAC "bc")] THEN
  (* The class of fw lies in z0. *)
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fw:complex->complex`; `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "bc" (MP_TAC o SPEC
   `mgs_cocycle m n xs (a:int^2^2->P->P) x0 fw`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["bc"] [] THEN DISCH_TAC THEN
  (* The classes of the cusp forms with PHI in wt and all coefficients in *)
  (* the kernel of pl: a submodule stable under the T_l - tl l.           *)
  SUBGOAL_THEN
   `?nn. !x. x IN nn <=>
        ?gw. cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) gw /\
             (!z. z IN upper_halfplane
                  ==> mgs_phi m n (&2) (chi_0 n) xs a x0 gw z IN wt) /\
             (!j. qcoefficient (&1) gw j IN os /\
                  (pl:complex->K) (qcoefficient (&1) gw j) = ring_0 kf) /\
             x = hcoh_h1pi
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h n
                  (group_carrier(unit_group(integer_mod_ring n)))))
              (subgroup_generated
                (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
               SND(product_module xs (\x:P. ring_module complex_ring)))
              (ml_red_act m (mgs_fun_act m a xs))
              (mgs_cocycle m n xs (a:int^2^2->P->P) x0 gw)`
   (X_CHOOSE_THEN `nn:((int^2^2->P->complex)->bool)->bool`
     (LABEL_TAC "nnd")) THENL
   [REWRITE_TAC[IN; GSYM SKOLEM_THM; EXISTS_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `os:complex->bool`; `kf:K ring`; `pl:complex->K`;
    `wt:(P->complex)->bool`; `fw:complex->complex`;
    `nn:((int^2^2->P->complex)->bool)->bool`] MGSN_FORM_CLASSES) THEN
  MLCOEFF_ASM_REWRITE_TAC ["nnd"] [GSYM ml_h1_coeff] THEN
  ANTS_TAC THENL [USE_THEN "nnd" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nnst")) THEN
  (* The class of fw lies in that submodule. *)
  USE_THEN "z0n" (MP_TAC o SPECL
   [`nn:((int^2^2->P->complex)->bool)->bool`;
    `hcoh_h1pi
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (ml_red_act m (mgs_fun_act m a xs))
      (mgs_cocycle m n xs (a:int^2^2->P->P) x0 fw)`]) THEN
  MLCOEFF_ASM_REWRITE_TAC ["z0n"; "nnd"] [] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `y:(int^2^2->P->complex)->bool`] THEN
      STRIP_TAC THEN USE_THEN "nnst" MATCH_MP_TAC THEN
      MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN
      USE_THEN "cong" (MP_TAC o SPEC `i:num`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["cong"; "nnd"] [] THEN SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `wt:(P->complex)->bool`; `fw:complex->complex`; `i:num`;
      `(tl:num->complex) i`] MGSN_SHIFT_CLASS) THEN
    MLCOEFF_ASM_REWRITE_TAC ["nnd"] [GSYM ml_h1_coeff] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `wt:(P->complex)->bool`; `hecke i 2 fw`; `fw:complex->complex`;
      `Cx(&1)`; `--((tl:num->complex) i)`] MGSN_CLASS_LINEAR) THEN
    MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "qd") (K ALL_TAC)))) THEN
    USE_THEN "nnd" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `\z. Cx(&1) * hecke i 2 fw z + --(tl i) * fw z` THEN
    MLCOEFF_ASM_REWRITE_TAC ["nnd"] [] THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[COMPLEX_RING
     `Cx(&1) * (x:complex) + --t * y = x - t * y`] THEN
    USE_THEN "cong" (MP_TAC o SPEC `i:num`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["cong"; "nnd"] [] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "nnd" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `gw:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "gker") (LABEL_TAC "keq"))))) THEN
  (* The difference of fw and gw has the zero class. *)
  MP_TAC(ISPECL
   [`complex_ring`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `n:num`;
    `(group_carrier(unit_group(integer_mod_ring n)))`; `m:num`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:
     int^2^2->(P->complex)->P->complex`] MLCOEFF_H1_MODULE) THEN
  ASM_REWRITE_TAC[ml_h1_coeff] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `gw:complex->complex`; `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `mgs_cocycle m n xs (a:int^2^2->P->P) x0 gw`] MLCOEFF_H1PI_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`hcoh_h1_space
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (ml_red_act m (mgs_fun_act m a xs))`;
    `hcoh_h1pi
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (ml_red_act m (mgs_fun_act m a xs))
      (mgs_cocycle m n xs (a:int^2^2->P->P) x0 gw)`]
   MGSN_MODULE_ARITH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`; `fw:complex->complex`; `gw:complex->complex`;
    `Cx(&1)`; `--Cx(&1)`] MGSN_CLASS_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT2))) THEN
  MP_TAC(ISPECL
   [`FST(hcoh_h1_space
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (ml_red_act m (mgs_fun_act m a xs)))`;
    `hcoh_h1pi
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (subgroup_generated
        (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
       SND(product_module xs (\x:P. ring_module complex_ring)))
      (ml_red_act m (mgs_fun_act m a xs))
      (mgs_cocycle m n xs (a:int^2^2->P->P) x0 gw)`]
   GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  (* Hence its cocycle is principal, and the difference is zero. *)
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `\z. Cx(&1) * (fw:complex->complex) z + --Cx(&1) * gw z`;
    `wt:(P->complex)->bool`] MG_S_B_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `mgs_cocycle m n xs (a:int^2^2->P->P) x0
      (\z. Cx(&1) * (fw:complex->complex) z + --Cx(&1) * gw z)`]
   MLCOEFF_H1PI_EQ_ID) THEN
  MP_TAC(ISPECL
   [`(subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))`;
    `(subgroup_generated
       (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
      SND(product_module xs (\x:P. ring_module complex_ring)))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `mgs_cocycle m n xs (a:int^2^2->P->P) x0
      (\z. Cx(&1) * (fw:complex->complex) z + --Cx(&1) * gw z)`]
   PRINCIPAL_CROSSED_HOMOMORPHISMS_ALT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `\z. Cx(&1) * (fw:complex->complex) z + --Cx(&1) * gw z`;
    `wt:(P->complex)->bool`] MG_S_B_NONZERO) THEN
  ASM_REWRITE_TAC[COMPLEX_RING
   `Cx(&1) * (x:complex) + --Cx(&1) * y = Cx(&0) <=> x = y`] THEN
  DISCH_TAC THEN
  (* The first coefficients: 1 lies in the kernel of pl. *)
  MP_TAC(ISPECL
   [`&1:real`; `fw:complex->complex`; `gw:complex->complex`]
   QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `1`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  USE_THEN "gker" (MP_TAC o CONJUNCT2 o SPEC `1`) THEN
  MP_TAC(ISPECL
   [`os:complex->bool`; `kf:K ring`; `pl:complex->K`] MGSN_KERNEL) THEN
  MLCOEFF_ASM_REWRITE_TAC ["gker"] [] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention setting as they were.                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_an_saved_interface;;
type_invention_error := mg_s_an_saved_tie;;
