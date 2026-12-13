(* ========================================================================= *)
(* Weil differentials and Riemann-Roch in Weil form (Stichtenoth             *)
(* 1.5.6-1.5.17), the genus theorems, and the constants curve_genus and      *)
(* curve_weil_space.                                                         *)
(*                                                                           *)
(* The definitions:                                                          *)
(* - curve_genus (k,l) h = curve_speciality_index (k,l) h frag_0, the index  *)
(*   of speciality at the zero divisor (the dimension of H1(0)). The         *)
(*   theorems about the genus through a canonical divisor state that formula *)
(*   written out.                                                            *)
(* - curve_weil_space (k,l) h d = Omega(D), the k-linear forms on the        *)
(*   repartitions (dual_module of curve_adele_space) vanishing on A(D) and   *)
(*   on the constant families RESTRICTION {w | curve_place (k,l) h w} (\w.   *)
(*   x).                                                                     *)
(* The 23 theorems whose statements contain the two definitions written out  *)
(* are named NAME_EXPLICIT, and the same names state them through the        *)
(* constants in the last two sections, with CURVE_GENUS_TRANSPORT            *)
(* (curvetransport.ml's CURVE_SPECIALITY_INDEX_TRANSPORT is its written-out  *)
(* form) and bridges to the genus of curvegenus.ml:                          *)
(* CURVE_GENUS_SPECIALITY_REACHED, _REACHED, _CURVE, _RATFUNC (k(x) has      *)
(* genus 0 over any field) and _RIEMANN_ROCH (with the divisor W of a        *)
(* nonzero Weil differential: RR, deg W = 2g - 2, ell W = g).                *)
(*                                                                           *)
(* Omega(D) is the annihilator of A(D) + K (CURVE_WEIL_SPACE_ANNIHILATOR),   *)
(* so it is the dual of A/(A(D) + K): finite once the genus is reached, of   *)
(* dimension i(D) (CURVE_WEIL_SPACE_FINITE, _DIMENSION; in any dimension     *)
(* with the finrank convention, CURVE_SPECIALITY_INDEX_WEIL_SPACE), antitone *)
(* in D, and a module over l: x om (om after multiplication by x on the      *)
(* repartitions) is in Omega(D + (x)) (CURVE_WEIL_SPACE_SMUL) and faithful.  *)
(* A repartition annihilated by Omega(D - T) is in A(D - T) + K              *)
(* (CURVE_WEIL_APPROXIMATION, by a separating linear form,                   *)
(* DUAL_MODULE_SEPARATION).                                                  *)
(*                                                                           *)
(* Rank one (CURVE_WEIL_RANK_ONE, Stichtenoth 1.5.9): two nonzero Weil       *)
(* differentials differ by a unique function. A nonzero om has a largest     *)
(* divisor W with om in Omega(W) (CURVE_WEIL_DIVISOR_EXISTS), x |-> x om is  *)
(* an isomorphism L(W - D) -> Omega(D), so i(D) = ell(W - D)                 *)
(* (CURVE_SPECIALITY_INDEX_WEIL_DIVISOR), and Riemann-Roch holds with kc = W *)
(* and g = curve_genus (CURVE_RIEMANN_ROCH_EXISTS, CURVE_RR_GENUS_ALGCLOSED, *)
(* CURVE_GENUS_RIEMANN_ROCH); g is unique (CURVE_RR_GENUS_UNIQUE), and       *)
(* ell(D) = deg D + 1 - g in degree >= 2g - 1                                *)
(* (CURVE_ELL_LARGE_DEGREE_ALGCLOSED). The genus theorems: strong            *)
(* approximation (CURVE_STRONG_APPROXIMATION), exact values with the L(D)    *)
(* conditions on a set s of places (CURVE_LSPACE_ON_EXACT_VALUE), a function *)
(* with a pole at one place only (CURVE_POLE_ONLY_AT_PERFECT), the multiples *)
(* of a pole divisor (CURVE_ELL_POLE_MULTIPLES_ALGCLOSED), Riemann's         *)
(* inequality for curves of finite type (CURVE_RIEMANN_INEQUALITY_EXISTS),   *)
(* k(x) has genus 0 and Riemann-Roch with -2 infinity over any k             *)
(* (RATFUNC_GENUS_ZERO, CURVE_GENUS_RATFUNC, RATFUNC_RIEMANN_ROCH), and two  *)
(* section theorems under Riemann-Roch.                                      *)
(*                                                                           *)
(* x om is RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h))) (\a.  *)
(* om(RESTRICTION {w | curve_place (k,l) h w} (\w. ring_mul l x (a w)))); om *)
(* nonzero is ~(!a. ... ==> om a = ring_0 k); the module of the Weil         *)
(* differentials is the union of the Omega(D).                               *)
(*                                                                           *)
(* CURVE_WEIL_CANONICAL_RIEMANN_ROCH: over a perfect constant field there is *)
(* a divisor W with ell D - ell (W - D) = deg D + 1 - g for every divisor D. *)
(* No new constants.                                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 69 of the 103 theorems of this file are kept. *)

needs "FLT/curveadeles.ml";;
needs "FLT/curvezeros.ml";;
needs "FLT/curvelinsys.ml";;
needs "FLT/curvetransport.ml";;

(* ------------------------------------------------------------------------- *)
(* The constants                                                             *)
(* ------------------------------------------------------------------------- *)

let curve_genus = new_definition
 `curve_genus (k:A ring,l:B ring) (h:A->B) =
        curve_speciality_index (k,l) h frag_0`;;

let curve_weil_space = new_definition
 `curve_weil_space (k:A ring,l:B ring) (h:A->B) (d:(B->bool)frag) =
        {f | f IN group_carrier
                   (FST(dual_module k (curve_adele_space (k,l) h))) /\
             (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
             (!x. x IN ring_carrier l /\
                  RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                  group_carrier(FST(curve_adele_space (k,l) h))
                  ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                      ring_0 k)}`;;

(* ------------------------------------------------------------------------- *)
(* Linear algebra over a field: annihilators and separation                  *)
(* ------------------------------------------------------------------------- *)

(* A linear form vanishes on the span of s iff it vanishes on s              *)
let DUAL_MODULE_VANISH_SPAN = prove
 (`!r (M:B group#(A->B->B)) f s.
        module r M /\ f IN group_carrier(FST(dual_module r M))
        ==> ((!x. x IN module_span r M s ==> f x = ring_0 r) <=>
             (!x. x IN group_carrier(FST M) /\ x IN s ==> f x = ring_0 r))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `f:B->A`; `s:B->bool`] THEN
  STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
                 `f:B->A`] SUBMODULE_GROUP_KERNEL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    MATCH_MP_TAC IN_DUAL_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) s SUBSET
    group_kernel (G,ring_additive_group r) (f:B->A)`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_INTER; group_kernel; IN_ELIM_THM;
                RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM; RING_ADDITIVE_GROUP] THEN
    MESON_TAC[]]);;

(* The linear forms vanishing on a subset of M form a submodule of the dual  *)
let DUAL_MODULE_ANNIHILATOR_SUBMODULE = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ s SUBSET group_carrier(FST M)
        ==> submodule r (dual_module r M)
             {f | f IN group_carrier(FST(dual_module r M)) /\
                  !x. x IN s ==> f x = ring_0 r}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `ring_module(r:A ring)`;
                 `s:B->bool`; `{ring_0 r:A}`]
    SUBMODULE_HOM_MODULE_PRESERVING) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; GSYM DUAL_MODULE_GEN; IN_SING] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group(r:A ring)`;
                 `ring_mul(r:A ring)`] SUBMODULE_TRIVIAL) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP]);;

(* The linear forms vanishing on a submodule u are the dual of M/u: when     *)
(* M/u is finitely generated (M need not be), so are they, of dimension      *)
(* dim M/u                                                                   *)
let DUAL_MODULE_ANNIHILATOR_QUOTIENT = prove
 (`!r (M:B group#(A->B->B)) u.
        field r /\ module r M /\ submodule r M u /\
        finitely_generated_module r (quotient_module M u)
        ==> finitely_generated_module r
              (subgroup_generated (FST(dual_module r M))
                 {f | f IN group_carrier(FST(dual_module r M)) /\
                      !x. x IN u ==> f x = ring_0 r},
               SND(dual_module r M)) /\
            module_dimension r
              (subgroup_generated (FST(dual_module r M))
                 {f | f IN group_carrier(FST(dual_module r M)) /\
                      !x. x IN u ==> f x = ring_0 r},
               SND(dual_module r M)) =
            module_dimension r (quotient_module M u)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u subgroup_of (G:B group) /\ (u:B->bool) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_module (G:B group,e:A->B->B) u` THEN
  SUBGOAL_THEN
   `module (r:A ring) (Q:(B->bool) group#(A->(B->bool)->(B->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism (r:A ring) ((G:B group,e:A->B->B),Q) (right_coset G u)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[MODULE_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST(Q:(B->bool) group#(A->(B->bool)->(B->bool))) =
                quotient_group G u`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[quotient_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `Q:(B->bool) group#(A->(B->bool)->(B->bool))`;
                 `right_coset (G:B group) u`]
    MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[module_epimorphism; PAIR];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(dual_module r
                               (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))
        ==> (RESTRICTION (group_carrier G) (\x:B. w(right_coset G u x)) =
             group_id(FST(dual_module r (G,e:A->B->B))) <=>
             w = group_id(FST(dual_module r Q)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:(B->bool)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`] DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:(B->bool) group#(A->(B->bool)->(B->bool))`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `w IN group_carrier(FST(dual_module r
             (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
    SUBGOAL_THEN `group_carrier(quotient_group G (u:B->bool)) =
                  IMAGE (right_coset G u) (group_carrier G)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THENL
     [X_GEN_TAC `y:B->bool` THEN
      ASM_CASES_TAC `(y:B->bool) IN IMAGE (right_coset G u)
                     (group_carrier G)` THEN
      ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o
          GEN_REWRITE_RULE I [IN_IMAGE]) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[]];
      X_GEN_TAC `x:B` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\w. RESTRICTION (group_carrier G) (\x:B. w(right_coset G u x)))
          (group_carrier(FST(dual_module r
                             (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))) =
    {f | f IN group_carrier(FST(dual_module r (G,e:A->B->B))) /\
         !x. x IN u ==> f x = ring_0 r}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`] DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:(B->bool) group#(A->(B->bool)->(B->bool))`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_carrier(quotient_group G (u:B->bool)) =
                  IMAGE (right_coset G u) (group_carrier G)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN u ==> right_coset G u x = u` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:(B->bool)->A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                       `ring_module(r:A ring)`;
                       `\x:B. (w:(B->bool)->A) (right_coset G u x)`]
          MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
        ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN
         `(\x:B. (w:(B->bool)->A) (right_coset G u x)) = w o right_coset G u`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `Q:(B->bool) group#(A->(B->bool)->(B->bool))` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `module_epimorphism (r:A ring) ((G:B group,e:A->B->B),Q)
          (right_coset G u)` THEN
        EXPAND_TAC "Q" THEN
        REWRITE_TAC[quotient_module; module_epimorphism] THEN
        SIMP_TAC[];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION] THEN
        UNDISCH_TAC `module_homomorphism (r:A ring)
          (Q:(B->bool) group#(A->(B->bool)->(B->bool)),ring_module r)
          (w:(B->bool)->A)` THEN
        EXPAND_TAC "Q" THEN
        REWRITE_TAC[quotient_module; module_homomorphism; ring_module;
                    group_homomorphism] THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RING_ADDITIVE_GROUP]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `f:B->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`;
                     `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
                     `f:B->A`] QUOTIENT_MODULE_UNIVERSAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM ring_module] THEN
        REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM;
                    RING_ADDITIVE_GROUP] THEN
        ASM_SMT_TAC[subgroup_of; SUBSET];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION (group_carrier(quotient_group G (u:B->bool)))
                    (g:(B->bool)->A)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(f:B->A) IN EXTENSIONAL (group_carrier (G:B group))` THEN
        REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
        DISCH_TAC THEN X_GEN_TAC `x:B` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`r:A ring`;
                       `Q:(B->bool) group#(A->(B->bool)->(B->bool))`;
                       `ring_module(r:A ring)`; `g:(B->bool)->A`]
          MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC `module_homomorphism (r:A ring)
                       (quotient_module (G:B group,e:A->B->B) u,
                        ring_additive_group r,ring_mul r)
                       (g:(B->bool)->A)` THEN
        ASM_REWRITE_TAC[ring_module]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `FST(dual_module r
                      (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`;
                 `SND(dual_module r
                      (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`;
                 `FST(dual_module r (G:B group,e:A->B->B))`;
                 `SND(dual_module r (G:B group,e:A->B->B))`;
                 `\w. RESTRICTION (group_carrier G)
                  (\x:B. (w:(B->bool)->A) (right_coset G u x))`]
    MODULE_DIMENSION_KERNEL_IMAGE) THEN
  REWRITE_TAC[PAIR] THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:(B->bool) group#(A->(B->bool)->(B->bool))`]
    MODULE_DIMENSION_DUAL_MODULE) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_comb(concl th) &&
          (try fst(dest_const(fst(strip_comb(concl th)))) =
           "module_homomorphism"
           with Failure _ -> false) &&
          can (find_term (fun t -> is_const t &&
                           fst(dest_const t) = "dual_module"))
              (concl th))) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  REWRITE_TAC[group_image] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_kernel (FST(dual_module r
                      (Q:(B->bool) group#(A->(B->bool)->(B->bool)))),
                  FST(dual_module r (G:B group,e:A->B->B)))
     (\w. RESTRICTION (group_carrier G)
      (\x:B. (w:(B->bool)->A) (right_coset G u x))) =
    {group_id(FST(dual_module r Q))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `w:(B->bool)->A` THEN
    ASM_CASES_TAC
     `(w:(B->bool)->A) IN group_carrier(FST(dual_module r
             (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))` THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[GROUP_ID; MODULE_DUAL_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `(subgroup_generated
                   (FST(dual_module r
                        (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))
                     {group_id(FST(dual_module r Q))},
                   SND(dual_module r Q))`] MODULE_DIMENSION_TRIVIAL) THEN
  REWRITE_TAC[FST] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL; SUBSET_REFL] THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `FST(dual_module r
                        (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`;
                   `SND(dual_module r
                        (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`;
                   `{group_id(FST(dual_module r
                       (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))}`]
      MODULE_SUBMODULE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `FST(dual_module r
                        (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`;
                   `SND(dual_module r
                        (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`]
      SUBMODULE_TRIVIAL) THEN
    ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE];
    ALL_TAC] THEN
  SIMP_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The repartitions: constant families and multiplication                    *)
(* ------------------------------------------------------------------------- *)

(* The ring operations of the repartitions on the constant families          *)
let CURVE_REPARTITION_CONSTANT_OPS = prove
 (`!k l (h:A->B) x y.
        ring_0 (restricted_product_ring {w | curve_place (k,l) h w}
                 (\w. l) (\w. w)) =
        RESTRICTION {w | curve_place (k,l) h w} (\w. ring_0 l) /\
        ring_neg (restricted_product_ring {w | curve_place (k,l) h w}
                   (\w. l) (\w. w))
                 (RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
        RESTRICTION {w | curve_place (k,l) h w} (\w. ring_neg l x) /\
        ring_add (restricted_product_ring {w | curve_place (k,l) h w}
                   (\w. l) (\w. w))
                 (RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                 (RESTRICTION {w | curve_place (k,l) h w} (\w. y)) =
        RESTRICTION {w | curve_place (k,l) h w} (\w. ring_add l x y) /\
        ring_mul (restricted_product_ring {w | curve_place (k,l) h w}
                   (\w. l) (\w. w))
                 (RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                 (RESTRICTION {w | curve_place (k,l) h w} (\w. y)) =
        RESTRICTION {w | curve_place (k,l) h w} (\w. ring_mul l x y)`,
  REWRITE_TAC[RESTRICTED_PRODUCT_RING; RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

(* For x with finitely many poles, the constant family of x is a             *)
(* repartition and multiplication by x is k-linear on the repartitions       *)
let CURVE_REPARTITION_SMUL_HOMOMORPHISM = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ x IN ring_carrier l /\
        FINITE {w | curve_place (k,l) h w /\ ~(x IN w)}
        ==> RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
            group_carrier(FST(curve_adele_space (k,l) h)) /\
            module_homomorphism k
             (curve_adele_space (k,l) h,curve_adele_space (k,l) h)
             (\a. RESTRICTION {w | curve_place (k,l) h w}
                    (\w. ring_mul l x (a w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_REPARTITION_MODULE) THEN
  REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CURVE_REPARTITION_CARRIER th]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
        FINITE_SUBSET) o check (is_comb o concl)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN COND_CASES_TAC THEN REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
          (\w. ring_mul l x (a w)) =
        ring_mul (restricted_product_ring
           {w | curve_place (k,l) h w} (\w. l) (\w. w))
         (RESTRICTION {w | curve_place (k,l) h w} (\w. x)) a`
  (fun th -> REWRITE_TAC[th; ETA_AX]) THENL
   [REWRITE_TAC[RESTRICTED_PRODUCT_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM CONJ_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `z:(B->bool)->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. h (c:A)) IN
    ring_carrier (restricted_product_ring {w | curve_place (k,l) h w}
                   (\w. l) (\w. w))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
         (\w. l) (\w. w)`;
      `\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. h a)`;
      `c:A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Weil space as an annihilator                                          *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_WEIL_SPACE_ANNIHILATOR:                         *)
(* The Weil space of d is the annihilator of the span of A(d) and the        *)
(* constant families                                                         *)
let CURVE_WEIL_SPACE_ANNIHILATOR_EXPLICIT = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> {f | f IN
                  group_carrier(FST(dual_module k (curve_adele_space
                      (k,l) h))) /\
                 (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                 (!x. x IN ring_carrier l /\
                      RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                      group_carrier(FST(curve_adele_space (k,l) h))
                      ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                          ring_0 k)} =
            {f | f IN
                  group_carrier(FST(dual_module k (curve_adele_space
                      (k,l) h))) /\
                 !a. a IN module_span k (curve_adele_space (k,l) h)
                           (curve_adele_bdd (k,l) h d UNION
                            IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w}
                                         (\w. x))
                                  (ring_carrier l))
                     ==> f a = ring_0 k}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  SUBGOAL_THEN
   `curve_adele_bdd (k,l) (h:A->B) d SUBSET
    group_carrier(FST(curve_adele_space (k,l) h))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
      CURVE_ADELE_BDD_SUBMODULE) THEN
    ASM_REWRITE_TAC[SUBMODULE_GEN] THEN
    MESON_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:((B->bool)->B)->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `f IN group_carrier(FST(dual_module k (curve_adele_space (k,l)
                            (h:A->B))))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`; `f:((B->bool)->B)->A`;
    `curve_adele_bdd (k,l) (h:A->B) d UNION
     IMAGE (\x. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. x))
           (ring_carrier l)`] DUAL_MODULE_VANISH_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_SMT_TAC[]);;

(* Written-out form of CURVE_WEIL_SPACE_QUOTIENT:                            *)
(* Omega(d) is the dual of A/(A(d) + K): finitely generated of dimension     *)
(* i(d) when that quotient is                                                *)
let CURVE_WEIL_SPACE_QUOTIENT_EXPLICIT = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h /\
        finitely_generated_module k
         (quotient_module (curve_adele_space (k,l) h)
           (module_span k (curve_adele_space (k,l) h)
             (curve_adele_bdd (k,l) h d UNION
              IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                    (ring_carrier l))))
        ==> finitely_generated_module k
             (submodule_generated k
               (dual_module k (curve_adele_space (k,l) h))
               {f | f IN
                     group_carrier(FST(dual_module k (curve_adele_space
                         (k,l) h))) /\
                    (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                    (!x. x IN ring_carrier l /\
                         RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                         group_carrier(FST(curve_adele_space (k,l) h))
                         ==> f(RESTRICTION {w | curve_place (k,l) h w}
                             (\w. x)) =
                             ring_0 k)}) /\
            module_dimension k
             (submodule_generated k
               (dual_module k (curve_adele_space (k,l) h))
               {f | f IN
                     group_carrier(FST(dual_module k (curve_adele_space
                         (k,l) h))) /\
                    (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                    (!x. x IN ring_carrier l /\
                         RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                         group_carrier(FST(curve_adele_space (k,l) h))
                         ==> f(RESTRICTION {w | curve_place (k,l) h w}
                             (\w. x)) =
                             ring_0 k)}) =
            curve_speciality_index (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CURVE_WEIL_SPACE_ANNIHILATOR_EXPLICIT] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `module_span k (curve_adele_space (k,l) (h:A->B))
       (curve_adele_bdd (k,l) h d UNION
        IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
              (ring_carrier l))`] DUAL_MODULE_ANNIHILATOR_QUOTIENT) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `dual_module k (curve_adele_space (k,l) (h:A->B))`;
    `{f | f IN group_carrier(FST(dual_module k (curve_adele_space (k,l)
                                  (h:A->B)))) /\
          !a. a IN module_span k (curve_adele_space (k,l) h)
                     (curve_adele_bdd (k,l) h d UNION
                      IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w}
                                   (\w. x))
                            (ring_carrier l))
              ==> f a = ring_0 k}`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN
    MATCH_MP_TAC DUAL_MODULE_ANNIHILATOR_SUBMODULE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `FST(curve_adele_space (k,l) (h:A->B))`;
                   `SND(curve_adele_space (k,l) (h:A->B))`;
                   `curve_adele_bdd (k,l) (h:A->B) d UNION
                    IMAGE (\x. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                                 (\w. x)) (ring_carrier l)`]
      MODULE_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[PAIR];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CURVE_SPECIALITY_INDEX_ALT]);;

(* ------------------------------------------------------------------------- *)
(* The space of Weil differentials                                           *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_WEIL_SPACE_SUBMODULE:                           *)
(* The Weil space is a k-subspace of the dual of the repartitions            *)
let CURVE_WEIL_SPACE_SUBMODULE_EXPLICIT = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> submodule k (dual_module k (curve_adele_space (k,l) h))
             {f | f IN
                   group_carrier(FST(dual_module k (curve_adele_space
                       (k,l) h))) /\
                  (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                  (!x. x IN ring_carrier l /\
                       RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                       group_carrier(FST(curve_adele_space (k,l) h))
                       ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                           ring_0 k)}`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CURVE_WEIL_SPACE_ANNIHILATOR_EXPLICIT] THEN
  MATCH_MP_TAC DUAL_MODULE_ANNIHILATOR_SUBMODULE THEN
  ASM_SIMP_TAC[CURVE_ADELE_SPACE_MODULE] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(curve_adele_space (k,l) (h:A->B))`;
                 `SND(curve_adele_space (k,l) (h:A->B))`;
                 `curve_adele_bdd (k,l) (h:A->B) d UNION
                  IMAGE (\x. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                               (\w. x)) (ring_carrier l)`]
    MODULE_SPAN_SUBSET) THEN
  ASM_SIMP_TAC[PAIR; CURVE_ADELE_SPACE_MODULE]);;

(* Written-out form of CURVE_WEIL_SPACE_ANTITONE:                            *)
(* Antitone in the divisor                                                   *)
let CURVE_WEIL_SPACE_ANTITONE_EXPLICIT = prove
 (`!k l (h:A->B) d e.
        (!w. curve_place (k,l) h w ==> dest_frag d w <= dest_frag e w)
        ==> {f | f IN
                  group_carrier(FST(dual_module k (curve_adele_space
                      (k,l) h))) /\
                 (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
                 (!x. x IN ring_carrier l /\
                      RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                      group_carrier(FST(curve_adele_space (k,l) h))
                      ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                          ring_0 k)}
            SUBSET
            {f | f IN
                  group_carrier(FST(dual_module k (curve_adele_space
                      (k,l) h))) /\
                 (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                 (!x. x IN ring_carrier l /\
                      RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                      group_carrier(FST(curve_adele_space (k,l) h))
                      ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                          ring_0 k)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP CURVE_ADELE_BDD_MONO) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* Written-out form of CURVE_WEIL_SPACE_SMUL:                                *)
(* Multiplication by x maps Omega(d) into Omega(d + (x))                     *)
let CURVE_WEIL_SPACE_SMUL_EXPLICIT = prove
 (`!k l (h:A->B) x dx d om.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w ==> dest_frag dx w = curve_ord l w x) /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space (k,l) h))) /\
              (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)}
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                    (\w. ring_mul l x (a w)))) IN
            {f | f IN
                  group_carrier(FST(dual_module k (curve_adele_space
                      (k,l) h))) /\
                 (!a. a IN curve_adele_bdd (k,l) h (frag_add d dx) ==> f a =
                     ring_0 k) /\
                 (!x. x IN ring_carrier l /\
                      RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                      group_carrier(FST(curve_adele_space (k,l) h))
                      ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                          ring_0 k)}`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `dx:(B->bool)frag`;
    `d:(B->bool)frag`; `om:((B->bool)->B)->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLES_FINITE_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_REPARTITION_SMUL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
     rand(rator(concl th)) = `om:((B->bool)->B)->A`)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
                   `curve_adele_space (k,l) (h:A->B)`;
                   `\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                          (\w. ring_mul l x ((a:(B->bool)->B) w))`]
      MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `om:((B->bool)->B)->A` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:(B->bool)->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:(B->bool)->B) IN
      group_carrier(FST(curve_adele_space (k,l) (h:A->B)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                     `frag_add d (dx:(B->bool)frag)`]
        CURVE_ADELE_BDD_SUBMODULE) THEN
      ASM_REWRITE_TAC[SUBMODULE_GEN] THEN
      ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `curve_adele_bdd (k,l) (h:A->B) d`))
        (concl th))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:(B->bool)->B` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:(B->bool)->B) IN curve_adele_bdd (k,l) (h:A->B)
                   (frag_add d dx)` THEN
    REWRITE_TAC[curve_adele_bdd; IN_ELIM_THM; DEST_FRAG_ADD] THEN
    REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    STRIP_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `(a:(B->bool)->B) w IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_REPARTITION_COMPONENT THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `h:A->B`;
        `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
           (\w. l) (\w. w)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      can (find_term ((=) `dest_frag (dx:(B->bool)frag)`)) (concl th) &&
      can (find_term ((=) `a:(B->bool)->B`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `(a:(B->bool)->B) w = ring_0 l` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISCH_TAC THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`;
                   `(a:(B->bool)->B) w`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    SUBGOAL_THEN
     `RESTRICTION {w | curve_place (k,l) (h:A->B) w}
        (\w. ring_mul l x (RESTRICTION {w | curve_place (k,l) h w}
                             (\w. y:B) w)) =
      RESTRICTION {w | curve_place (k,l) h w} (\w. ring_mul l x y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ring_carrier (l:B ring)`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[GSYM CURVE_REPARTITION_CONSTANT_OPS] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[curve_adele_space; ALGEBRA_MODULE;
                                RING_ADDITIVE_GROUP]) THEN
    REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[RING_MUL]]);;

(* Multiplication by a nonzero x is faithful on the dual                     *)
let CURVE_WEIL_SPACE_SMUL_FAITHFUL = prove
 (`!k l (h:A->B) x om.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h))) /\
        (!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
             ==> om(RESTRICTION {w | curve_place (k,l) h w}
                      (\w. ring_mul l x (a w))) = ring_0 k)
        ==> !a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                ==> om a = ring_0 k`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `om:((B->bool)->B)->A`] THEN
  STRIP_TAC THEN X_GEN_TAC `a:(B->bool)->B` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `ring_inv l x IN ring_carrier (l:B ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv l x:B`]
    CURVE_POLES_FINITE_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv l x:B`]
    CURVE_REPARTITION_SMUL_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:(B->bool)->B` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION {w | curve_place (k,l) (h:A->B) w}
      (\w. ring_mul l (ring_inv l x) ((a:(B->bool)->B) w))`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_UNIQUE] THEN
  UNDISCH_TAC
   `(a:(B->bool)->B) IN group_carrier(FST(curve_adele_space (k,l)
                                         (h:A->B)))` THEN
  ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER; IN_ELIM_THM;
               IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `ring_carrier (l:B ring)`))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID;
               FIELD_UNIT]);;

(* Written-out form of CURVE_WEIL_SPACE_FINITE                               *)
let CURVE_WEIL_SPACE_FINITE_EXPLICIT = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (submodule_generated k
               (dual_module k (curve_adele_space (k,l) h))
               {f | f IN
                     group_carrier(FST(dual_module k (curve_adele_space
                         (k,l) h))) /\
                    (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                    (!x. x IN ring_carrier l /\
                         RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                         group_carrier(FST(curve_adele_space (k,l) h))
                         ==> f(RESTRICTION {w | curve_place (k,l) h w}
                             (\w. x)) =
                             ring_0 k)})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_WEIL_SPACE_QUOTIENT_EXPLICIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                   `d0:(B->bool)frag`; `d:(B->bool)frag`]
      CURVE_H1_FINITE_REACHED) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* Written-out form of CURVE_WEIL_SPACE_DIMENSION:                           *)
(* Omega(d) has dimension i(d) once the genus is reached                     *)
let CURVE_WEIL_SPACE_DIMENSION_EXPLICIT = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> module_dimension k
             (submodule_generated k
               (dual_module k (curve_adele_space (k,l) h))
               {f | f IN
                     group_carrier(FST(dual_module k (curve_adele_space
                         (k,l) h))) /\
                    (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                    (!x. x IN ring_carrier l /\
                         RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                         group_carrier(FST(curve_adele_space (k,l) h))
                         ==> f(RESTRICTION {w | curve_place (k,l) h w}
                             (\w. x)) =
                             ring_0 k)}) =
            curve_speciality_index (k,l) h d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_WEIL_SPACE_QUOTIENT_EXPLICIT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                   `d0:(B->bool)frag`; `d:(B->bool)frag`]
      CURVE_H1_FINITE_REACHED) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear algebra: separation, duals and annihilators                        *)
(* ------------------------------------------------------------------------- *)

(* A nonzero vector of a vector space is independent                         *)
let MODULE_INDEPENDENT_SING_NONZERO = prove
 (`!r G (e:A->B->B) x.
        field r /\ module r (G,e) /\ x IN group_carrier G /\
        ~(x = group_id G)
        ==> module_independent r (G,e) {x}`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[SET_RULE `{x:B} = x INSERT {}`] THEN
  MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN
  ASM_REWRITE_TAC[MODULE_INDEPENDENT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `m:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m:B = group_id G` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{}:B->bool`;
                   `{group_id G:B}`] MODULE_SPAN_MINIMAL) THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) c x IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID] THEN
  ASM_MESON_TAC[FIELD_MODULE_SMUL_EQ_ID]);;

(* A nonzero vector is separated by a linear form (any dimension)            *)
let DUAL_MODULE_SEPARATES_NONZERO = prove
 (`!r (M:B group#(A->B->B)) x.
        field r /\ module r M /\ x IN group_carrier(FST M) /\
        ~(x = group_id(FST M))
        ==> ?f. f IN group_carrier(FST(dual_module r M)) /\
                ~(f x = ring_0 r)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{x:B}`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_SIMP_TAC[MODULE_INDEPENDENT_SING_NONZERO; SING_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  SUBGOAL_THEN `~((x:B) IN module_span r (G,e:A->B->B) (b DELETE x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
      MODULE_INDEPENDENT_MATROID) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_MATROID) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[matroid_independent] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier G
          ==> ?a z. a IN ring_carrier r /\
                    z IN module_span r (G,e:A->B->B) (b DELETE x) /\
                    y = group_mul G (e a x) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `module_span r (G,e:A->B->B) (b DELETE x)`; `x:B`]
      MODULE_SPAN_INSERT_SUBMODULE) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM th]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b DELETE (x:B)`]
      MODULE_SPAN_SUPERSET) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G,e:A->B->B) (module_span r (G,e) (b DELETE x))`
  MP_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (free_in
    `module_span r (G,e:A->B->B) (b DELETE x)` o concl))) THEN
  SPEC_TAC(`module_span r (G,e:A->B->B) (b DELETE x)`,`u:B->bool`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(u:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `u:B->bool`]
    MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`]
    MODULE_EPIMORPHISM_RIGHT_COSET) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN
  SUBGOAL_THEN
   `group_id(FST(quotient_module (G:B group,e:A->B->B) u)) = u`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[quotient_module; QUOTIENT_GROUP_ID]; ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_module (G:B group,e:A->B->B) u` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `right_coset G u (x:B) IN group_carrier(FST(Q:(B->bool)group#
      (A->(B->bool)->(B->bool)))) /\
    ~(right_coset G u x = group_id(FST Q))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_basis r (FST(Q:(B->bool)group#(A->(B->bool)->(B->bool))),SND Q)
      {right_coset G u (x:B)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_basis] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
        `FST(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`;
        `SND(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`;
        `right_coset G u (x:B)`] MODULE_INDEPENDENT_SING_NONZERO) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`;
        `FST(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`;
        `SND(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`;
        `{right_coset G u (x:B)}`] MODULE_SPAN_SUBSET) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`;
      `FST(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`; `SND(Q:(B->bool)group#
      (A->(B->bool)->(B->bool)))`; `right_coset G u (x:B)`]
      MODULE_SPAN_SING) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `IMAGE (right_coset G u) (group_carrier G) =
      group_carrier(FST(Q:(B->bool)group#(A->(B->bool)->(B->bool))))` THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
    SUBGOAL_THEN
     `(z:B) IN group_carrier G /\ (e:A->B->B) a x IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL; SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]) THEN
    SUBGOAL_THEN `right_coset G u (z:B) = group_id(FST(Q:(B->bool)group#
      (A->(B->bool)->(B->bool))))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN
    MP_TAC(ISPECL [`r:A ring`;
      `FST(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`; `SND(Q:(B->bool)group#
      (A->(B->bool)->(B->bool)))`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
     `FST(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`;
     `SND(Q:(B->bool)group#(A->(B->bool)->(B->bool)))`;
     `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
     `{right_coset G u (x:B)}`; `\y:B->bool. ring_1 r:A`]
    MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR; FINITE_SING; IN_SING; FORALL_UNWIND_THM2;
                  RING_ADDITIVE_GROUP; RING_1;
                  REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (group_carrier G)
                (\y:B. (g:(B->bool)->A) (right_coset G u y))` THEN
  ASM_SIMP_TAC[RESTRICTION; FIELD_NONTRIVIAL] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `ring_module(r:A ring)`;
                 `\y:B. (g:(B->bool)->A) (right_coset G u y)`]
    MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(\y:B. (g:(B->bool)->A) (right_coset G u y)) =
                g o right_coset G u` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `Q:(B->bool)group#(A->(B->bool)->(B->bool))` THEN
  ASM_REWRITE_TAC[ring_module]);;

(* A vector space is finite dimensional iff its dual is                      *)
let FINITELY_GENERATED_DUAL_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        field r /\ module r M
        ==> (finitely_generated_module r (dual_module r M) <=>
             finitely_generated_module r M)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC; ASM_MESON_TAC[MODULE_DIMENSION_DUAL_MODULE]] THEN
  SUBGOAL_THEN `module r (dual_module r (M:B group#(A->B->B)))` ASSUME_TAC
  THENL [ASM_SIMP_TAC[MODULE_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    MODULE_DIMENSION_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
     `dual_module r (dual_module r (M:B group#(A->B->B)))`;
     `\x:B. RESTRICTION (group_carrier(FST(dual_module r
        (M:B group#(A->B->B))))) (\f. f x)`]
    MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th);
    CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)));
    CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(dual_module r (M:B group#(A->B->B))))
        ==> (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> f(group_mul (FST M) x y) = ring_add r (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> f(SND M a x) = ring_mul r a (f x)) /\
            (!x. x IN group_carrier(FST M)
                 ==> f(group_inv (FST M) x) = ring_neg r (f x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
      IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
      IN_DUAL_MODULE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV o CONJUNCT1) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
                   `ring_module r:A group#(A->A->A)`; `\f:B->A. f x`]
      MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_EVAL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                   `group_div (FST(M:B group#(A->B->B))) x y`]
      DUAL_MODULE_SEPARATES_NONZERO) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_EQ_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~((f:B->A) (group_div (FST(M:B group#(A->B->B))) x y) =
                   ring_0 r)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->A` o
      check (fun th -> is_forall(concl th) && free_in `y:B` (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->A` o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[group_div; GROUP_INV] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD_RNEG THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
      IN_DUAL_MODULE) THEN
    ASM_SIMP_TAC[]]);;

(* The annihilator of u is the dual of M/u (transpose of the quotient map)   *)
let DUAL_MODULE_ANNIHILATOR_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) u.
        module r M /\ submodule r M u
        ==> submodule r (dual_module r M)
              {f | f IN group_carrier(FST(dual_module r M)) /\
                   !x. x IN u ==> f x = ring_0 r} /\
            module_isomorphism r
             (dual_module r (quotient_module M u),
              submodule_generated r (dual_module r M)
               {f | f IN group_carrier(FST(dual_module r M)) /\
                    !x. x IN u ==> f x = ring_0 r})
             (\w. RESTRICTION (group_carrier(FST M))
                    (\x. w(right_coset (FST M) u x)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `u subgroup_of (G:B group) /\ (u:B->bool) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_module (G:B group,e:A->B->B) u` THEN
  SUBGOAL_THEN
   `module (r:A ring) (Q:(B->bool) group#(A->(B->bool)->(B->bool)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism (r:A ring) ((G:B group,e:A->B->B),Q) (right_coset G u)`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[MODULE_EPIMORPHISM_RIGHT_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `FST(Q:(B->bool) group#(A->(B->bool)->(B->bool))) =
                quotient_group G u`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[quotient_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `Q:(B->bool) group#(A->(B->bool)->(B->bool))`;
                 `right_coset (G:B group) u`]
    MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[module_epimorphism; PAIR];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\w. RESTRICTION (group_carrier G) (\x:B. w(right_coset G u x)))
          (group_carrier(FST(dual_module r
                             (Q:(B->bool) group#(A->(B->bool)->(B->bool)))))) =
    {f | f IN group_carrier(FST(dual_module r (G,e:A->B->B))) /\
         !x. x IN u ==> f x = ring_0 r}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`] DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `Q:(B->bool) group#(A->(B->bool)->(B->bool))`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_carrier(quotient_group G (u:B->bool)) =
                  IMAGE (right_coset G u) (group_carrier G)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN u ==> right_coset G u x = u` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; subgroup_of; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:(B->bool)->A` THEN STRIP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
        MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                       `ring_module(r:A ring)`;
                       `\x:B. (w:(B->bool)->A) (right_coset G u x)`]
          MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
        ASM_REWRITE_TAC[FST] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN
         `(\x:B. (w:(B->bool)->A) (right_coset G u x)) = w o right_coset G u`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `Q:(B->bool) group#(A->(B->bool)->(B->bool))` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `module_epimorphism (r:A ring) ((G:B group,e:A->B->B),Q)
          (right_coset G u)` THEN
        EXPAND_TAC "Q" THEN
        REWRITE_TAC[quotient_module; module_epimorphism] THEN
        SIMP_TAC[];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[RESTRICTION] THEN
        UNDISCH_TAC `module_homomorphism (r:A ring)
          (Q:(B->bool) group#(A->(B->bool)->(B->bool)),ring_module r)
          (w:(B->bool)->A)` THEN
        EXPAND_TAC "Q" THEN
        REWRITE_TAC[quotient_module; module_homomorphism; ring_module;
                    group_homomorphism] THEN
        ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RING_ADDITIVE_GROUP]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
      X_GEN_TAC `f:B->A` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `u:B->bool`;
                     `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
                     `f:B->A`] QUOTIENT_MODULE_UNIVERSAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[GSYM ring_module] THEN
        REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM;
                     RING_ADDITIVE_GROUP] THEN
        ASM_SMT_TAC[subgroup_of; SUBSET];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION (group_carrier(quotient_group G (u:B->bool)))
                    (g:(B->bool)->A)` THEN
      REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(f:B->A) IN EXTENSIONAL (group_carrier (G:B group))` THEN
        REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM; FUN_EQ_THM; RESTRICTION] THEN
        DISCH_TAC THEN X_GEN_TAC `x:B` THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`r:A ring`;
                       `Q:(B->bool) group#(A->(B->bool)->(B->bool))`;
                       `ring_module(r:A ring)`; `g:(B->bool)->A`]
          MODULE_HOMOMORPHISM_RESTRICTION_GEN) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC `module_homomorphism (r:A ring)
                       (quotient_module (G:B group,e:A->B->B) u,
                        ring_additive_group r,ring_mul r)
                       (g:(B->bool)->A)` THEN
        ASM_REWRITE_TAC[ring_module]]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_comb(lhs(concl th)) &&
       fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE"
    then SUBST1_TAC(SYM th) else NO_TAC) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `dual_module r (Q:(B->bool) group#(A->(B->bool)->(B->bool)))` THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`;
      `FST(dual_module r (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`;
      `SND(dual_module r (Q:(B->bool) group#(A->(B->bool)->(B->bool))))`]
      SUBMODULE_CARRIER) THEN
    ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (G:B group,e:A->B->B)`;
    `IMAGE (\w. RESTRICTION (group_carrier G) (\x:B. w(right_coset G u x)))
          (group_carrier(FST(dual_module r
                             (Q:(B->bool) group#(A->(B->bool)->(B->bool))))))`]
    SUBMODULE_GENERATED_OF_SUBMODULE) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; FST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ISOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    REWRITE_TAC[SUBSET_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism")) THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    MP_TAC(ISPECL [`r:A ring`;
      `FST(dual_module r (G:B group,e:A->B->B))`;
      `SND(dual_module r (G:B group,e:A->B->B))`] SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w1:(B->bool)->A`; `w2:(B->bool)->A`] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC
   `group_carrier(FST(Q:(B->bool) group#(A->(B->bool)->(B->bool))))` THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:(B->bool) group#(A->(B->bool)->(B->bool))`]
    DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* Finiteness and dimension of the annihilator of u (M any vector space)     *)
let DUAL_MODULE_ANNIHILATOR_DIMENSION = prove
 (`!r (M:B group#(A->B->B)) u.
        field r /\ module r M /\ submodule r M u
        ==> (finitely_generated_module r
              (submodule_generated r (dual_module r M)
                {f | f IN group_carrier(FST(dual_module r M)) /\
                     !x. x IN u ==> f x = ring_0 r}) <=>
             finitely_generated_module r (quotient_module M u)) /\
            (finitely_generated_module r (quotient_module M u)
             ==> module_dimension r
                  (submodule_generated r (dual_module r M)
                    {f | f IN group_carrier(FST(dual_module r M)) /\
                         !x. x IN u ==> f x = ring_0 r}) =
                 module_dimension r (quotient_module M u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `u:B->bool`]
    DUAL_MODULE_ANNIHILATOR_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module r (quotient_module (M:B group#(A->B->B)) u) /\
    module r (dual_module r (quotient_module (M:B group#(A->B->B)) u)) /\
    module r (submodule_generated r (dual_module r M)
                {f | f IN group_carrier(FST(dual_module r M)) /\
                     !x:B. x IN u ==> f x = ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_DUAL_MODULE;
                 MODULE_SUBMODULE_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_MODULE_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`;
    `dual_module r (quotient_module (M:B group#(A->B->B)) u)`;
    `submodule_generated (r:A ring) (dual_module r (M:B group#(A->B->B)))
       {f | f IN group_carrier(FST(dual_module r M)) /\
            !x:B. x IN u ==> f x = ring_0 r}`]
    FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_DUAL_MODULE] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `module_dimension r (dual_module r (quotient_module (M:B group#(A->B->B))
      u))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[MODULE_DIMENSION_DUAL_MODULE]]);;

(* A module monomorphism is a homomorphism with trivial kernel               *)
let MODULE_MONOMORPHISM_KERNEL_TRIVIAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_monomorphism r (M,N) f <=>
        module_homomorphism r (M,N) f /\
        !x. x IN group_carrier(FST M) /\ f x = group_id(FST N)
            ==> x = group_id(FST M)`,
  REWRITE_TAC[FORALL_PAIR_THM; module_monomorphism; GROUP_MONOMORPHISM_ALT;
              FST] THEN
  SMT_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

(* A nonempty family with integer values bounded above has a maximum         *)
let INT_BOUNDED_ATTAINS_MAX = prove
 (`!(P:A->bool) (f:A->int) b.
        (?x. P x) /\ (!x. P x ==> f x <= b)
        ==> ?x. P x /\ !y. P y ==> f y <= f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\n:int. ?x:A. P x /\ f x = b - n`,`P:int->bool`] INT_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `b - (f:A->int) x` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[INT_SUB_LE]; ALL_TAC] THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `n:int` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
                      ASSUME_TAC))) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b - (f:A->int) y`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[INT_SUB_LE]; ALL_TAC] THEN
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      INT_ARITH_TAC]]);;

(* The pointwise maximum of two divisors                                     *)
let FRAG_MAX_FREE_ABELIAN_GROUP = prove
 (`!s (d1:A frag) d2.
        d1 IN group_carrier(free_abelian_group s) /\
        d2 IN group_carrier(free_abelian_group s)
        ==> ?d. d IN group_carrier(free_abelian_group s) /\
                !x. dest_frag d x = max (dest_frag d1 x) (dest_frag d2 x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `mk_frag (\x:A. max (dest_frag d1 x) (dest_frag d2 x))` THEN
  SUBGOAL_THEN
   `dest_frag (mk_frag (\x:A. max (dest_frag d1 x) (dest_frag d2 x))) =
    (\x. max (dest_frag d1 x) (dest_frag d2 x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support d1 UNION frag_support (d2:A frag)` THEN
    REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; IN_UNION; frag_support; IN_ELIM_THM] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_ABELIAN_GROUP; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
  REWRITE_TAC[frag_support] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `frag_support (d1:A frag) SUBSET s` THEN
  UNDISCH_TAC `frag_support (d2:A frag) SUBSET s` THEN
  REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN
  MESON_TAC[INT_ARITH `~(max (a:int) b = &0) ==> ~(a = &0) \/ ~(b = &0)`]);;

(* ------------------------------------------------------------------------- *)
(* The repartitions: membership and multiplication                           *)
(* ------------------------------------------------------------------------- *)

(* A(D) consists of repartitions                                             *)
let CURVE_ADELE_BDD_SUBSET_REPARTITIONS = prove
 (`!k l (h:A->B) d.
        curve_adele_bdd (k,l) h d SUBSET
        group_carrier(FST(curve_adele_space (k,l) h))`,
  REWRITE_TAC[curve_adele_bdd; curve_adele_space; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  SET_TAC[]);;

(* Membership in A(D) through the repartitions                               *)
let IN_CURVE_ADELE_BDD = prove
 (`!k l (h:A->B) d a.
        a IN curve_adele_bdd (k,l) h d <=>
        a IN group_carrier(FST(curve_adele_space (k,l) h)) /\
        !w. curve_place (k,l) h w
            ==> a w = ring_0 l \/ &0 <= curve_ord l w (a w) + dest_frag d w`,
  REWRITE_TAC[curve_adele_bdd; curve_adele_space; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP; IN_ELIM_THM]);;

(* Membership in the repartitions, componentwise                             *)
let CURVE_ADELE_SPACE_CARRIER_ALT = prove
 (`!k l (h:A->B) a.
        field_extension (k,l) h
        ==> (a IN group_carrier(FST(curve_adele_space (k,l) h)) <=>
             EXTENSIONAL {w | curve_place (k,l) h w} a /\
             (!w. curve_place (k,l) h w ==> a w IN ring_carrier l) /\
             FINITE {w | curve_place (k,l) h w /\ ~(a w IN w)})`,
  SIMP_TAC[CURVE_ADELE_SPACE_CARRIER; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* An element of l times a repartition is a repartition                      *)
let CURVE_ADELE_MUL_REPARTITION = prove
 (`!k l (h:A->B) x a.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\
        a IN group_carrier(FST(curve_adele_space (k,l) h))
        ==> RESTRICTION {w | curve_place (k,l) h w} (\w. ring_mul l x (a w))
            IN group_carrier(FST(curve_adele_space (k,l) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CURVE_ADELE_SPACE_CARRIER_ALT
    (ASSUME `field_extension (k,l) (h:A->B)`)]) THEN
  ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER_ALT] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_MUL] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)} UNION
              {w | curve_place (k,l) h w /\ ~((a:(B->bool)->B) w IN w)}` THEN
  ASM_SIMP_TAC[FINITE_UNION; CURVE_POLES_FINITE_PRINCIPAL] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN
  SMT_TAC[CURVE_PLACE_IMP; IN_SUBRING_MUL]);;

(* The module operations of the repartitions, componentwise                  *)
let CURVE_ADELE_SPACE_OPS = prove
 (`!k l (h:A->B).
        group_id(FST(curve_adele_space (k,l) h)) =
        RESTRICTION {w | curve_place (k,l) h w} (\w. ring_0 l) /\
        group_inv(FST(curve_adele_space (k,l) h)) =
        (\a. RESTRICTION {w | curve_place (k,l) h w}
               (\w. ring_neg l (a w))) /\
        group_mul(FST(curve_adele_space (k,l) h)) =
        (\a b. RESTRICTION {w | curve_place (k,l) h w}
                 (\w. ring_add l (a w) (b w))) /\
        SND(curve_adele_space (k,l) h) =
        (\c a. RESTRICTION {w | curve_place (k,l) h w}
                 (\w. ring_mul l (h c) (a w)))`,
  REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
              RESTRICTED_PRODUCT_RING] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

(* Multiplication by an element of l is k-linear on the repartitions         *)
let CURVE_ADELE_MUL_HOMOMORPHISM = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l
        ==> module_homomorphism k
             (curve_adele_space (k,l) h,curve_adele_space (k,l) h)
             (\a. RESTRICTION {w | curve_place (k,l) h w}
                    (\w. ring_mul l x (a w)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              CURVE_ADELE_SPACE_OPS] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CURVE_ADELE_MUL_REPARTITION] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER_ALT] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC RING_ADD_LDISTRIB THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_EXTENSION_IMP_SUBSET; SUBSET; IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The index of speciality as the dimension of the Weil space                *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_SPECIALITY_INDEX_WEIL_SPACE:                    *)
(* Omega(D) is the annihilator of A(D) + K                                   *)
(* i(D) is the dimension of Omega(D) (finrank convention), in general        *)
let CURVE_SPECIALITY_INDEX_WEIL_SPACE_EXPLICIT = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> (finitely_generated_module k
              (submodule_generated k
                (dual_module k (curve_adele_space (k,l) h))
                {f | f IN
                      group_carrier(FST(dual_module k (curve_adele_space
                          (k,l) h))) /\
                     (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                     (!x. x IN ring_carrier l /\
                          RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                          group_carrier(FST(curve_adele_space (k,l) h))
                          ==> f(RESTRICTION {w | curve_place (k,l) h w}
                                (\w. x)) =
                              ring_0 k)}) <=>
             finitely_generated_module k
              (quotient_module (curve_adele_space (k,l) h)
                (module_span k (curve_adele_space (k,l) h)
                  (curve_adele_bdd (k,l) h d UNION
                   IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
                         (ring_carrier l))))) /\
            curve_speciality_index (k,l) h d =
            if finitely_generated_module k
                (submodule_generated k
                  (dual_module k (curve_adele_space (k,l) h))
                  {f | f IN
                        group_carrier(FST(dual_module k (curve_adele_space
                            (k,l) h))) /\
                       (!a. a IN curve_adele_bdd (k,l) h d
                            ==> f a = ring_0 k) /\
                       (!x. x IN ring_carrier l /\
                            RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                            group_carrier(FST(curve_adele_space (k,l) h))
                            ==> f(RESTRICTION {w | curve_place (k,l) h w}
                                  (\w. x)) =
                                ring_0 k)})
            then module_dimension k
                  (submodule_generated k
                    (dual_module k (curve_adele_space (k,l) h))
                    {f | f IN
                          group_carrier(FST(dual_module k (curve_adele_space
                              (k,l) h))) /\
                         (!a. a IN curve_adele_bdd (k,l) h d
                              ==> f a = ring_0 k) /\
                         (!x. x IN ring_carrier l /\
                              RESTRICTION {w | curve_place (k,l) h w}
                                (\w. x) IN
                              group_carrier(FST(curve_adele_space (k,l) h))
                              ==> f(RESTRICTION {w | curve_place (k,l) h w}
                                    (\w. x)) =
                                  ring_0 k)})
            else 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[CURVE_WEIL_SPACE_ANNIHILATOR_EXPLICIT] THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `module_span k (curve_adele_space (k,l) (h:A->B))
       (curve_adele_bdd (k,l) h d UNION
        IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
              (ring_carrier l))`] DUAL_MODULE_ANNIHILATOR_DIMENSION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; CURVE_ADELE_SPACE_MODULE] THEN
    ASM_MESON_TAC[field_extension];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[CURVE_SPECIALITY_INDEX_ALT] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiplying Weil differentials by functions                               *)
(* ------------------------------------------------------------------------- *)

(* x om is a linear form                                                     *)
let CURVE_WEIL_SMUL_IN_DUAL = prove
 (`!k l (h:A->B) x om.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                        (\w. ring_mul l x (a w)))) IN
            group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `curve_adele_space (k,l) (h:A->B)`;
    `\a. RESTRICTION {w | curve_place (k,l) (h:A->B) w}
           (\w. ring_mul l x ((a:(B->bool)->B) w))`]
    MODULE_HOMOMORPHISM_DUAL_MODULE_TRANSPOSE) THEN
  ASM_SIMP_TAC[CURVE_ADELE_SPACE_MODULE; CURVE_ADELE_MUL_HOMOMORPHISM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  DISCH_THEN(MP_TAC o SPEC `om:((B->bool)->B)->A`) THEN
  ASM_REWRITE_TAC[]);;

(* (x + y) om = x om + y om                                                  *)
let CURVE_WEIL_SMUL_ADD = prove
 (`!k l (h:A->B) x y om.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                        (\w. ring_mul l (ring_add l x y) (a w)))) =
            group_mul (FST(dual_module k (curve_adele_space (k,l) h)))
             (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
               (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                          (\w. ring_mul l x (a w)))))
             (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
               (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                          (\w. ring_mul l y (a w)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
    DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(funpow 3 CONJUNCT2 th)]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `a:(B->bool)->B` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `om:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o
    rand o snd)) THEN
  ASM_SIMP_TAC[CURVE_ADELE_MUL_REPARTITION] THEN DISCH_THEN(SUBST1_TAC o SYM)
      THEN
  AP_TERM_TAC THEN REWRITE_TAC[CURVE_ADELE_SPACE_OPS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ADD_RDISTRIB THEN
  ASM_SMT_TAC[CURVE_ADELE_SPACE_CARRIER_ALT]);;

(* (c x) om = c (x om) for c in k                                            *)
let CURVE_WEIL_SMUL_CMUL = prove
 (`!k l (h:A->B) c x om.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        c IN ring_carrier k /\ x IN ring_carrier l /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                        (\w. ring_mul l (ring_mul l (h c) x) (a w)))) =
            SND(dual_module k (curve_adele_space (k,l) h)) c
             (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
               (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                          (\w. ring_mul l x (a w)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
    DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[funpow 4 CONJUNCT2 th]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `a:(B->bool)->B` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `om:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> W(MP_TAC o PART_MATCH (rand o rand) th o
    rand o snd)) THEN
  ASM_SIMP_TAC[CURVE_ADELE_MUL_REPARTITION] THEN DISCH_THEN(SUBST1_TAC o SYM)
      THEN
  AP_TERM_TAC THEN REWRITE_TAC[CURVE_ADELE_SPACE_OPS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SMT_TAC[CURVE_ADELE_SPACE_CARRIER_ALT; FIELD_EXTENSION_IMP_SUBSET;
      SUBSET;
                IN_IMAGE]);;

(* x (y om) = (y x) om                                                       *)
let CURVE_WEIL_SMUL_MUL = prove
 (`!k l (h:A->B) x y (om:((B->bool)->B)->A).
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
                   (\b. om(RESTRICTION {w | curve_place (k,l) h w}
                             (\w. ring_mul l y (b w))))
                  (RESTRICTION {w | curve_place (k,l) h w}
                     (\w. ring_mul l x (a w)))) =
            RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                       (\w. ring_mul l (ring_mul l y x) (a w))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `a:(B->bool)->B` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; CURVE_ADELE_MUL_REPARTITION] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
  ASM_SMT_TAC[CURVE_ADELE_SPACE_CARRIER_ALT]);;

(* 1 om = om                                                                 *)
let CURVE_WEIL_SMUL_1 = prove
 (`!k l (h:A->B) om.
        field_extension (k,l) h /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                        (\w. ring_mul l (ring_1 l) (a w)))) = om`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `om:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `RESTRICTION (group_carrier(FST(curve_adele_space (k,l)
               (h:A->B)))) (om:((B->bool)->B)->A)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `a:(B->bool)->B` THEN
  DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                (a:(B->bool)->B)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_LID THEN
    ASM_SMT_TAC[CURVE_ADELE_SPACE_CARRIER_ALT];
    REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
    ASM_SMT_TAC[CURVE_ADELE_SPACE_CARRIER_ALT; IN]]);;

(* 0 om = 0                                                                  *)
let CURVE_WEIL_SMUL_0 = prove
 (`!k l (h:A->B) om.
        field_extension (k,l) h /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))
        ==> RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
             (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                        (\w. ring_mul l (ring_0 l) (a w)))) =
            group_id(FST(dual_module k (curve_adele_space (k,l) h)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
    DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th)]) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `a:(B->bool)->B` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION {w | curve_place (k,l) (h:A->B) w}
      (\w. ring_mul l (ring_0 l) ((a:(B->bool)->B) w)) =
    group_id(FST(curve_adele_space (k,l) h))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CURVE_ADELE_SPACE_OPS; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SMT_TAC[CURVE_ADELE_SPACE_CARRIER_ALT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `om:((B->bool)->B)->A`] IN_DUAL_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SIMP_TAC[group_homomorphism; ring_module; RING_ADDITIVE_GROUP]);;

(* x |-> x om is k-linear from l to the dual of the repartitions             *)
let CURVE_WEIL_SMUL_HOMOMORPHISM = prove
 (`!k l (h:A->B) om.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h)))
        ==> module_homomorphism k
             (algebra_module (k,l) h,
              dual_module k (curve_adele_space (k,l) h))
             (\x. RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
                   (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                             (\w. ring_mul l x (a w)))))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE; GROUP_HOMOMORPHISM;
              RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[CURVE_WEIL_SMUL_IN_DUAL; CURVE_WEIL_SMUL_ADD;
               CURVE_WEIL_SMUL_CMUL]);;

(* x |-> x om is injective for a nonzero om                                  *)
let CURVE_WEIL_SMUL_INJECTIVE = prove
 (`!k l (h:A->B) om x y.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        om IN group_carrier(FST(dual_module k (curve_adele_space (k,l) h))) /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k) /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
         (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                   (\w. ring_mul l x (a w)))) =
        RESTRICTION (group_carrier(FST(curve_adele_space (k,l) h)))
         (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                   (\w. ring_mul l y (a w))))
        ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(!a. a IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))
          ==> (om:((B->bool)->B)->A) a = ring_0 k)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_WEIL_SPACE_SMUL_FAITHFUL THEN
  EXISTS_TAC `ring_sub l x y:B` THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  X_GEN_TAC `a:(B->bool)->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `
    RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
     (\a. (om:((B->bool)->B)->A)
           (RESTRICTION {w | curve_place (k,l) h w}
              (\w. ring_mul l (ring_sub l x y) (a w)))) =
    group_id(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `om:((B->bool)->B)->A`]
      CURVE_WEIL_SMUL_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV o CONJUNCT1) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN `group_div (ring_additive_group l) x y = ring_sub l (x:B) y`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[group_div; RING_ADDITIVE_GROUP; ring_sub]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    MATCH_MP_TAC CURVE_WEIL_SMUL_IN_DUAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `a:(B->bool)->B`) THEN
  ASM_SIMP_TAC[RESTRICTION; DUAL_MODULE_APPLY]);;

(* Written-out form of CURVE_WEIL_SMUL_LSPACE:                               *)
(* x om is in Omega(D) for om in Omega(E) and x in L(E - D)                  *)
let CURVE_WEIL_SMUL_LSPACE_EXPLICIT = prove
 (`!k l (h:A->B) om e d x.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        x IN curve_lspace (k,l) h (frag_sub e d)
        ==>
         RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
          (\a. (om:((B->bool)->B)->A)
                (RESTRICTION {w | curve_place (k,l) h w}
                   (\w. ring_mul l x (a w)))) IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC o
    REWRITE_RULE[curve_lspace; IN_ELIM_THM] o
    check (fun th -> can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "curve_lspace")) (concl th))) THEN
  SUBGOAL_THEN
   `(om:((B->bool)->B)->A) IN
    group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(om:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[CURVE_WEIL_SMUL_0] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN
    MP_TAC(ISPECL [`k:A ring`;
      `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
      `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
      SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_WEIL_SPACE_SUBMODULE_EXPLICIT THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `frag_add e dx:(B->bool)frag`]
    CURVE_WEIL_SPACE_ANTITONE_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEST_FRAG_ADD] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      can (find_term ((=) `frag_sub e d:(B->bool)frag`)) (concl th))) THEN
    ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                 `dx:(B->bool)frag`; `e:(B->bool)frag`;
                 `om:((B->bool)->B)->A`]
    CURVE_WEIL_SPACE_SMUL_EXPLICIT) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The divisor of a Weil differential                                        *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_WEIL_DOUBLE_DIMENSION:                          *)
(* If mu is not a multiple of om: ell(E1 - D) + ell(E2 - D) <= dim Omega(D)  *)
let CURVE_WEIL_DOUBLE_DIMENSION_EXPLICIT = prove
 (`!k l (h:A->B) om mu ea eb d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h ea ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k) /\
        mu IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h eb ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        (!x. x IN ring_carrier l
             ==> ~(mu =
                   RESTRICTION
                    (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
                    (\a. (om:((B->bool)->B)->A)
                          (RESTRICTION {w | curve_place (k,l) h w}
                             (\w. ring_mul l x (a w)))))) /\
        finitely_generated_module k
         (submodule_generated k (dual_module k (curve_adele_space (k,l) h))
           {f | f IN
                 group_carrier(FST(dual_module k (curve_adele_space
                     (k,l) (h:A->B)))) /\
                (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                (!x. x IN ring_carrier l /\
                     RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                     group_carrier(FST(curve_adele_space (k,l) h))
                     ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                         ring_0 k)} ) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_sub ea d))) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_sub eb d)))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub ea d))) +
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_sub eb d))) <=
            module_dimension k
             (submodule_generated k (dual_module k (curve_adele_space (k,l) h))
               {f | f IN
                     group_carrier(FST(dual_module k (curve_adele_space
                         (k,l) (h:A->B)))) /\
                    (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
                    (!x. x IN ring_carrier l /\
                         RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                         group_carrier(FST(curve_adele_space (k,l) h))
                         ==> f(RESTRICTION {w | curve_place (k,l) h w}
                                 (\w. x)) =
                             ring_0 k)} )`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:((B->bool)->B)->A) IN
    group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B)))) /\
    (mu:((B->bool)->B)->A) IN
    group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(om:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h ea ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    UNDISCH_TAC
     `(mu:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h eb ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (submodule_generated k (algebra_module (k,l) (h:A->B))
               (curve_lspace (k,l) h (frag_sub ea d))) /\
    module k (submodule_generated k (algebra_module (k,l) (h:A->B))
               (curve_lspace (k,l) h (frag_sub eb d))) /\
    module k (submodule_generated k
               (dual_module k (curve_adele_space (k,l) (h:A->B)))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)} )`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (dual_module k (curve_adele_space (k,l) (h:A->B)))
     {f | f IN
           group_carrier(FST(dual_module k (curve_adele_space
               (k,l) (h:A->B)))) /\
          (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
          (!x. x IN ring_carrier l /\
               RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
               group_carrier(FST(curve_adele_space (k,l) h))
               ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                   ring_0 k)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_SPACE_SUBMODULE_EXPLICIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `module_dimension k
     (prod_module
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub ea d)))
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub eb d))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub ea d))`;
      `submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub eb d))`]
      MODULE_DIMENSION_PROD_MODULE) THEN
    ASM_SIMP_TAC[LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `prod_module
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub ea d)))
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub eb d)))`;
    `submodule_generated k (dual_module k (curve_adele_space (k,l) (h:A->B)))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)}`;
    `\z:B#B. group_mul (FST(dual_module k (curve_adele_space (k,l) (h:A->B))))
       (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
         (\a. (om:((B->bool)->B)->A)
               (RESTRICTION {w | curve_place (k,l) h w}
                  (\w. ring_mul l (FST z) (a w)))))
       (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
         (\a. (mu:((B->bool)->B)->A)
               (RESTRICTION {w | curve_place (k,l) h w}
                  (\w. ring_mul l (SND z) (a w)))))`]
    MODULE_MONOMORPHISM_DIMENSION_LE) THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_KERNEL_TRIVIAL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
        `dual_module k (curve_adele_space (k,l) (h:A->B))`;
        `
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)}`]
        SUBMODULE_GENERATED_OF_SUBMODULE) THEN
      ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`;
          `FST(submodule_generated k (algebra_module (k,l) (h:A->B))
                 (curve_lspace (k,l) h (frag_sub ea d)))`;
          `SND(submodule_generated k (algebra_module (k,l) (h:A->B))
                 (curve_lspace (k,l) h (frag_sub ea d)))`;
          `FST(submodule_generated k (algebra_module (k,l) (h:A->B))
                 (curve_lspace (k,l) h (frag_sub eb d)))`;
          `SND(submodule_generated k (algebra_module (k,l) (h:A->B))
                 (curve_lspace (k,l) h (frag_sub eb d)))`;
          `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
          `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
          `\x:B.
            RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
             (\a. (om:((B->bool)->B)->A)
                   (RESTRICTION {w | curve_place (k,l) h w}
                      (\w. ring_mul l x (a w)))) `;
          `\y:B.
            RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
             (\a. (mu:((B->bool)->B)->A)
                   (RESTRICTION {w | curve_place (k,l) h w}
                      (\w. ring_mul l y (a w)))) `]
          MODULE_HOMOMORPHISM_PROD_MODULE_SUM) THEN
        REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,l) (h:A->B)`;
            `curve_lspace (k,l) (h:A->B) (frag_sub ea d)`]
            SUBMODULE_GENERATED_OF_SUBMODULE);
          MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,l) (h:A->B)`;
            `curve_lspace (k,l) (h:A->B) (frag_sub eb d)`]
            SUBMODULE_GENERATED_OF_SUBMODULE)] THEN
        ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                     CURVE_LSPACE_SUBMODULE] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        MATCH_MP_TAC CURVE_WEIL_SMUL_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[PROD_MODULE_ALT; PROD_GROUP; CURVE_LSPACE_CARRIER] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`;
          `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
          `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
          SUBMODULE_IMP_SUBGROUP) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CURVE_WEIL_SMUL_LSPACE_EXPLICIT THEN
        EXISTS_TAC `ea:(B->bool)frag` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CURVE_WEIL_SMUL_LSPACE_EXPLICIT THEN
        EXISTS_TAC `eb:(B->bool)frag` THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBMODULE_GENERATED; PROD_MODULE_ALT; PROD_GROUP;
                  FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SIMP_TAC[CURVE_LSPACE_CARRIER; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                   PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(x:B) IN curve_lspace (k,l) (h:A->B) (frag_sub ea d)` THEN
        UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) (frag_sub eb d)` THEN
        SIMP_TAC[curve_lspace; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(
         RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
          (\a. (om:((B->bool)->B)->A)
                (RESTRICTION {w | curve_place (k,l) h w}
                   (\w. ring_mul l x (a w))))) IN
        group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B)))) /\
        (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
          (\a. (mu:((B->bool)->B)->A)
                (RESTRICTION {w | curve_place (k,l) h w}
                   (\w. ring_mul l y (a w))))) IN
        group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC CURVE_WEIL_SMUL_IN_DUAL THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `y:B = ring_0 l` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
        UNDISCH_TAC
         `group_mul (FST(dual_module k (curve_adele_space (k,l) (h:A->B))))
           (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
             (\a. (om:((B->bool)->B)->A)
                   (RESTRICTION {w | curve_place (k,l) h w}
                      (\w. ring_mul l x (a w)))))
           (RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
             (\a. (mu:((B->bool)->B)->A)
                   (RESTRICTION {w | curve_place (k,l) h w}
                      (\w. ring_mul l (ring_0 l) (a w))))) =
          group_id
           (FST(dual_module k (curve_adele_space (k,l) (h:A->B))))` THEN
        ASM_SIMP_TAC[CURVE_WEIL_SMUL_0; GROUP_MUL_RID] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `om:((B->bool)->B)->A`] CURVE_WEIL_SMUL_0) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        DISCH_TAC THEN MATCH_MP_TAC CURVE_WEIL_SMUL_INJECTIVE THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                              `om:((B->bool)->B)->A`] THEN
        ASM_REWRITE_TAC[RING_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `
        RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
         (\a. (mu:((B->bool)->B)->A)
               (RESTRICTION {w | curve_place (k,l) h w}
                  (\w. ring_mul l y (a w)))) =
        RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
         (\a. (om:((B->bool)->B)->A)
               (RESTRICTION {w | curve_place (k,l) h w}
                  (\w. ring_mul l (ring_neg l x) (a w)))) `
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `om:((B->bool)->B)->A`]
          CURVE_WEIL_SMUL_HOMOMORPHISM) THEN
        ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE] THEN
        DISCH_THEN(MP_TAC o SPEC `x:B` o MATCH_MP GROUP_HOMOMORPHISM_INV o
          CONJUNCT1) THEN
        ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o
        SPEC `ring_mul l (ring_neg l x) (ring_inv l y):B` o
        check (fun th -> is_forall(concl th) &&
          free_in `mu:((B->bool)->B)->A` (concl th) &&
          free_in `om:((B->bool)->B)->A` (concl th))) THEN
      ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_INV] THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM
       `\p:((B->bool)->B)->A.
          RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
           (\a. p(RESTRICTION {w | curve_place (k,l) h w}
                    (\w. ring_mul l (ring_inv l y) (a w))))` o
        check (fun th -> is_eq(concl th) &&
          free_in `mu:((B->bool)->B)->A` (concl th))) THEN
      REWRITE_TAC[] THEN
      ASM_SIMP_TAC[CURVE_WEIL_SMUL_MUL; RING_INV; RING_NEG] THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV; CURVE_WEIL_SMUL_1]]);;

(* Written-out form of CURVE_WEIL_SPACE_MAX:                                 *)
(* om in Omega(E1) and Omega(E2) is in Omega(max(E1,E2))                     *)
let CURVE_WEIL_SPACE_MAX_EXPLICIT = prove
 (`!k l (h:A->B) om ea eb e.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w
             ==> dest_frag e w = max (dest_frag ea w) (dest_frag eb w)) /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h ea ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h eb ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)}
        ==> om IN
             {f | f IN
                   group_carrier(FST(dual_module k (curve_adele_space
                       (k,l) (h:A->B)))) /\
                  (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
                  (!x. x IN ring_carrier l /\
                       RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                       group_carrier(FST(curve_adele_space (k,l) h))
                       ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                           ring_0 k)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC o
    REWRITE_RULE[IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. curve_place (k,l) (h:A->B) w ==> ring_0 l IN w`
  ASSUME_TAC THENL [MESON_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  X_GEN_TAC `a:(B->bool)->B` THEN REWRITE_TAC[IN_CURVE_ADELE_BDD] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MATCH_MP CURVE_ADELE_SPACE_CARRIER_ALT (ASSUME `field_extension (k,l)
        (h:A->B)`)] o
    check (fun th -> concl th =
      `(a:(B->bool)->B) IN
       group_carrier(FST(curve_adele_space (k,l) (h:A->B)))`)) THEN
  ABBREV_TAC
   `a1 = RESTRICTION {w | curve_place (k,l) (h:A->B) w}
          (\w. if dest_frag eb w <= dest_frag ea w
               then (a:(B->bool)->B) w else ring_0 l)` THEN
  ABBREV_TAC
   `a2 = RESTRICTION {w | curve_place (k,l) (h:A->B) w}
          (\w. if dest_frag eb w <= dest_frag ea w
               then ring_0 l else (a:(B->bool)->B) w)` THEN
  SUBGOAL_THEN
   `(a1:(B->bool)->B) IN
    group_carrier(FST(curve_adele_space (k,l) (h:A->B))) /\
    (a2:(B->bool)->B) IN group_carrier(FST(curve_adele_space (k,l) h))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER_ALT] THEN
    MAP_EVERY EXPAND_TAC ["a1"; "a2"] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{w | curve_place (k,l) (h:A->B) w /\ ~((a:(B->bool)->B) w IN w)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{w | curve_place (k,l) (h:A->B) w /\ ~((a:(B->bool)->B) w IN w)}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:B->bool` THEN
      ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(B->bool)->B) =
    group_mul (FST(curve_adele_space (k,l) (h:A->B))) a1 a2`
  SUBST1_TAC THENL
   [REWRITE_TAC[CURVE_ADELE_SPACE_OPS] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `RESTRICTION {w | curve_place (k,l) (h:A->B) w}
                  (a:(B->bool)->B)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
      ONCE_REWRITE_TAC[IN] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    MAP_EVERY EXPAND_TAC ["a1"; "a2"] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:(B->bool)->B) w IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
    `om:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(om:((B->bool)->B)->A) a1 = ring_0 k /\ om a2 = ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term
        ((=) `curve_adele_bdd (k,l) (h:A->B) ea`)) (concl th)));
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term
        ((=) `curve_adele_bdd (k,l) (h:A->B) eb`)) (concl th)))] THEN
    ASM_REWRITE_TAC[IN_CURVE_ADELE_BDD] THEN
    MAP_EVERY EXPAND_TAC ["a1"; "a2"] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `a:(B->bool)->B`)) (concl th) &&
      can (find_term ((=) `e:(B->bool)frag`)) (concl th))) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ea:(B->bool)frag`)) (concl th) &&
      can (find_term ((=) `eb:(B->bool)frag`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> r) ==> (p \/ q ==> p \/ r)`) THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_ADD_LZERO THEN REWRITE_TAC[RING_0]);;

(* Written-out form of CURVE_WEIL_DEGREE_BOUND:                              *)
(* A nonzero om in Omega(E) forces deg E < deg D0 + g                        *)
let CURVE_WEIL_DEGREE_BOUND_EXPLICIT = prove
 (`!k l (h:A->B) g d0 om e.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k)
        ==> curve_divisor_degree (k,l) h e <
            curve_divisor_degree (k,l) h d0 + g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_sub e d0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub e d0)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `frag_sub e d0:(B->bool)frag` o
    check (fun th -> is_forall(concl th) && free_in `g:int` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub e d0:(B->bool)frag`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `curve_divisor_degree (k,l) (h:A->B) d0 + g <=
      curve_divisor_degree (k,l) h e` THEN
    UNDISCH_TAC
     `curve_divisor_degree (k,l) (h:A->B) e -
      curve_divisor_degree (k,l) h d0 -
      &(module_dimension k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_sub e d0)))) <= g - &1` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om:((B->bool)->B)->A`;
                 `e:(B->bool)frag`; `d0:(B->bool)frag`; `z:B`]
    CURVE_WEIL_SMUL_LSPACE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CURVE_WEIL_SPACE_ANNIHILATOR_EXPLICIT] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`] CURVE_ADELE_EQ_REACHED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  STRIP_TAC THEN
  UNDISCH_TAC
   `~(!a. a IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))
          ==> (om:((B->bool)->B)->A) a = ring_0 k)` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC CURVE_WEIL_SPACE_SMUL_FAITHFUL THEN
  EXISTS_TAC `z:B` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:B) IN curve_lspace (k,l) (h:A->B) (frag_sub e d0)` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `(om:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `a:(B->bool)->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:(B->bool)->B`) THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Rank one, duality and Riemann-Roch                                        *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_WEIL_RANK_ONE:                                  *)
(* Stichtenoth 1.5.9: two nonzero Weil differentials differ by a unique      *)
(* factor                                                                    *)
let CURVE_WEIL_RANK_ONE_EXPLICIT = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> (!om mu.
               (?e. e IN group_carrier(free_abelian_group {w | curve_place
                   (k,l) h w}) /\
                    om IN
                    {z | z IN
                          group_carrier(FST(dual_module k (curve_adele_space
                              (k,l) h))) /\
                         (!a. a IN curve_adele_bdd (k,l) h e ==> z a =
                             ring_0 k) /\
                         (!x. x IN ring_carrier l /\
                              RESTRICTION {w | curve_place (k,l) h w}
                                  (\w. x) IN
                              group_carrier(FST(curve_adele_space (k,l) h))
                              ==> z(RESTRICTION {w | curve_place (k,l) h w}
                                  (\w. x)) =
                                  ring_0 k)}) /\
               ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                     ==> om a = ring_0 k) /\
               (?e. e IN group_carrier(free_abelian_group {w | curve_place
                   (k,l) h w}) /\
                    mu IN
                    {z | z IN
                          group_carrier(FST(dual_module k (curve_adele_space
                              (k,l) h))) /\
                         (!a. a IN curve_adele_bdd (k,l) h e ==> z a =
                             ring_0 k) /\
                         (!x. x IN ring_carrier l /\
                              RESTRICTION {w | curve_place (k,l) h w}
                                  (\w. x) IN
                              group_carrier(FST(curve_adele_space (k,l) h))
                              ==> z(RESTRICTION {w | curve_place (k,l) h w}
                                  (\w. x)) =
                                  ring_0 k)})
               ==> ?!x. x IN ring_carrier l /\
                        mu = RESTRICTION (group_carrier(FST(curve_adele_space
                            (k,l) h)))
                              (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                                     (\w. ring_mul l x (a w)))))`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                      `d0:(B->bool)frag`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th THEN
    X_CHOOSE_TAC `p:B->bool` (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  MAP_EVERY X_GEN_TAC [`om:((B->bool)->B)->A`; `mu:((B->bool)->B)->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ea:(B->bool)frag` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `eb:(B->bool)frag` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:((B->bool)->B)->A) IN
    group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B)))) /\
    (mu:((B->bool)->B)->A) IN
    group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(om:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h ea ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    UNDISCH_TAC
     `(mu:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h eb ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `om:((B->bool)->B)->A`; `x:B`; `y:B`]
      CURVE_WEIL_SMUL_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[]] THEN
  ASM_CASES_TAC
   `!a. a IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))
        ==> (mu:((B->bool)->B)->A) a = ring_0 k` THENL
   [EXISTS_TAC `ring_0 l:B` THEN REWRITE_TAC[RING_0] THEN
    ASM_SIMP_TAC[CURVE_WEIL_SMUL_0] THEN
    MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
                   `mu:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th)]) THEN
    STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(curve_adele_space (k,l) (h:A->B)))` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    ALL_TAC] THEN
  REFUTE_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
  SUBGOAL_THEN
   `?n:num. &3 * abs(g:int) + abs(curve_divisor_degree (k,l) (h:A->B) ea) +
            abs(curve_divisor_degree (k,l) h eb) + &4 <= &n`
  (X_CHOOSE_TAC `n:num`) THENL
   [MATCH_MP_TAC(MESON[INT_OF_NUM_OF_INT; INT_LE_REFL]
     `!x:int. &0 <= x ==> ?n. x <= &n`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (--(&n)) (frag_of p) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub ea (frag_cmul (--(&n)) (frag_of p)) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub eb (frag_cmul (--(&n)) (frag_of p)) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
    CURVE_PLACE_DEGREE_GE_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&n <= &n * &(curve_place_degree (k,l) (h:A->B) p):int`
  ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN
    MP_TAC(SPECL [`n:num`; `1`; `curve_place_degree (k,l) (h:A->B) p`]
      LE_MULT_LCANCEL) THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `m = &n * &(curve_place_degree (k,l) (h:A->B) p):int` THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) (frag_cmul (--(&n)) (frag_of p)) =
    --m`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_cmul (--(&n)) (frag_of p)))) = 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0 THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`&3 * abs(g:int) + abs(curve_divisor_degree (k,l) (h:A->B) ea) +
       abs(curve_divisor_degree (k,l) h eb) + &4 <= &n`;
      `&n <= m:int`] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`;
                 `frag_cmul (--(&n)) (frag_of(p:B->bool))`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`;
                 `frag_cmul (--(&n)) (frag_of(p:B->bool))`]
    CURVE_WEIL_SPACE_DIMENSION_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`;
                 `frag_cmul (--(&n)) (frag_of(p:B->bool))`]
    CURVE_WEIL_SPACE_FINITE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h
         (frag_sub ea (frag_cmul (--(&n)) (frag_of p))))) /\
    finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub eb (frag_cmul (--(&n)) (frag_of p)))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `frag_sub ea (frag_cmul (--(&n)) (frag_of(p:B->bool)))` o
    check (fun th -> is_forall(concl th) && free_in `g:int` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `frag_sub eb (frag_cmul (--(&n)) (frag_of(p:B->bool)))` o
    check (fun th -> is_forall(concl th) && free_in `g:int` (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `om:((B->bool)->B)->A`;
                 `mu:((B->bool)->B)->A`; `ea:(B->bool)frag`;
                 `eb:(B->bool)frag`;
                 `frag_cmul (--(&n)) (frag_of(p:B->bool))`]
    CURVE_WEIL_DOUBLE_DIMENSION_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CURVE_DIVISOR_DEGREE_SUB]) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    let c = concl th in
    (is_comb c && is_comb(rator c) &&
     let op = rator(rator c) in
     is_const op && mem (fst(dest_const op)) ["int_le"; "int_lt"]) ||
    (is_eq c && type_of(lhs c) = `:int` &&
     not(can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "int_mul")) (lhs c)))))) THEN
  INT_ARITH_TAC);;

(* Written-out form of CURVE_WEIL_DIVISOR_EXISTS:                            *)
(* Stichtenoth 1.5.10-1.5.11: a nonzero Weil differential has a largest      *)
(* divisor W with om in Omega(W)                                             *)
let CURVE_WEIL_DIVISOR_EXISTS_EXPLICIT = prove
 (`!k l (h:A->B) g d0 d om.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space (k,l) h))) /\
              (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k)
        ==> ?wd. wd IN group_carrier(free_abelian_group {w | curve_place
            (k,l) h w}) /\
                 om IN
                  {f | f IN
                        group_carrier(FST(dual_module k (curve_adele_space
                            (k,l) h))) /\
                       (!a. a IN curve_adele_bdd (k,l) h wd ==> f a =
                           ring_0 k) /\
                       (!x. x IN ring_carrier l /\
                            RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                            group_carrier(FST(curve_adele_space (k,l) h))
                            ==> f(RESTRICTION {w | curve_place (k,l) h w}
                                (\w. x)) =
                                ring_0 k)} /\
                 !e. e IN group_carrier(free_abelian_group {w | curve_place
                     (k,l) h w}) /\
                     om IN
                      {f | f IN
                            group_carrier(FST(dual_module k (curve_adele_space
                                (k,l) h))) /\
                           (!a. a IN curve_adele_bdd (k,l) h e ==> f a =
                               ring_0 k) /\
                           (!x. x IN ring_carrier l /\
                                RESTRICTION {w | curve_place (k,l) h w}
                                    (\w. x) IN
                                group_carrier(FST(curve_adele_space (k,l) h))
                                ==> f(RESTRICTION {w | curve_place (k,l) h w}
                                    (\w. x)) =
                                    ring_0 k)}
                     ==> !w. curve_place (k,l) h w ==>
                         dest_frag e w <= dest_frag wd w`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                      `d0:(B->bool)frag`; `d:(B->bool)frag`;
                      `om:((B->bool)->B)->A`] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL
   [`\e. e IN group_carrier(free_abelian_group
                             {w | curve_place (k,l) (h:A->B) w}) /\
         (om:((B->bool)->B)->A) IN
          {f | f IN
                group_carrier(FST(dual_module k (curve_adele_space
                    (k,l) (h:A->B)))) /\
               (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
               (!x. x IN ring_carrier l /\
                    RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                    group_carrier(FST(curve_adele_space (k,l) h))
                    ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                        ring_0 k)} /\
         (!w. curve_place (k,l) h w ==> dest_frag d w <= dest_frag e w)`;
    `curve_divisor_degree (k,l) (h:A->B)`;
    `curve_divisor_degree (k,l) (h:A->B) d0 + g - &1`]
   INT_BOUNDED_ATTAINS_MAX) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[INT_LE_REFL];
      X_GEN_TAC `e:(B->bool)frag` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                     `d0:(B->bool)frag`; `om:((B->bool)->B)->A`;
                     `e:(B->bool)frag`] CURVE_WEIL_DEGREE_BOUND_EXPLICIT) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wd:(B->bool)frag` (CONJUNCTS_THEN2
    STRIP_ASSUME_TAC (LABEL_TAC "max"))) THEN
  EXISTS_TAC `wd:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:(B->bool)frag` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{w | curve_place (k,l) (h:A->B) w}`; `wd:(B->bool)frag`;
                 `e:(B->bool)frag`] FRAG_MAX_FREE_ABELIAN_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(om:((B->bool)->B)->A) IN
    {f | f IN
          group_carrier(FST(dual_module k (curve_adele_space
              (k,l) (h:A->B)))) /\
         (!a. a IN curve_adele_bdd (k,l) h m ==> f a = ring_0 k) /\
         (!x. x IN ring_carrier l /\
              RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
              group_carrier(FST(curve_adele_space (k,l) h))
              ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                  ring_0 k)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_SPACE_MAX_EXPLICIT THEN
    MAP_EVERY EXISTS_TAC [`wd:(B->bool)frag`; `e:(B->bool)frag`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "max" (MP_TAC o SPEC `m:(B->bool)frag`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `d:(B->bool)frag`)) (concl th) &&
      can (find_term ((=) `wd:(B->bool)frag`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub m wd:(B->bool)frag`]
    CURVE_DIVISOR_EFFECTIVE_DEGREE_ZERO) THEN
  SUBGOAL_THEN
   `frag_sub m wd IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    (!w. curve_place (k,l) h w ==> &0 <= dest_frag (frag_sub m wd) w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_SUB] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub m wd:(B->bool)frag`]
    CURVE_DIVISOR_DEGREE_NONNEG) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN DISCH_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `v:B->bool` th)) THEN
  ASM_SIMP_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC);;

(* Written-out form of CURVE_SPECIALITY_INDEX_WEIL_DIVISOR (ell with the     *)
(* finrank convention written out)                                           *)
let CURVE_SPECIALITY_INDEX_WEIL_DIVISOR_EXPLICIT = prove
 (`!k l (h:A->B) wd om d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!om mu.
           (?e. e IN group_carrier(free_abelian_group {w | curve_place
               (k,l) h w}) /\
                om IN
                {z | z IN
                      group_carrier(FST(dual_module k (curve_adele_space
                          (k,l) h))) /\
                     (!a. a IN curve_adele_bdd (k,l) h e ==> z a = ring_0 k) /\
                     (!x. x IN ring_carrier l /\
                          RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                          group_carrier(FST(curve_adele_space (k,l) h))
                          ==> z(RESTRICTION {w | curve_place (k,l) h w}
                              (\w. x)) =
                              ring_0 k)}) /\
           ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                 ==> om a = ring_0 k) /\
           (?e. e IN group_carrier(free_abelian_group {w | curve_place
               (k,l) h w}) /\
                mu IN
                {z | z IN
                      group_carrier(FST(dual_module k (curve_adele_space
                          (k,l) h))) /\
                     (!a. a IN curve_adele_bdd (k,l) h e ==> z a = ring_0 k) /\
                     (!x. x IN ring_carrier l /\
                          RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                          group_carrier(FST(curve_adele_space (k,l) h))
                          ==> z(RESTRICTION {w | curve_place (k,l) h w}
                              (\w. x)) =
                              ring_0 k)})
           ==> ?!x. x IN ring_carrier l /\
                    mu = RESTRICTION (group_carrier(FST(curve_adele_space
                        (k,l) h)))
                          (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                                 (\w. ring_mul l x (a w))))) /\
        wd IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        om IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space (k,l) h))) /\
              (!a. a IN curve_adele_bdd (k,l) h wd ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)} /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k) /\
        (!e. e IN group_carrier(free_abelian_group {w | curve_place
            (k,l) h w}) /\
             om IN
              {f | f IN
                    group_carrier(FST(dual_module k (curve_adele_space
                        (k,l) h))) /\
                   (!a. a IN curve_adele_bdd (k,l) h e ==> f a = ring_0 k) /\
                   (!x. x IN ring_carrier l /\
                        RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                        group_carrier(FST(curve_adele_space (k,l) h))
                        ==> f(RESTRICTION {w | curve_place (k,l) h w}
                            (\w. x)) =
                            ring_0 k)}
             ==> !w. curve_place (k,l) h w ==>
                 dest_frag e w <= dest_frag wd w) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_speciality_index (k,l) h d =
            if finitely_generated_module k
                (submodule_generated k (algebra_module (k,l) h)
                  (curve_lspace (k,l) h (frag_sub wd d)))
            then module_dimension k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h (frag_sub wd d)))
            else 0`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `wd:(B->bool)frag`;
                      `om:((B->bool)->B)->A`; `d:(B->bool)frag`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT2(SPEC `d:(B->bool)frag` (MATCH_MP
    CURVE_SPECIALITY_INDEX_WEIL_SPACE_EXPLICIT th))]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(om:((B->bool)->B)->A) IN
    group_carrier(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(om:((B->bool)->B)->A) IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h wd ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)}` THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule k (dual_module k (curve_adele_space (k,l) (h:A->B)))
     {f | f IN
           group_carrier(FST(dual_module k (curve_adele_space
               (k,l) (h:A->B)))) /\
          (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
          (!x. x IN ring_carrier l /\
               RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
               group_carrier(FST(curve_adele_space (k,l) h))
               ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                   ring_0 k)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_WEIL_SPACE_SUBMODULE_EXPLICIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN curve_lspace (k,l) (h:A->B) (frag_sub wd d)
        ==>
         RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
          (\a. (om:((B->bool)->B)->A)
                (RESTRICTION {w | curve_place (k,l) h w}
                   (\w. ring_mul l x (a w)))) IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_WEIL_SMUL_LSPACE_EXPLICIT THEN
    EXISTS_TAC `wd:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!mu. mu IN
         {f | f IN
               group_carrier(FST(dual_module k (curve_adele_space
                   (k,l) (h:A->B)))) /\
              (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
              (!x. x IN ring_carrier l /\
                   RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                   group_carrier(FST(curve_adele_space (k,l) h))
                   ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                       ring_0 k)}
         ==> ?x. x IN curve_lspace (k,l) (h:A->B) (frag_sub wd d) /\
                 mu =
                 RESTRICTION
                  (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
                  (\a. (om:((B->bool)->B)->A)
                        (RESTRICTION {w | curve_place (k,l) h w}
                           (\w. ring_mul l x (a w)))) `
  ASSUME_TAC THENL
   [X_GEN_TAC `mu:((B->bool)->B)->A` THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[IN_ELIM_THM] th))) THEN
    MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
                   `mu:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `!a. a IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))
          ==> (mu:((B->bool)->B)->A) a = ring_0 k` THENL
     [EXISTS_TAC `ring_0 l:B` THEN
      ASM_SIMP_TAC[CURVE_WEIL_SMUL_0] THEN CONJ_TAC THENL
       [REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_0]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
        DUAL_MODULE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th)]) THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(FST(curve_adele_space (k,l) (h:A->B)))` THEN
      ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`om:((B->bool)->B)->A`;
                                `mu:((B->bool)->B)->A`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "?!"))
          (concl th))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXISTS_TAC `wd:(B->bool)frag` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `~(!a. a IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))
              ==> (mu:((B->bool)->B)->A) a = ring_0 k)` THEN
      ASM_SIMP_TAC[CURVE_WEIL_SMUL_0] THEN
      MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
        DUAL_MODULE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th)]) THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (x:B) IN ring_carrier l /\ ~(ring_inv l x = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `ring_inv l x:B` o
      GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dy:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv l x:B`;
                   `dy:(B->bool)frag`; `d:(B->bool)frag`;
                   `mu:((B->bool)->B)->A`]
      CURVE_WEIL_SPACE_SMUL_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CURVE_WEIL_SMUL_MUL; FIELD_MUL_RINV; CURVE_WEIL_SMUL_1] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `frag_add d dy:(B->bool)frag` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `wd:(B->bool)frag`)) (concl th) &&
        can (find_term ((=) `dest_frag:(B->bool)frag->(B->bool)->int`))
          (concl th))) THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; DEST_FRAG_ADD] THEN
    DISCH_TAC THEN REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN curve_lspace (k,l) (h:A->B) (frag_sub wd d) /\
          y IN curve_lspace (k,l) (h:A->B) (frag_sub wd d) /\
          RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
           (\a. (om:((B->bool)->B)->A)
                 (RESTRICTION {w | curve_place (k,l) h w}
                    (\w. ring_mul l x (a w)))) =
          RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
           (\a. (om:((B->bool)->B)->A)
                 (RESTRICTION {w | curve_place (k,l) h w}
                    (\w. ring_mul l y (a w))))
          ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_WEIL_SMUL_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`;
                          `om:((B->bool)->B)->A`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:B) IN curve_lspace (k,l) (h:A->B) (frag_sub wd d)` THEN
    UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) (frag_sub wd d)` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (FST(algebra_module (k,l) (h:A->B)))
      (curve_lspace (k,l) h (frag_sub wd d))) =
    curve_lspace (k,l) h (frag_sub wd d) /\
    group_carrier(subgroup_generated
      (FST(dual_module k (curve_adele_space (k,l) h)))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)} ) =
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THENL
     [MP_TAC(ISPECL [`k:A ring`; `FST(algebra_module (k,l) (h:A->B))`;
        `SND(algebra_module (k,l) (h:A->B))`;
        `curve_lspace (k,l) (h:A->B) (frag_sub wd d)`]
        SUBMODULE_IMP_SUBGROUP) THEN
      ASM_SIMP_TAC[PAIR; CURVE_LSPACE_SUBMODULE];
      MP_TAC(ISPECL [`k:A ring`;
        `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
        `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
        SUBMODULE_IMP_SUBGROUP) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub wd d)),
      submodule_generated k (dual_module k (curve_adele_space (k,l) h))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)} )
     (\x.
       RESTRICTION (group_carrier(FST(curve_adele_space (k,l) (h:A->B))))
        (\a. (om:((B->bool)->B)->A)
              (RESTRICTION {w | curve_place (k,l) h w}
                 (\w. ring_mul l x (a w)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
      `dual_module k (curve_adele_space (k,l) (h:A->B))`;
      `
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)}`] SUBMODULE_GENERATED_OF_SUBMODULE) THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `algebra_module (k,l) (h:A->B)`;
      `curve_lspace (k,l) (h:A->B) (frag_sub wd d)`]
      SUBMODULE_GENERATED_OF_SUBMODULE) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FIELD_EXTENSION_IMP_HOMOMORPHISM;
                 CURVE_LSPACE_SUBMODULE] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; FST] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
        MATCH_MP_TAC CURVE_WEIL_SMUL_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FST; SUBSET; FORALL_IN_IMAGE]];
      ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module k (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub wd d))) /\
    module k (submodule_generated k
      (dual_module k (curve_adele_space (k,l) h))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)} )`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_ALGEBRA_MODULE;
                 FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ISOMORPHIC_MODULE_ISOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`;
    `submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub wd d))`;
    `submodule_generated k (dual_module k (curve_adele_space (k,l) (h:A->B)))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h d ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)}`]
    FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHISM THEN ASM_SMT_TAC[]);;

let CURVE_RIEMANN_ROCH_EXISTS = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_extension (k,l) h
        ==> ?kc g. kc IN group_carrier(free_abelian_group {w | curve_place
            (k,l) h w}) /\
                   !d'. d' IN
                        group_carrier(free_abelian_group {w | curve_place
                            (k,l) h w})
                        ==> &(module_dimension k
                               (submodule_generated k (algebra_module (k,l) h)
                                 (curve_lspace (k,l) h d'))) -
                            &(module_dimension k
                               (submodule_generated k (algebra_module (k,l) h)
                                 (curve_lspace (k,l) h (frag_sub kc d')))) =
                            curve_divisor_degree (k,l) h d' + &1 - &g`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN X_CHOOSE_TAC `p:B->bool` th)
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g:int`
     (X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0)) = 1`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
      CURVE_LSPACE_ZERO_DIMENSION_ALGCLOSED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_cmul (--(&2)) (frag_of p) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= g:int` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `frag_0:(B->bool)frag` o
      check (fun th -> is_forall(concl th) && free_in `g:int` (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?om:((B->bool)->B)->A.
      om IN
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h (frag_cmul (--(&2)) (frag_of p))
                ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)} /\
      ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
            ==> om a = ring_0 k)`
  (X_CHOOSE_THEN `om:((B->bool)->B)->A` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                   `d0:(B->bool)frag`;
                   `frag_cmul (--(&2)) (frag_of(p:B->bool))`]
      CURVE_SPECIALITY_INDEX_REACHED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                   `d0:(B->bool)frag`;
                   `frag_cmul (--(&2)) (frag_of(p:B->bool))`]
      CURVE_WEIL_SPACE_DIMENSION_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
      CURVE_PLACE_DEGREE_GE_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_cmul (--(&2)) (frag_of p)))) = 0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0 THEN
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    REFUTE_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    SUBGOAL_THEN
     `submodule k (dual_module k (curve_adele_space (k,l) (h:A->B)))
       {f | f IN
             group_carrier(FST(dual_module k (curve_adele_space
                 (k,l) (h:A->B)))) /\
            (!a. a IN curve_adele_bdd (k,l) h (frag_cmul (--(&2)) (frag_of p))
                 ==> f a = ring_0 k) /\
            (!x. x IN ring_carrier l /\
                 RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                 group_carrier(FST(curve_adele_space (k,l) h))
                 ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                     ring_0 k)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_WEIL_SPACE_SUBMODULE_EXPLICIT THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `
      {f | f IN
            group_carrier(FST(dual_module k (curve_adele_space
                (k,l) (h:A->B)))) /\
           (!a. a IN curve_adele_bdd (k,l) h (frag_cmul (--(&2)) (frag_of p))
                ==> f a = ring_0 k) /\
           (!x. x IN ring_carrier l /\
                RESTRICTION {w | curve_place (k,l) h w} (\w. x) IN
                group_carrier(FST(curve_adele_space (k,l) h))
                ==> f(RESTRICTION {w | curve_place (k,l) h w} (\w. x)) =
                    ring_0 k)} =
      {group_id(FST(dual_module k (curve_adele_space (k,l) (h:A->B))))}`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:((B->bool)->B)->A` THEN
      REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `f:((B->bool)->B)->A` o
          check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[IN_ELIM_THM]) THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
                       `f:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
        MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
          DUAL_MODULE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th ->
          REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th)]) THEN
        STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier(FST(curve_adele_space (k,l) (h:A->B)))` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
        MP_TAC(ISPECL [`k:A ring`;
          `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
          `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
          SUBMODULE_IMP_SUBGROUP) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
      `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
      MODULE_DIMENSION_TRIVIAL_SUBMODULE) THEN
    ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      is_comb(rhs(concl th)) && fst(dest_const(fst(strip_comb(rhs(concl th)))))
      = "INSERT")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `1 <= curve_place_degree (k,l) (h:A->B) p` THEN
    UNDISCH_TAC `&0 <= g:int` THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "curve_speciality_index")) (lhs(concl th)) &&
      type_of(lhs(concl th)) = `:int`)) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`; `d0:(B->bool)frag`;
                 `frag_cmul (--(&2)) (frag_of(p:B->bool))`;
                 `om:((B->bool)->B)->A`]
   CURVE_WEIL_DIVISOR_EXISTS_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wd:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`; `d0:(B->bool)frag`]
    CURVE_WEIL_RANK_ONE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `wd:(B->bool)frag` THEN
  EXISTS_TAC `curve_speciality_index (k,l) (h:A->B) frag_0` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&(curve_speciality_index (k,l) (h:A->B) frag_0) = g:int`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                   `d0:(B->bool)frag`; `frag_0:(B->bool)frag`]
      CURVE_SPECIALITY_INDEX_REACHED) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `frag_sub wd d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub wd d)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `wd:(B->bool)frag`;
                 `om:((B->bool)->B)->A`; `d:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_WEIL_DIVISOR_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN INT_ARITH_TAC);;

(* Written-out form of CURVE_RR_GENUS_UNIQUE                                 *)
let CURVE_RR_GENUS_UNIQUE_EXPLICIT = prove
 (`!k l (h:A->B) kc g.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        kc IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!d'. d' IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w})
              ==> &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d'))) -
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h (frag_sub kc d')))) =
                  curve_divisor_degree (k,l) h d' + &1 - &g)
        ==> g = curve_speciality_index (k,l) h frag_0`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                      `g:num`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_SPECIALITY_INDEX_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `gm:int`) THEN
  SUBGOAL_THEN
   `!d. d IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> &(curve_speciality_index (k,l) h d) =
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h (frag_sub kc d)))) + (gm:int) - &g`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&(curve_speciality_index (k,l) (h:A->B) d) =
      &(module_dimension k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d))) -
      (curve_divisor_degree (k,l) h d + &1 - (gm:int))`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:(B->bool)frag` o
      check (fun th -> is_forall(concl th) &&
                       free_in `kc:(B->bool)frag` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `q:B->bool`)
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `g0:int`
     (X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g0:int`;
                 `d0:(B->bool)frag`; `q:B->bool`]
    CURVE_SPECIALITY_INDEX_MULTIPLE_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (frag_of q) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_add kc (frag_of q) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub kc (frag_add kc (frag_of q)) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub kc (frag_add kc (frag_of q))))) = 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0 THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_ADD;
                CURVE_DIVISOR_DEGREE_OF] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `q:B->bool`]
      CURVE_PLACE_DEGREE_GE_1) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_DIMENSION_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `frag_0:(B->bool)frag` o check (fun th ->
    is_forall(concl th) && free_in `gm:int` (concl th) &&
    not(free_in `kc:(B->bool)frag` (concl th)))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `frag_cmul (&n) (frag_of(q:B->bool))` o
    check (fun th -> is_forall(concl th) && free_in `gm:int` (concl th) &&
                     free_in `kc:(B->bool)frag` (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `frag_add kc (frag_of(q:B->bool))` o
    check (fun th -> is_forall(concl th) && free_in `gm:int` (concl th) &&
                     free_in `kc:(B->bool)frag` (concl th))) THEN
  ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_0] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* Written-out form of CURVE_ELL_LARGE_DEGREE_ALGCLOSED                      *)
let CURVE_ELL_LARGE_DEGREE_ALGCLOSED_EXPLICIT = prove
 (`!k l (h:A->B) x d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        &2 * &(curve_speciality_index (k,l) h frag_0) - &1 <=
        curve_divisor_degree (k,l) h d
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) =
            curve_divisor_degree (k,l) h d + &1 - &(curve_speciality_index
                (k,l) h frag_0)`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                      `d:(B->bool)frag`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_over (k,l) (h:A->B) /\ finitely_generated_extension (k,l) h /\
    curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
    perfect_field k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
      EXISTS_TAC `x:B` THEN ASM_SMT_TAC[transcendental_over];
      MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RIEMANN_ROCH_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:(B->bool)frag` (X_CHOOSE_THEN `g:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `g:num`] CURVE_RR_GENUS_UNIQUE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `frag_0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub kc d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `frag_0:(B->bool)frag`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `kc:(B->bool)frag`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:(B->bool)frag) frag_0 = x`;
                  FRAG_MODULE `frag_sub (x:(B->bool)frag) x = frag_0`;
                  CURVE_DIVISOR_DEGREE_0] THEN
  DISCH_THEN(LABEL_TAC "ed") THEN DISCH_THEN(LABEL_TAC "ek") THEN
  DISCH_THEN(LABEL_TAC "e0") THEN
  SUBGOAL_THEN `curve_divisor_degree (k,l) (h:A->B) kc = &2 * &g - &2`
  ASSUME_TAC THENL
   [REMOVE_THEN "ek" MP_TAC THEN REMOVE_THEN "e0" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_sub kc d))) = 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0 THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
    UNDISCH_TAC `&2 * &g - &1 <= curve_divisor_degree (k,l) (h:A->B) d` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "ed" MP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Strong approximation                                                      *)
(* ------------------------------------------------------------------------- *)

(* The genus is reached at every divisor of large enough degree              *)
let CURVE_GENUS_REACHED_LARGE_DEGREE = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h d0 + g <= curve_divisor_degree (k,l) h d
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) /\
            curve_divisor_degree (k,l) h d -
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) = g - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  SUBGOAL_THEN
   `frag_sub d d0 IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  ASM_SIMP_TAC[CURVE_LSPACE_FINITE] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub d (d0:(B->bool)frag)`]
    CURVE_LSPACE_DIMENSION_NONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `frag_sub d (d0:(B->bool)frag)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[CURVE_LSPACE_FINITE]; ALL_TAC] THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB] THEN
    UNDISCH_TAC
     `curve_divisor_degree (k,l) (h:A->B) d0 + g <=
      curve_divisor_degree (k,l) h d` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2
    (MP_TAC o REWRITE_RULE[curve_lspace; IN_ELIM_THM]) ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `z:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_sub d0 p IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) (frag_sub d0 p) -
    &(module_dimension k
       (submodule_generated k (algebra_module (k,l) h)
         (curve_lspace (k,l) h (frag_sub d0 p)))) = g - &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; INT_SUB_RZERO] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_sub d0 (p:(B->bool)frag)`; `p:(B->bool)frag`; `z:B`]
      CURVE_LSPACE_DIMENSION_PRINCIPAL) THEN
    ASM_REWRITE_TAC[FRAG_MODULE
     `frag_add (frag_sub d0 p) (p:(B->bool)frag) = d0`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w
        ==> dest_frag (frag_sub d0 p) w <= dest_frag d w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
      check (free_in `p:(B->bool)frag` o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
      check (free_in `z:B` o concl)) THEN
    ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `frag_sub d0 (p:(B->bool)frag)`; `d:(B->bool)frag`]
    CURVE_GENUS_REACHED_GE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CURVE_LSPACE_FINITE]);;

(* Strong approximation off one place                                        *)
let CURVE_STRONG_APPROXIMATION = prove
 (`!k l (h:A->B) g d0 s v0 d aa.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        s SUBSET {w | curve_place (k,l) h w} /\
        curve_place (k,l) h v0 /\ ~(v0 IN s) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. w IN s ==> aa w IN ring_carrier l) /\
        FINITE {w | w IN s /\
                    ~(aa w = ring_0 l \/
                      &0 <= curve_ord l w (aa w) + dest_frag d w)}
        ==> ?f. f IN ring_carrier l /\
                !w. w IN s
                    ==> ring_sub l (aa w) f = ring_0 l \/
                        &0 <= curve_ord l w (ring_sub l
                            (aa w) f) + dest_frag d w`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o
    check (is_conj o concl))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  ABBREV_TAC
   `n = num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0 + g -
                       curve_divisor_degree (k,l) h d))` THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) d0 + g -
    curve_divisor_degree (k,l) h d <= &n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d1 = frag_add d (frag_cmul (&n) (frag_of (v0:B->bool)))` THEN
  SUBGOAL_THEN
   `d1 IN group_carrier(free_abelian_group
           {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:B->bool. ~(w = v0) ==> dest_frag d1 w = dest_frag d w`
  ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN
    SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF; INT_MUL_RZERO;
             INT_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) d0 + g <=
    curve_divisor_degree (k,l) h d1`
  ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN
    REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_SINGLE] THEN
    SUBGOAL_THEN `&1 <= &(curve_place_degree (k,l) (h:A->B) v0):int`
    MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LE] THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_GE_1 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`&(curve_place_degree (k,l) (h:A->B) v0):int`,`e:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= &n * (e - &1):int` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS; INT_SUB_LE];
      ALL_TAC] THEN
    UNDISCH_TAC
     `curve_divisor_degree (k,l) (h:A->B) d0 + g -
      curve_divisor_degree (k,l) h d <= &n` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `d1:(B->bool)frag`]
    CURVE_GENUS_REACHED_LARGE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `r = RESTRICTION {w | curve_place (k,l) (h:A->B) w}
         (\w. if w IN s then aa w else ring_0 l)` THEN
  SUBGOAL_THEN `r IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_ADELE_SPACE_CARRIER; IN_ELIM_THM] THEN
    EXPAND_TAC "r" THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `frag_support d UNION
      {w | w IN s /\
           ~(aa w = ring_0 l \/
             &0 <= curve_ord l w (aa w) + dest_frag d (w:B->bool))}` THEN
    ASM_REWRITE_TAC[FINITE_UNION; FINITE_FRAG_SUPPORT] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; RESTRICTION] THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `~((r:(B->bool)->B) u IN u)` THEN EXPAND_TAC "r" THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[CURVE_PLACE_IMP]] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    ASM_CASES_TAC `dest_frag d (u:B->bool) = &0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_ADD_RID; DE_MORGAN_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((aa:(B->bool)->B) u IN u)` THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP];
      DISCH_TAC THEN UNDISCH_TAC `~((aa:(B->bool)->B) u IN u)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d1:(B->bool)frag`] CURVE_ADELE_EQ_REACHED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) (h:A->B) w /\ ~(x IN w)}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_POLES_FINITE_PRINCIPAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span k (curve_adele_space (k,l) (h:A->B))
     (curve_adele_bdd (k,l) h d1 UNION
      IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
            (ring_carrier l)) =
    group_setmul (FST(curve_adele_space (k,l) h))
     (curve_adele_bdd (k,l) h d1)
     (IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w} (\w. x))
            (ring_carrier l))`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `FST(curve_adele_space (k,l) (h:A->B))`;
      `SND(curve_adele_space (k,l) (h:A->B))`;
      `curve_adele_bdd (k,l) (h:A->B) d1`;
      `IMAGE (\x. RESTRICTION {w | curve_place (k,l) (h:A->B) w} (\w. x))
             (ring_carrier l)`] MODULE_SPAN_UNION) THEN
    REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[CURVE_ADELE_SPACE_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN BINOP_TAC THEN
    ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF; CURVE_ADELE_SPACE_MODULE;
                 CURVE_ADELE_BDD_SUBMODULE; CURVE_ADELE_DIAGONAL];
    ALL_TAC] THEN
  UNDISCH_TAC `r IN group_carrier(FST(curve_adele_space (k,l) (h:A->B)))` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(B->bool)->B` (X_CHOOSE_THEN `y:(B->bool)->B`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC)) ASSUME_TAC))) THEN
  EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) u` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(u:B->bool = v0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `u:B->bool` o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:(B->bool)->B`)) THEN
  EXPAND_TAC "r" THEN
  ASM_REWRITE_TAC[curve_adele_space; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                  RESTRICTED_PRODUCT_RING; RESTRICTION; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[curve_adele_bdd; IN_ELIM_THM] o
    check (fun th -> concl th = `a IN curve_adele_bdd (k,l) (h:A->B) d1`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `u:B->bool`)) THEN
  SUBGOAL_THEN `(a:(B->bool)->B) u IN ring_carrier l` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_REPARTITION_COMPONENT THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `h:A->B`;
      `restricted_product_ring {w | curve_place (k,l) (h:A->B) w}
        (\w. l) (\w. w)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE `ring_sub (r:B ring) (ring_add r x y) y = x`]);;

(* ------------------------------------------------------------------------- *)
(* Riemann's inequality: poles at one place, multiples of a pole divisor     *)
(* ------------------------------------------------------------------------- *)

let CURVE_POLE_ONLY_AT_PERFECT = prove
 (`!k l (h:A->B) v.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        curve_place (k,l) h v
        ==> ?f. f IN ring_carrier l /\ ~(f IN v) /\
                !w. curve_place (k,l) h w /\ ~(w = v) ==> f IN w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "l0")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN `field_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finitely_generated_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0)) = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_ZERO_DIMENSION_CONSTANTS THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "l0" (K ALL_TAC)] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
     STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC `n = num_of_int(abs g) + 1` THEN
  SUBGOAL_THEN `g + &1 <= &n:int` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_cmul (&n) (frag_of v) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_cmul (&n) (frag_of v))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2:int <= &(module_dimension k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_cmul (&n) (frag_of v)))))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `frag_cmul (&n) (frag_of (v:B->bool))`) THEN
    ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_SINGLE] THEN
    SUBGOAL_THEN `&1 <= &(curve_place_degree (k,l) (h:A->B) v):int`
    MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LE] THEN MATCH_MP_TAC CURVE_PLACE_DEGREE_GE_1 THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SPEC_TAC(`&(curve_place_degree (k,l) (h:A->B) v):int`,`e:int`) THEN
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= &n * (e - &1):int` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS; INT_SUB_LE];
      ALL_TAC] THEN
    UNDISCH_TAC `g + &1 <= &n:int` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(curve_lspace (k,l) (h:A->B) (frag_cmul (&n) (frag_of v)) SUBSET
      curve_lspace (k,l) h frag_0)`
  MP_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `frag_cmul (&n) (frag_of (v:B->bool))`;
                   `frag_0:(B->bool)frag`] CURVE_LSPACE_DIMENSION_MONO) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `&2:int <= &(module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_cmul (&n) (frag_of v)))))` THEN
    REWRITE_TAC[INT_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` MP_TAC) THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; DEST_FRAG_CMUL;
              DEST_FRAG_OF; INT_ADD_RID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    MP_TAC) THEN
  ASM_CASES_TAC `f = ring_0 (l:B ring)` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; INT_NOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  EXISTS_TAC `f:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w /\ ~(w = v) ==> &0 <= curve_ord l w f`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `w0:B->bool = v` THENL
     [UNDISCH_TAC `curve_ord l w0 (f:B) < &0` THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `w0:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_SIMP_TAC[]]);;

(* Written-out form of CURVE_ELL_POLE_MULTIPLES_ALGCLOSED                    *)
let CURVE_ELL_POLE_MULTIPLES_ALGCLOSED_EXPLICIT = prove
 (`!k l (h:A->B) x b.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag b w = max (&0) (--(curve_ord l w x)))
        ==> module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h frag_0)) = 1 /\
            ?m. 1 <= m /\
                !n. m <= n
                    ==> &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h (frag_cmul (&n) b)))) =
                        &n * curve_divisor_degree (k,l) h b + &1 -
                        &(curve_speciality_index (k,l) h frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_DIMENSION_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `curve_over (k,l) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_OVER_ALGCLOSED_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    MATCH_MP_TAC FUNCTION_FIELD_FINITELY_GENERATED THEN
    EXISTS_TAC `x:B` THEN ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `frag_0:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_0] THEN
  DISCH_THEN(SUBST_ALL_TAC o MATCH_MP (INT_ARITH
   `(p:bool) /\ (i:int) = &1 - (&0 + &1 - g) ==> g = i`)) THEN
  SUBGOAL_THEN `&1 <= curve_divisor_degree (k,l) (h:A->B) b` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`;
                   `b:(B->bool)frag`] CURVE_POLE_DIVISOR_DEGREE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
    MP_TAC(ISPECL
     [`I:B->B`;
      `subfield_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
      `l:B ring`] EXTENSION_DEGREE_EQ_0) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `1 + num_of_int(abs(curve_divisor_degree (k,l) (h:A->B) d0 +
                       &(curve_speciality_index (k,l) h frag_0)))` THEN
  REWRITE_TAC[ARITH_RULE `1 <= 1 + (n:num)`] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `curve_divisor_degree (k,l) (h:A->B) d0 +
    &(curve_speciality_index (k,l) h frag_0) <=
    &n * curve_divisor_degree (k,l) h b`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&0 <= &n * (curve_divisor_degree (k,l) (h:A->B) b - &1)`
    MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[INT_POS; INT_SUB_LE];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `n:num` o concl)) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `&(curve_speciality_index (k,l) (h:A->B) frag_0):int`;
                 `d0:(B->bool)frag`; `frag_cmul (&n) (b:(B->bool)frag)`]
    CURVE_GENUS_REACHED_LARGE_DEGREE) THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_CMUL] THEN
  INT_ARITH_TAC);;

(* Riemann's inequality for l finite over some k(x), with principal          *)
(* divisors and no separability                                              *)
let CURVE_RIEMANN_BOUNDED_GEN = prove
 (`!k l (h:A->B) x.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I
        ==> ?c. !d. d IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w}) /\
                    finitely_generated_module k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d))
                    ==> curve_divisor_degree (k,l) h d -
                        &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h d))) <= c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pd")
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRANSCENDENTAL_OVER_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l) (h:A->B) w ==> ~(curve_place_degree (k,l) h w = 0)`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `w:B->bool`]
      CURVE_PLACE_DEGREE_NONZERO_FUNCTION_FIELD) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_LSPACE_ZERO_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    CURVE_POLE_DIVISOR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:(B->bool)frag`]
    CURVE_POLE_DIVISOR_DEGREE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `b:(B->bool)frag`]
    CURVE_LSPACE_POLE_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B->bool)frag` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cn") (LABEL_TAC "lb")))) THEN
  ABBREV_TAC
   `n = extension_degree
         (subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k)),l)
         I` THEN
  EXISTS_TAC `curve_divisor_degree (k,l) (h:A->B) c - &n` THEN
  X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `d:(B->bool)frag`;
                 `b:(B->bool)frag`] CURVE_DIVISOR_SHIFT_BELOW_POLES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` (X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sh"))))) THEN
  USE_THEN "pd" (MP_TAC o SPEC `z:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(B->bool)frag`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pz")
     ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `frag_sub d (p:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_add (frag_cmul (&m) b) (c:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    frag_sub (frag_add (frag_cmul (&m) b) c) (frag_sub d (p:(B->bool)frag)) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h (frag_add (frag_cmul (&m) b) c)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub d (p:(B->bool)frag)`;
                 `frag_add (frag_cmul (&m) b) (c:(B->bool)frag)`]
    CURVE_LSPACE_DIMENSION_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN
    DISCH_THEN(LABEL_TAC "wp") THENL
     [REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_ADD; DEST_FRAG_CMUL] THEN
      USE_THEN "wp" (fun wp ->
        USE_THEN "pz" (fun th -> REWRITE_TAC[MATCH_MP th wp]) THEN
        MAP_EVERY (fun s -> USE_THEN s (MP_TAC o C MATCH_MP wp))
         ["sh"; "cn"]) THEN
      INT_ARITH_TAC;
      USE_THEN "nz" MATCH_MP_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`;
        `frag_sub (frag_add (frag_cmul (&m) b) c)
                  (frag_sub d (p:(B->bool)frag))`]
       CURVE_DIVISOR_SUPPORT_PLACE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_sub d (p:(B->bool)frag)`; `p:(B->bool)frag`; `z:B`]
    CURVE_LSPACE_DIMENSION_PRINCIPAL) THEN
  ASM_REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_sub d p) (p:(B->bool)frag) = d`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "lb" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_SUB;
              CURVE_DIVISOR_DEGREE_CMUL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The rational function field                                               *)
(* ------------------------------------------------------------------------- *)

(* ell(n p) = n + 1 for a degree-1 place p that is the only pole of a        *)
(* transcendental t, simple, when the constants are k                        *)
let CURVE_RATIONAL_POLE_LSPACE_GEN = prove
 (`!k l (h:A->B) t p n.
        field_extension (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        transcendental_over (k,l) h t /\
        curve_place (k,l) h p /\ curve_place_degree (k,l) h p = 1 /\
        curve_ord l p t = -- &1 /\
        (!w. curve_place (k,l) h w /\ ~(w = p) ==> &0 <= curve_ord l w t)
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_cmul (&n) (frag_of p)))) /\
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h (frag_cmul (&n) (frag_of p)))) =
            n + 1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "l0") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRANSCENDENTAL_OVER_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0)) /\
    module_dimension k
     (submodule_generated k (algebra_module (k,l) h)
       (curve_lspace (k,l) h frag_0)) = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE_CONSTANTS;
      MATCH_MP_TAC CURVE_LSPACE_ZERO_DIMENSION_CONSTANTS] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "l0" (K ALL_TAC)] THEN
  ABBREV_TAC `d = frag_cmul (&n) (frag_of (p:B->bool))` THEN
  SUBGOAL_THEN
   `d IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
    /\ (!w. curve_place (k,l) h w ==> &0 <= dest_frag d w) /\
    curve_divisor_degree (k,l) h d = &n /\
    (!w. dest_frag d w = if w = p then &n else &0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM; CURVE_DIVISOR_DEGREE_CMUL;
                 CURVE_DIVISOR_DEGREE_OF; DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN COND_CASES_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN TRY(INT_ARITH_TAC) THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(ARITH_RULE `n + 1 <= x /\ x <= n + 1 ==> x = n + 1`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
      CURVE_LSPACE_DIMENSION_LE) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LE]]
  THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`; `n + 1`]
    TRANSCENDENTAL_POWERS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\i. ring_pow l (t:B) i) {i | i < n + 1} SUBSET
    curve_lspace (k,l) (h:A->B) d`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_POW] THEN DISJ2_TAC THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `t:B`;
                   `i:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `i < n + 1` THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD] THEN
      INT_ARITH_TAC;
      REWRITE_TAC[INT_ADD_RID] THEN MATCH_MP_TAC INT_LE_MUL THEN
      REWRITE_TAC[INT_POS] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
    CURVE_LSPACE_SUBMODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] MODULE_ALGEBRA_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `IMAGE (\i. ring_pow l (t:B) i) {i | i < n + 1}`]
    MODULE_INDEPENDENT_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[algebra_module] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (ring_additive_group l)
      (curve_lspace (k,l) (h:A->B) d)`;
    `\a x. ring_mul l ((h:A->B) a) x`;
    `IMAGE (\i. ring_pow l (t:B) i) {i | i < n + 1}`]
   MODULE_INDEPENDENT_CARD_LE_DIMENSION) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_INDEPENDENT_SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(ARITH_RULE `a:num = b ==> a <= c ==> b <= c`) THEN
  MP_TAC(ISPECL [`\i. ring_pow l (t:B) i`; `{i:num | i < n + 1}`]
    CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN MESON_TAC[]);;

(* ell(d) = max 0 (deg d + 1) when moreover degree-0 divisors are            *)
(* principal                                                                 *)
let CURVE_RATIONAL_LSPACE_DIMENSION_GEN = prove
 (`!k l (h:A->B) t p d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        transcendental_over (k,l) h t /\
        curve_place (k,l) h p /\ curve_place_degree (k,l) h p = 1 /\
        curve_ord l p t = -- &1 /\
        (!w. curve_place (k,l) h w /\ ~(w = p) ==> &0 <= curve_ord l w t) /\
        (!e. e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
             /\ curve_divisor_degree (k,l) h e = &0
             ==> e IN curve_principal_divisors (k,l) h) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d)) /\
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) =
            max (&0) (curve_divisor_degree (k,l) h d + &1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "l0")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `!n. finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) (h:A->B))
           (curve_lspace (k,l) h (frag_cmul (&n) (frag_of p)))) /\
        module_dimension k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h (frag_cmul (&n) (frag_of p)))) =
        n + 1`
  (LABEL_TAC "pl") THENL
   [GEN_TAC THEN MATCH_MP_TAC CURVE_RATIONAL_POLE_LSPACE_GEN THEN
    EXISTS_TAC `t:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h frag_0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_ZERO_FINITE_CONSTANTS THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "l0" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
     (submodule_generated k (algebra_module (k,l) (h:A->B))
       (curve_lspace (k,l) h d))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_LSPACE_FINITE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `curve_divisor_degree (k,l) (h:A->B) d < &0` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`]
      CURVE_LSPACE_DIMENSION_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) d < &0` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `n = num_of_int(curve_divisor_degree (k,l) (h:A->B) d)` THEN
  SUBGOAL_THEN `&n = curve_divisor_degree (k,l) (h:A->B) d` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    ASM_REWRITE_TAC[GSYM INT_NOT_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `frag_sub d (frag_cmul (&n) (frag_of (p:B->bool)))` o
   check (free_in `curve_principal_divisors (k,l) (h:A->B)` o concl)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                 IN_ELIM_THM; CURVE_DIVISOR_DEGREE_SUB;
                 CURVE_DIVISOR_DEGREE_SINGLE] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `frag_cmul (&n) (frag_of (p:B->bool))`;
                 `frag_sub d (frag_cmul (&n) (frag_of (p:B->bool)))`;
                 `f:B`] CURVE_LSPACE_DIMENSION_PRINCIPAL) THEN
  ASM_REWRITE_TAC[FRAG_MODULE
   `frag_add (frag_cmul c (frag_of (p:B->bool)))
             (frag_sub d (frag_cmul c (frag_of p))) = d`] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "pl" (fun th -> REWRITE_TAC[CONJUNCT2(SPEC `n:num` th)]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    lhs(concl th) = `&n:int`)) THEN
  INT_ARITH_TAC);;

(* On k(x), over any field k: ell(d) = max 0 (deg d + 1)                     *)
let RATFUNC_LSPACE_DIMENSION = prove
 (`!(k:A ring) d.
        field k /\
        d IN group_carrier(free_abelian_group
              {w | curve_place (k,fraction_ring(poly_ring k (:1)))
                    (ring_fractionate (poly_ring k (:1))
                      {y | ring_regular (poly_ring k (:1)) y} o
                     poly_const k) w})
        ==> finitely_generated_module k
             (submodule_generated k
               (algebra_module (k,fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y} o poly_const k))
               (curve_lspace (k,fraction_ring(poly_ring k (:1)))
                 (ring_fractionate (poly_ring k (:1))
                   {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                 d)) /\
            &(module_dimension k
               (submodule_generated k
                 (algebra_module (k,fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k))
                 (curve_lspace (k,fraction_ring(poly_ring k (:1)))
                   (ring_fractionate (poly_ring k (:1))
                     {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
                   d))) =
            max (&0)
             (curve_divisor_degree (k,fraction_ring(poly_ring k (:1)))
               (ring_fractionate (poly_ring k (:1))
                 {y | ring_regular (poly_ring k (:1)) y} o poly_const k)
               d + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` CURVE_OVER_RATFUNC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `fraction_ring(poly_ring (k:A ring) (:1))`;
    `I:(((1->num)->A)#((1->num)->A)->bool)->
       (((1->num)->A)#((1->num)->A)->bool)`] RATFUNC_TOWER_SUBFIELD) THEN
  ASM_SIMP_TAC[FINITE_EXTENSION_ISOMORPHISM; RING_ISOMORPHISM_I;
               SEPARABLE_EXTENSION_REFL; I_O_ID; I_THM; RATFUNC_BASICS] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC CURVE_RATIONAL_LSPACE_DIMENSION_GEN THEN
  MAP_EVERY EXISTS_TAC
   [`ring_fractionate (poly_ring (k:A ring) (:1))
       {y | ring_regular (poly_ring k (:1)) y} (poly_var k one)`;
    `ratfunc_place_infty (k:A ring)`] THEN
  ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_PLACE_DEGREE_INFTY;
               RATFUNC_ORD_INFTY_X; RATFUNC_ORD_X_NONNEG;
               RATFUNC_PRINCIPAL_OF_DEGREE; RATFUNC_FIELD_EXTENSION] THEN
  MATCH_MP_TAC CURVE_CONSTANTS_BASE THEN
  EXISTS_TAC `ratfunc_place_infty (k:A ring)` THEN
  ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY; RATFUNC_PLACE_DEGREE_INFTY;
               RATFUNC_FIELD_EXTENSION]);;

(* ------------------------------------------------------------------------- *)
(* Sections of L(D) under Riemann-Roch                                       *)
(* ------------------------------------------------------------------------- *)

(* Written-out form of CURVE_RR_GENUS_ALGCLOSED:                             *)
(* Riemann-Roch with the genus i(0), and the constants, over an              *)
(* algebraically closed k                                                    *)
let CURVE_RR_GENUS_ALGCLOSED_EXPLICIT = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_extension (k,l) h
        ==> curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
            ?kc. kc IN group_carrier(free_abelian_group
                         {w | curve_place (k,l) h w}) /\
                 !d'. d' IN
                      group_carrier(free_abelian_group
                         {w | curve_place (k,l) h w})
                      ==> &(module_dimension k
                             (submodule_generated k (algebra_module (k,l) h)
                               (curve_lspace (k,l) h d'))) -
                          &(module_dimension k
                             (submodule_generated k (algebra_module (k,l) h)
                               (curve_lspace (k,l) h (frag_sub kc d')))) =
                          curve_divisor_degree (k,l) h d' + &1 -
                          &(curve_speciality_index (k,l) h frag_0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_lspace (k,l) (h:A->B) frag_0 = IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_RIEMANN_ROCH_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kc:(B->bool)frag` (X_CHOOSE_THEN `g:num`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kc:(B->bool)frag`;
                 `g:num`] CURVE_RR_GENUS_UNIQUE_EXPLICIT) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `kc:(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Weil space through curve_weil_space                                   *)
(* ------------------------------------------------------------------------- *)

(* The Weil space is a k-subspace of the dual of the repartitions            *)
let CURVE_WEIL_SPACE_SUBMODULE = prove
 (`!k l (h:A->B) d.
        field_extension (k,l) h
        ==> submodule k (dual_module k (curve_adele_space (k,l) h))
             (curve_weil_space (k,l) h d)`,
  PURE_REWRITE_TAC[curve_weil_space] THEN
  MATCH_ACCEPT_TAC CURVE_WEIL_SPACE_SUBMODULE_EXPLICIT);;

(* Omega(d) has dimension i(d) once the genus is reached                     *)
let CURVE_WEIL_SPACE_DIMENSION = prove
 (`!k l (h:A->B) g d0 d.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> module_dimension k
             (submodule_generated k
               (dual_module k (curve_adele_space (k,l) h))
               (curve_weil_space (k,l) h d)) =
            curve_speciality_index (k,l) h d`,
  PURE_REWRITE_TAC[curve_weil_space] THEN
  MATCH_ACCEPT_TAC CURVE_WEIL_SPACE_DIMENSION_EXPLICIT);;

(* Stichtenoth 1.5.9: two nonzero Weil differentials differ by a unique      *)
(* factor                                                                    *)
let CURVE_WEIL_RANK_ONE = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> (!om mu.
               (?e. e IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w}) /\
                    om IN curve_weil_space (k,l) h e) /\
               ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                     ==> om a = ring_0 k) /\
               (?e. e IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w}) /\
                    mu IN curve_weil_space (k,l) h e)
               ==> ?!x. x IN ring_carrier l /\
                        mu = RESTRICTION
                              (group_carrier(FST(curve_adele_space (k,l) h)))
                              (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                                     (\w. ring_mul l x (a w)))))`,
  PURE_REWRITE_TAC[curve_weil_space] THEN
  MATCH_ACCEPT_TAC CURVE_WEIL_RANK_ONE_EXPLICIT);;

(* Stichtenoth 1.5.10-1.5.11: a nonzero Weil differential has a largest      *)
(* divisor W with om in Omega(W)                                             *)
let CURVE_WEIL_DIVISOR_EXISTS = prove
 (`!k l (h:A->B) g d0 d om.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        om IN curve_weil_space (k,l) h d /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k)
        ==> ?wd. wd IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                 om IN curve_weil_space (k,l) h wd /\
                 !e. e IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                     om IN curve_weil_space (k,l) h e
                     ==> !w. curve_place (k,l) h w
                             ==> dest_frag e w <= dest_frag wd w`,
  PURE_REWRITE_TAC[curve_weil_space] THEN
  MATCH_ACCEPT_TAC CURVE_WEIL_DIVISOR_EXISTS_EXPLICIT);;

(* ell with the finrank convention written out                               *)
let CURVE_SPECIALITY_INDEX_WEIL_DIVISOR = prove
 (`!k l (h:A->B) wd om d.
        field_extension (k,l) h /\ curve_has_principal_divisors (k,l) h /\
        (!om mu.
           (?e. e IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                om IN curve_weil_space (k,l) h e) /\
           ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                 ==> om a = ring_0 k) /\
           (?e. e IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                mu IN curve_weil_space (k,l) h e)
           ==> ?!x. x IN ring_carrier l /\
                    mu = RESTRICTION
                          (group_carrier(FST(curve_adele_space (k,l) h)))
                          (\a. om(RESTRICTION {w | curve_place (k,l) h w}
                                 (\w. ring_mul l x (a w))))) /\
        wd IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        om IN curve_weil_space (k,l) h wd /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k) /\
        (!e. e IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             om IN curve_weil_space (k,l) h e
             ==> !w. curve_place (k,l) h w
                     ==> dest_frag e w <= dest_frag wd w) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_speciality_index (k,l) h d =
            if finitely_generated_module k
                (submodule_generated k (algebra_module (k,l) h)
                  (curve_lspace (k,l) h (frag_sub wd d)))
            then module_dimension k
                  (submodule_generated k (algebra_module (k,l) h)
                    (curve_lspace (k,l) h (frag_sub wd d)))
            else 0`,
  PURE_REWRITE_TAC[curve_weil_space] THEN
  MATCH_ACCEPT_TAC CURVE_SPECIALITY_INDEX_WEIL_DIVISOR_EXPLICIT);;

(* ------------------------------------------------------------------------- *)
(* The genus through curve_genus                                             *)
(* ------------------------------------------------------------------------- *)

let CURVE_ELL_LARGE_DEGREE_ALGCLOSED = prove
 (`!k l (h:A->B) x d.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        separable_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        &2 * &(curve_genus (k,l) h) - &1 <= curve_divisor_degree (k,l) h d
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) =
            curve_divisor_degree (k,l) h d + &1 - &(curve_genus (k,l) h)`,
  PURE_REWRITE_TAC[curve_genus] THEN
  MATCH_ACCEPT_TAC CURVE_ELL_LARGE_DEGREE_ALGCLOSED_EXPLICIT);;

(* Riemann-Roch with the genus i(0), and the constants, over an              *)
(* algebraically closed k                                                    *)
let CURVE_RR_GENUS_ALGCLOSED = prove
 (`!k l (h:A->B).
        algebraically_closed_field k /\
        field_extension (k,l) h /\ curve_over (k,l) h /\
        finitely_generated_extension (k,l) h
        ==> curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
            ?kc. kc IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                 !d'. d' IN group_carrier
                           (free_abelian_group {w | curve_place (k,l) h w})
                      ==> &(module_dimension k
                             (submodule_generated k (algebra_module (k,l) h)
                               (curve_lspace (k,l) h d'))) -
                          &(module_dimension k
                             (submodule_generated k (algebra_module (k,l) h)
                               (curve_lspace (k,l) h (frag_sub kc d')))) =
                          curve_divisor_degree (k,l) h d' + &1 -
                          &(curve_genus (k,l) h)`,
  PURE_REWRITE_TAC[curve_genus] THEN
  MATCH_ACCEPT_TAC CURVE_RR_GENUS_ALGCLOSED_EXPLICIT);;

(* Written out as curvetransport.ml's CURVE_SPECIALITY_INDEX_TRANSPORT       *)
let CURVE_GENUS_TRANSPORT = prove
 (`!k l l' (h:A->B) (h':A->C) u.
        field_extension (k,l) h /\ field_extension (k,l') h' /\
        ring_isomorphism (l,l') u /\
        (!c. c IN ring_carrier k ==> u(h c) = h' c)
        ==> curve_genus (k,l') h' = curve_genus (k,l) h`,
  PURE_REWRITE_TAC[curve_genus] THEN
  MATCH_ACCEPT_TAC CURVE_SPECIALITY_INDEX_TRANSPORT);;

(* ------------------------------------------------------------------------- *)
(* Bridges: curve_genus and the genus of curvegenus.ml                       *)
(* ------------------------------------------------------------------------- *)

(* curve_genus = ell(0) - 1 + g when D0 reaches the genus g                  *)
let CURVE_GENUS_SPECIALITY_REACHED = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1)
        ==> &(curve_genus (k,l) h) =
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h frag_0))) - &1 + g`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                       `d0:(B->bool)frag`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`; `frag_0:(B->bool)frag`]
    CURVE_SPECIALITY_INDEX_REACHED) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[curve_genus; CURVE_DIVISOR_DEGREE_0] THEN INT_ARITH_TAC);;

(* curve_genus is the genus g reached at D0 when the constants are the       *)
(* base field                                                                *)
let CURVE_GENUS_REACHED = prove
 (`!k l (h:A->B) g d0.
        field_extension (k,l) h /\ curve_over (k,l) h /\
        (?w. curve_place (k,l) h w) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h frag_0)) /\
        d0 IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        finitely_generated_module k
         (submodule_generated k (algebra_module (k,l) h)
           (curve_lspace (k,l) h d0)) /\
        curve_divisor_degree (k,l) h d0 -
        &(module_dimension k
           (submodule_generated k (algebra_module (k,l) h)
             (curve_lspace (k,l) h d0))) = g - &1 /\
        (!d. d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
            /\
             finitely_generated_module k
              (submodule_generated k (algebra_module (k,l) h)
                (curve_lspace (k,l) h d))
             ==> curve_divisor_degree (k,l) h d -
                 &(module_dimension k
                    (submodule_generated k (algebra_module (k,l) h)
                      (curve_lspace (k,l) h d))) <= g - &1) /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> &(curve_genus (k,l) h) = g`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                       `d0:(B->bool)frag`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:int`;
                 `d0:(B->bool)frag`] CURVE_GENUS_SPECIALITY_REACHED) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_DIMENSION_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* For a curve over a perfect k with constants k, curve_genus is reached     *)
(* at some D0 and gives the index of every divisor                           *)
let CURVE_GENUS_CURVE = prove
 (`!k l (h:A->B).
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
        ==> (?d0. d0 IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                  finitely_generated_module k
                   (submodule_generated k (algebra_module (k,l) h)
                     (curve_lspace (k,l) h d0)) /\
                  curve_divisor_degree (k,l) h d0 -
                  &(module_dimension k
                     (submodule_generated k (algebra_module (k,l) h)
                       (curve_lspace (k,l) h d0))) =
                  &(curve_genus (k,l) h) - &1 /\
                  (!d. d IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                       finitely_generated_module k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h d))
                       ==> curve_divisor_degree (k,l) h d -
                           &(module_dimension k
                              (submodule_generated k (algebra_module (k,l) h)
                                (curve_lspace (k,l) h d))) <=
                           &(curve_genus (k,l) h) - &1)) /\
            !d. d IN group_carrier
                      (free_abelian_group {w | curve_place (k,l) h w})
                ==> finitely_generated_module k
                     (quotient_module (curve_adele_space (k,l) h)
                       (module_span k (curve_adele_space (k,l) h)
                         (curve_adele_bdd (k,l) h d UNION
                          IMAGE (\x. RESTRICTION {w | curve_place (k,l) h w}
                                       (\w. x))
                                (ring_carrier l)))) /\
                    &(curve_speciality_index (k,l) h d) =
                    &(module_dimension k
                       (submodule_generated k (algebra_module (k,l) h)
                         (curve_lspace (k,l) h d))) -
                    (curve_divisor_degree (k,l) h d + &1 -
                     &(curve_genus (k,l) h))`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:int` (X_CHOOSE_THEN `d0:(B->bool)frag`
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&(curve_genus (k,l) (h:A->B)):int = g` SUBST1_TAC THENL
   [MATCH_MP_TAC CURVE_GENUS_REACHED THEN
    EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_SPECIALITY_INDEX_REACHED THEN
    EXISTS_TAC `d0:(B->bool)frag` THEN ASM_REWRITE_TAC[]]);;

(* k(x) has genus 0 over any field k                                         *)
let CURVE_GENUS_RATFUNC = prove
 (`!k:A ring.
        field k
        ==> curve_genus (k,fraction_ring(poly_ring k (:1)))
             (ring_fractionate (poly_ring k (:1))
               {y | ring_regular (poly_ring k (:1)) y} o poly_const k) = 0`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[curve_genus] THEN
  MP_TAC(ISPEC `k:A ring` RATFUNC_LSPACE_DIMENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC CURVE_SPECIALITY_INDEX_ZERO THEN
  EXISTS_TAC `&0:int` THEN
  ASM_SIMP_TAC[RATFUNC_FIELD_EXTENSION; CURVE_OVER_RATFUNC;
               FREE_ABELIAN_GROUP_CLOSURE; CURVE_DIVISOR_DEGREE_0] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `ratfunc_place_infty (k:A ring)` THEN
    ASM_SIMP_TAC[CURVE_PLACE_RATFUNC_PLACE_INFTY];
    INT_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_ACCEPT_TAC(INT_ARITH
     `!z:int. z - max (&0) (z + &1) <= &0 - &1`)]);;

(* Riemann-Roch through curve_genus with the divisor W of a nonzero Weil     *)
(* differential (a Weil canonical divisor): ell D - ell(W - D) = deg D +     *)
(* 1 - g, deg W = 2g - 2 and ell W = g                                       *)
let CURVE_GENUS_RIEMANN_ROCH = prove
 (`!k l (h:A->B) wd om.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        wd IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        om IN curve_weil_space (k,l) h wd /\
        ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
              ==> om a = ring_0 k) /\
        (!e. e IN group_carrier
                   (free_abelian_group {w | curve_place (k,l) h w}) /\
             om IN curve_weil_space (k,l) h e
             ==> !w. curve_place (k,l) h w
                     ==> dest_frag e w <= dest_frag wd w)
        ==> (!d. d IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w})
                 ==> &(module_dimension k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h d))) -
                     &(module_dimension k
                        (submodule_generated k (algebra_module (k,l) h)
                          (curve_lspace (k,l) h (frag_sub wd d)))) =
                     curve_divisor_degree (k,l) h d + &1 -
                     &(curve_genus (k,l) h)) /\
            curve_divisor_degree (k,l) h wd =
            &2 * &(curve_genus (k,l) h) - &2 /\
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h wd)) = curve_genus (k,l) h`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `wd:(B->bool)frag`;
                       `om:((B->bool)->B)->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_CURVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) (LABEL_TAC "idx")) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `&(curve_genus (k,l) (h:A->B)):int`; `d0:(B->bool)frag`]
    CURVE_WEIL_RANK_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!d. d IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> finitely_generated_module k
             (submodule_generated k (algebra_module (k,l) h)
               (curve_lspace (k,l) h d))`
  (LABEL_TAC "fin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_OVER_LSPACE_FINITE THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[TRANSCENDENTAL_OVER_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h d))) -
            &(module_dimension k
               (submodule_generated k (algebra_module (k,l) h)
                 (curve_lspace (k,l) h (frag_sub wd d)))) =
            curve_divisor_degree (k,l) h d + &1 - &(curve_genus (k,l) h)`
  (LABEL_TAC "rr") THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `finitely_generated_module k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h (frag_sub wd d)))`
    ASSUME_TAC THENL
     [USE_THEN "fin" MATCH_MP_TAC THEN ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `wd:(B->bool)frag`;
                   `om:((B->bool)->B)->A`; `d:(B->bool)frag`]
      CURVE_SPECIALITY_INDEX_WEIL_DIVISOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "idx" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "rr" MATCH_ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "rr" (fun th ->
    MP_TAC(SPEC `frag_0:(B->bool)frag` th) THEN
    MP_TAC(SPEC `wd:(B->bool)frag` th)) THEN
  ASM_REWRITE_TAC[FREE_ABELIAN_GROUP_CLOSURE] THEN
  REWRITE_TAC[FRAG_MODULE `frag_sub (wd:(B->bool)frag) wd = frag_0`;
              FRAG_MODULE `frag_sub (wd:(B->bool)frag) frag_0 = wd`;
              CURVE_DIVISOR_DEGREE_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    CURVE_LSPACE_ZERO_DIMENSION_CONSTANTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC);;


(* A canonical divisor in Riemann-Roch form.                                 *)
(* A nonzero Weil differential exists (C11R_WEIL_NONZERO, from a divisor     *)
(* of large degree by CURVE_GENUS_CURVE and CURVE_WEIL_SPACE_DIMENSION);     *)
(* it is the antecedent of CURVE_GENUS_RIEMANN_ROCH, whose first conjunct    *)
(* is the main statement.                                                    *)

let CURVE_WEIL_CANONICAL_RIEMANN_ROCH =
  let C11R_WEIL_NONZERO = prove
   (`!k l (h:A->B).
       perfect_field k /\ finitely_generated_extension (k,l) h /\
       curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
       ==> ?d om. d IN group_carrier
                         (free_abelian_group {w | curve_place (k,l) h w}) /\
                  om IN curve_weil_space (k,l) h d /\
                  ~(!a. a IN group_carrier(FST(curve_adele_space (k,l) h))
                        ==> om a = ring_0 k)`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_ADELE_SPACE_MODULE) THEN
    SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN X_CHOOSE_TAC `p:B->bool` th)
     (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC) (LABEL_TAC "idx")) THEN
    ABBREV_TAC `d = frag_cmul (--(&2)) (frag_of(p:B->bool))` THEN
    SUBGOAL_THEN
     `d IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                   IN_ELIM_THM];
      ALL_TAC] THEN
    EXISTS_TAC `d:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    REFUTE_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    SUBGOAL_THEN
     `curve_weil_space (k,l) (h:A->B) d =
      {group_id(FST(dual_module k (curve_adele_space (k,l) h)))}`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:((B->bool)->B)->A` THEN
      REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `f:((B->bool)->B)->A` o
          check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
          REWRITE_RULE[curve_weil_space; IN_ELIM_THM]) THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`;
                       `f:((B->bool)->B)->A`] IN_DUAL_MODULE) THEN
        MP_TAC(ISPECL [`k:A ring`; `curve_adele_space (k,l) (h:A->B)`]
          DUAL_MODULE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th ->
          REWRITE_TAC[CONJUNCT1(funpow 2 CONJUNCT2 th)]) THEN
        STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `group_carrier(FST(curve_adele_space (k,l) (h:A->B)))` THEN
        ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
        DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
        MP_TAC(ISPECL [`k:A ring`;
          `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
          `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
          SUBMODULE_IMP_SUBGROUP) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[CURVE_WEIL_SPACE_SUBMODULE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `&(curve_genus (k,l) (h:A->B)):int`; `d0:(B->bool)frag`;
                   `d:(B->bool)frag`] CURVE_WEIL_SPACE_DIMENSION) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`;
      `FST(dual_module k (curve_adele_space (k,l) (h:A->B)))`;
      `SND(dual_module k (curve_adele_space (k,l) (h:A->B)))`]
      MODULE_DIMENSION_TRIVIAL_SUBMODULE) THEN
    ASM_SIMP_TAC[PAIR; MODULE_DUAL_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    REMOVE_THEN "idx" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:B->bool`]
      CURVE_PLACE_DEGREE_GE_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_dimension k
       (submodule_generated k (algebra_module (k,l) (h:A->B))
         (curve_lspace (k,l) h d)) = 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CURVE_LSPACE_DIMENSION_0 THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "d" THEN
    ASM_SIMP_TAC[CURVE_DIVISOR_DEGREE_CMUL; CURVE_DIVISOR_DEGREE_OF] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC) in
  prove
   (`!k l (h:A->B).
       perfect_field k /\ finitely_generated_extension (k,l) h /\
       curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
       ==> ?wd. wd IN group_carrier
                       (free_abelian_group {w | curve_place (k,l) h w}) /\
                !d. d IN group_carrier
                          (free_abelian_group {w | curve_place (k,l) h w})
                    ==> &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h d))) -
                        &(module_dimension k
                           (submodule_generated k (algebra_module (k,l) h)
                             (curve_lspace (k,l) h (frag_sub wd d)))) =
                        curve_divisor_degree (k,l) h d + &1 -
                        &(curve_genus (k,l) h)`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] C11R_WEIL_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag`
     (X_CHOOSE_THEN `om:((B->bool)->B)->A` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_GENUS_CURVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:(B->bool)frag` STRIP_ASSUME_TAC o
      CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `&(curve_genus (k,l) (h:A->B)):int`; `d0:(B->bool)frag`;
                   `d:(B->bool)frag`; `om:((B->bool)->B)->A`]
      CURVE_WEIL_DIVISOR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `wd:(B->bool)frag` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `wd:(B->bool)frag` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `wd:(B->bool)frag`;
                   `om:((B->bool)->B)->A`] CURVE_GENUS_RIEMANN_ROCH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;
