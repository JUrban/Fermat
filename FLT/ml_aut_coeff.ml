(* ========================================================================= *)
(* Modularity lifting, the automorphic side: H^1 OF THE CONGRUENCE SUBGROUPS *)
(* Gamma_H(N) WITH COEFFICIENTS IN A MODULE OF GL2(Z/m), in the notions      *)
(* (hcoh_h1_space, hcoh_h1 of FLT/cohtransferhecke.ml) and the notions       *)
(* of FLT/ml_aut_defs.ml (ml_coeff_module, ml_h1_coeff, ml_hecke_coeff,      *)
(* ml_coeff_eigen). The five main statements:                                *)
(*                                                                           *)
(*   ML_COEFF_CONST    the trivial module k: a system occurs in H^1 with     *)
(*                     coefficients iff it occurs in Hom(Gamma_H(N), k)      *)
(*   ML_COEFF_MIDDLE   0 -> v1 -> v2 -> v3 -> 0: a system of v2 occurs in    *)
(*                     v1 or in v3                                           *)
(*   ML_COEFF_SUB      a non-Eisenstein system of v1 occurs in v2            *)
(*   ML_COEFF_TWIST    twisting the action by a character of the             *)
(*                     determinant multiplies T_l by the value at l          *)
(*   ML_COEFF_REDUCE   an eigenclass with coefficients in a lattice over a   *)
(*                     discrete valuation ring gives the reduced system in   *)
(*                     the reduction of the lattice                          *)
(*                                                                           *)
(* How the proofs go. A class is handled through a crossed homomorphism      *)
(* representing it (section 2: the projection hcoh_h1pi, equality of         *)
(* classes, the induced map hcoh_h1_map, exactness in the middle). The       *)
(* Hecke operator of a principal crossed homomorphism is principal, with     *)
(* the norm sum hcoh_norm0 as primitive, and the Hecke operators are         *)
(* natural on cocycles (section 3); so an eigenclass of v1 that dies in v2   *)
(* has, at a prime l with trivial twist, the eigenvalue by which the norm    *)
(* acts on the invariants of v3, which is the index l + 1 (ML_COEFF_SUB).    *)
(* ML_COEFF_MIDDLE: if the image in v3 of an eigenclass x of v2 is zero, x   *)
(* comes from v1, and the preimage of the line of x is a finite dimensional  *)
(* space on which the commuting operators T_l - th(l) map into the kernel:   *)
(* a commuting family of endomorphisms that maps a subspace u into a         *)
(* proper subspace has a common kernel vector in u (section 1, induction on  *)
(* the dimension; no Fitting decomposition). ML_COEFF_REDUCE: H^1 of the     *)
(* lattice is a finitely generated module X over the discrete valuation      *)
(* ring; an element of X killed by all T_l - c(l) cannot exist if X is the   *)
(* sum of the maximal ideal times X and the images of the T_l - c(l)         *)
(* (Nakayama and a noetherian induction, section 1); X modulo the maximal    *)
(* ideal embeds in H^1 of the reduction, and the first lemma applies to the  *)
(* image. ML_COEFF_CONST: for the trivial action the classes are singletons  *)
(* of homomorphisms; the Hecke operator of hcoh_h1 (right cosets, chosen     *)
(* representatives) and cohcarrier_hecke_t (left cosets, the transfer        *)
(* element) agree, by the section of the right cosets made of the inverses   *)
(* of the left coset representatives.                                        *)
(*                                                                           *)
(* ML_COEFF_TWIST: on the level group (determinant 1) the twisted action is  *)
(* the original one, and the twisted T_l is eps(l) T_l. In ML_COEFF_REDUCE   *)
(* the module vm is read over the valuation ring by restriction of scalars.  *)
(*                                                                           *)
(* Sections 1 and 2a hold general lemmas (modules, crossed homomorphisms,    *)
(* cosets). No new constant; two tactics (MLCOEFF_ASM_REWRITE_TAC,           *)
(* MLCOEFF_ASM_SIMP_TAC). It pins the numeral                                *)
(* priorities after its needs lines and restores the interface at its end.   *)
(*                                                                           *)
(* THE NEEDS LINES. Every line is used; one name that needs it:              *)
(*   artinlocal.ml        the constant residue_map                           *)
(*   gammahfg.ml          COHCARRIER_GAMMA_H_FINITELY_GENERATED              *)
(*   dedekind_struct.ml   the constant DVR                                   *)
(*   ml_aut_defs.ml       the constants ml_coeff_module, ml_coeff_eigen; its *)
(*                        own needs lines bring the H^1 with                 *)
(*                        coefficients and the level groups                  *)
(*                        (HCOH_H1_C_TOP_COMMUTE of cohdclasscomm.ml,        *)
(*                        COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME of            *)
(*                        cohindex.ml)                                       *)
(* In this order a fresh load reads every file under the numeral priorities  *)
(* of a fresh load of the needs line that brings it.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 98 of the 110 theorems of this file are kept. *)

let ml_aut_coeff_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/artinlocal.ml";;
type_invention_error := false;;
needs "FLT/gammahfg.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
needs "FLT/cohcarrier_base.ml";;
type_invention_error := true;;

let ml_aut_coeff_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ASM_REWRITE_TAC and ASM_SIMP_TAC without the assumptions that carry one   *)
(* of the given labels. After MP_TAC of an instance of a labelled assumption *)
(* the rewriting must not use that assumption itself: it would turn the      *)
(* instance into T.                                                          *)
let MLCOEFF_ASM_REWRITE_TAC (labs:string list) thl : tactic =
  fun (asl,w) ->
    REWRITE_TAC
     (map snd (filter (fun (l,_) -> not(mem l labs)) asl) @ thl) (asl,w);;

let MLCOEFF_ASM_SIMP_TAC (labs:string list) thl : tactic =
  fun (asl,w) ->
    SIMP_TAC
     (map snd (filter (fun (l,_) -> not(mem l labs)) asl) @ thl) (asl,w);;

(* ========================================================================= *)
(* 1. Modules with a commuting family of endomorphisms.                      *)
(* ========================================================================= *)

(* What a module homomorphism preserves, for modules given as pairs.         *)
let MODULE_HOMOMORPHISM_CLAUSES = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_homomorphism r (M,N) f
        ==> (!x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N)) /\
            f(group_id(FST M)) = group_id(FST N) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> f(group_mul (FST M) x y) =
                       group_mul (FST N) (f x) (f y)) /\
            (!x. x IN group_carrier(FST M)
                 ==> f(group_inv (FST M) x) = group_inv (FST N) (f x)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> f(group_div (FST M) x y) =
                       group_div (FST N) (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> f(SND M a x) = SND N a (f x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN SMT_TAC[]);;

(* A proper submodule of a submodule has smaller dimension.                  *)
let MODULE_SUBMODULE_PROPER_DIMENSION_LT = prove
 (`!r (M:B group#(A->B->B)) u v.
        field r /\ module r M /\ finitely_generated_module r M /\
        submodule r M u /\ submodule r M v /\ u SUBSET v /\ ~(u = v)
        ==> module_dimension r (submodule_generated r M u) <
            module_dimension r (submodule_generated r M v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `u:B->bool`; `v:B->bool`]
    SUBMODULE_EQ_BY_DIMENSION) THEN
  ASM_REWRITE_TAC[]);;

(* The kernel of an endomorphism inside a submodule is a submodule.          *)
let SUBMODULE_ENDOMORPHISM_KERNEL = prove
 (`!r (M:B group#(A->B->B)) f u.
        module r M /\ module_homomorphism r (M,M) f /\ submodule r M u
        ==> submodule r M {x | x IN u /\ f x = group_id(FST M)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:B | x IN u /\ f x = group_id(FST(M:B group#(A->B->B)))} =
    u INTER group_kernel (FST M,FST M) f`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(u:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B)))`
    MP_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_GEN; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[group_kernel] THEN SET_TAC[];
    MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN ASM_REWRITE_TAC[]]);;

(* The multiples of one element form a submodule.                            *)
let SUBMODULE_CYCLIC = prove
 (`!r (M:B group#(A->B->B)) x.
        module r M /\ x IN group_carrier(FST M)
        ==> submodule r M {SND M a x | a | a IN ring_carrier r}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN GEN_TAC THEN
  MAP_EVERY X_GEN_TAC [`G:B group`; `e:A->B->B`; `x:B`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[]);;

(* SUBMODULE_HOMOMORPHIC_PREIMAGE for modules that are not given as pairs.   *)
let SUBMODULE_HOMOMORPHIC_PREIMAGE_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f t.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        submodule r N t
        ==> submodule r M {x | x IN group_carrier(FST M) /\ f x IN t}`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE);;

(* A module with a basis over an integral domain has no torsion: the         *)
(* multiplication by a nonzero scalar is injective.                          *)
let MODULE_BASIS_SMUL_INJECTIVE = prove
 (`!r (M:B group#(A->B->B)) b a x y.
        integral_domain r /\ module r M /\ module_basis r M b /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M) /\
        SND M a x = SND M a y
        ==> x = y`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`; `a:A`; `x:B`;
    `y:B`] THEN
  REWRITE_TAC[module_basis] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_SPAN_INDEPENDENT_INTER_TORSION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; module_torsion; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `group_div G (x:B) y`) THEN
  ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_EQ_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_DIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:A`; `x:B`; `y:B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_MESON_TAC[MODULE_SMUL]);;

(* Finite generation passes from a restriction of scalars to the module.     *)
let FINITELY_GENERATED_MODULE_OF_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)).
        ring_homomorphism(r,s) h /\ module s M /\
        finitely_generated_module r (restrict_scalars h M)
        ==> finitely_generated_module s M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:C->B->B`] THEN
  REWRITE_TAC[RESTRICT_SCALARS_PAIR; finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_SUBSET THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:C->B->B)`;
      `t:B->bool`] MODULE_SPAN_RESTRICT_SCALARS_SUBSET) THEN
    ASM_REWRITE_TAC[RESTRICT_SCALARS_PAIR]]);;

(* For a surjective ring homomorphism the submodules of the restriction of   *)
(* scalars are submodules (the converse of SUBMODULE_RESTRICT_SCALARS_GEN).  *)
let SUBMODULE_RESTRICT_SCALARS_EPI = prove
 (`!r s (h:A->C) (M:B group#(C->B->B)) n.
        ring_epimorphism(r,s) h /\ submodule r (restrict_scalars h M) n
        ==> submodule s M n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; RESTRICT_SCALARS; ring_epimorphism] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[]);;

(* A commuting family of endomorphisms of a finite dimensional module over a *)
(* field that maps a submodule u into itself and into a submodule w not      *)
(* containing u has a common kernel vector in u. Induction on the dimension  *)
(* of u: if s i0 is not zero on u, pass to its kernel in u when that is not  *)
(* inside w, and to its image (with the image of u INTER w) otherwise.       *)
let MODULE_COMMUTING_FAMILY_COMMON_KERNEL = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (s:I->B->B) (ix:I->bool).
        field r /\ module r M /\ finitely_generated_module r M /\
        (!i. i IN ix ==> module_homomorphism r (M,M) (s i)) /\
        (!i j x. i IN ix /\ j IN ix /\ x IN group_carrier(FST M)
                 ==> s i (s j x) = s j (s i x))
        ==> !u w. submodule r M u /\ submodule r M w /\ ~(u SUBSET w) /\
                  (!i x. i IN ix /\ x IN u ==> s i x IN u /\ s i x IN w)
                  ==> ?x. x IN u /\ ~(x = group_id(FST M)) /\
                          !i. i IN ix ==> s i x = group_id(FST M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "homs")
     (LABEL_TAC "comm"))))) THEN
  SUBGOAL_THEN
   `!j. j IN ix
        ==> (!x. x IN group_carrier(FST M)
                 ==> (s:I->B->B) j x IN
                     group_carrier(FST(M:B group#(A->B->B)))) /\
            s j (group_id(FST M)) = group_id(FST M) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> s j (group_div (FST M) x y) =
                       group_div (FST M) (s j x) (s j y))`
  (LABEL_TAC "homf") THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(s:I->B->B) j`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n u w. submodule r (M:B group#(A->B->B)) u /\ submodule r M w /\
            ~(u SUBSET w) /\
            (!i x. i IN ix /\ x IN u ==> (s:I->B->B) i x IN u /\ s i x IN w) /\
            module_dimension r (submodule_generated r M u) = n
            ==> ?x. x IN u /\ ~(x = group_id(FST M)) /\
                    !i. i IN ix ==> s i x = group_id(FST M)`
   (fun th ->
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`module_dimension r
           (submodule_generated r (M:B group#(A->B->B)) u)`;
        `u:B->bool`; `w:B->bool`] th) THEN
      ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`u:B->bool`; `w:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "stab")
     ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(!x. x IN u ==> x IN group_carrier(FST(M:B group#(A->B->B)))) /\
    group_id(FST M) IN w /\
    (!x y. x IN u /\ y IN u ==> group_div (FST M) x y IN u) /\
    (!x y. x IN w /\ y IN w ==> group_mul (FST M) x y IN w)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `u:B->bool`]
      SUBMODULE_GEN) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `w:B->bool`]
      SUBMODULE_GEN) THEN
    ASM_REWRITE_TAC[subgroup_of; group_div; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!i x. i IN ix /\ x IN u
          ==> (s:I->B->B) i x = group_id(FST(M:B group#(A->B->B)))`
  THENL
   [UNDISCH_TAC `~((u:B->bool) SUBSET w)` THEN
    REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(group_id(FST(M:B group#(A->B->B))) IN w)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i0:I`; `x0:B`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `kr = {x:B | x IN u /\
                (s:I->B->B) i0 x = group_id(FST(M:B group#(A->B->B)))}` THEN
  SUBGOAL_THEN `submodule r (M:B group#(A->B->B)) (kr:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "kr" THEN MATCH_MP_TAC SUBMODULE_ENDOMORPHISM_KERNEL THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:B. x IN kr ==> x IN u) /\ ~(x0 IN kr) /\
    (!j x. j IN ix /\ x IN kr ==> (s:I->B->B) j x IN kr /\ s j x IN w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kr" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`j:I`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:I->B->B) i0 (s j x) = group_id(FST(M:B group#(A->B->B)))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(s:I->B->B) j (s i0 x)` THEN CONJ_TAC THENL
       [USE_THEN "comm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN USE_THEN "homf" (MP_TAC o SPEC `j:I`) THEN
        MLCOEFF_ASM_REWRITE_TAC ["homf"] [] THEN SIMP_TAC[]];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension r (submodule_generated r (M:B group#(A->B->B)) kr) < n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_SUBMODULE_PROPER_DIMENSION_LT THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((x0:B) IN u)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(kr:B->bool) SUBSET w` THENL
   [ALL_TAC;
    USE_THEN "ih" (MP_TAC o SPEC
     `module_dimension r (submodule_generated r (M:B group#(A->B->B)) kr)`)
    THEN MLCOEFF_ASM_REWRITE_TAC ["ih"] [] THEN
    DISCH_THEN(MP_TAC o SPECL [`kr:B->bool`; `w:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[]] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ABBREV_TAC `im1 = IMAGE ((s:I->B->B) i0) u` THEN
  ABBREV_TAC `im0 = IMAGE ((s:I->B->B) i0) (u INTER w)` THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) (im1:B->bool) /\
    submodule r M (im0:B->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["im1"; "im0"] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN ASM_SIMP_TAC[SUBMODULE_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN im1 ==> ?x. x IN u /\ y = (s:I->B->B) i0 x) /\
    (!x. x IN u ==> s i0 x IN im1) /\
    (!x. x IN u /\ x IN w ==> s i0 x IN im0) /\
    (!y. y IN im0 ==> ?x. x IN u /\ x IN w /\ y = s i0 x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ima") (CONJUNCTS_THEN2 (LABEL_TAC "imb")
    (CONJUNCTS_THEN2 (LABEL_TAC "imc") (LABEL_TAC "ime")))) THENL
   [MAP_EVERY EXPAND_TAC ["im1"; "im0"] THEN
    REWRITE_TAC[IN_IMAGE; IN_INTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension r (submodule_generated r (M:B group#(A->B->B)) im1) < n`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_SUBMODULE_PROPER_DIMENSION_LT THEN
    ASM_REWRITE_TAC[SUBSET] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "ima" (MP_TAC o SPEC `y:B`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["ima"] [] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((u:B->bool) SUBSET w)` THEN REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "ima" (MP_TAC o SPEC `y:B`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["ima"] [] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((im1:B->bool) SUBSET im0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((u:B->bool) SUBSET w)` THEN
    REWRITE_TAC[SUBSET; CONTRAPOS_THM] THEN DISCH_THEN(LABEL_TAC "sub") THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `(s:I->B->B) i0 x`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    USE_THEN "ime" (MP_TAC o SPEC `(s:I->B->B) i0 x`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["ime"] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `x IN group_carrier(FST(M:B group#(A->B->B))) /\
      y IN group_carrier(FST M)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_div (FST(M:B group#(A->B->B))) x y IN kr`
    ASSUME_TAC THENL
     [EXPAND_TAC "kr" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `x = group_mul (FST(M:B group#(A->B->B))) (group_div (FST M) x y) y`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_div] THEN GROUP_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j y. j IN ix /\ y IN im1
          ==> (s:I->B->B) j y IN im1 /\ s j y IN im0`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:I`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "ima" (MP_TAC o SPEC `y:B`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["ima"] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `(s:I->B->B) j (s i0 x) = s i0 (s j x)` SUBST1_TAC THENL
     [USE_THEN "comm" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "stab" (MP_TAC o SPECL [`j:I`; `x:B`]) THEN
    MLCOEFF_ASM_REWRITE_TAC ["stab"] [] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC
   `module_dimension r (submodule_generated r (M:B group#(A->B->B)) im1)`)
  THEN MLCOEFF_ASM_REWRITE_TAC ["ih"] [] THEN
  DISCH_THEN(MP_TAC o SPECL [`im1:B->bool`; `im0:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ima" (MP_TAC o SPEC `y:B`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["ima"] [] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* (a / b) / (c / d) = (a / c) / (b / d) in an abelian group.                *)
let ABELIAN_GROUP_DIV_DIV_SWAP = prove
 (`!G a b c d:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G
        ==> group_div G (group_div G a b) (group_div G c d) =
            group_div G (group_div G a c) (group_div G b d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; ABELIAN_GROUP_MUL_AC] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV;
               GROUP_MUL]);;

(* The shifts t i - a i of a commuting family of endomorphisms by scalars   *)
(* are endomorphisms and commute.                                           *)
let MODULE_COMMUTING_FAMILY_SHIFT = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (t:I->B->B) (a:I->A) (ix:I->bool).
        module r M /\
        (!i. i IN ix
             ==> module_homomorphism r (M,M) (t i) /\ a i IN ring_carrier r) /\
        (!i j x. i IN ix /\ j IN ix /\ x IN group_carrier(FST M)
                 ==> t i (t j x) = t j (t i x))
        ==> (!i. i IN ix
                 ==> module_homomorphism r (M,M)
                      (\x. group_div (FST M) (t i x) (SND M (a i) x))) /\
            (!i j x.
                 i IN ix /\ j IN ix /\ x IN group_carrier(FST M)
                 ==> group_div (FST M)
                      (t i (group_div (FST M) (t j x) (SND M (a j) x)))
                      (SND M (a i)
                        (group_div (FST M) (t j x) (SND M (a j) x))) =
                     group_div (FST M)
                      (t j (group_div (FST M) (t i x) (SND M (a i) x)))
                      (SND M (a j)
                        (group_div (FST M) (t i x) (SND M (a i) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "homs") (LABEL_TAC "comm"))) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> (!x. x IN group_carrier(FST M)
                 ==> (t:I->B->B) i x IN
                     group_carrier(FST(M:B group#(A->B->B)))) /\
            (!x. x IN group_carrier(FST M)
                 ==> SND M ((a:I->A) i) x IN group_carrier(FST M)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> t i (group_div (FST M) x y) =
                       group_div (FST M) (t i x) (t i y)) /\
            (!b x. b IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> t i (SND M b x) = SND M b (t i x)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> SND M (a i) (group_div (FST M) x y) =
                       group_div (FST M) (SND M (a i) x) (SND M (a i) y))`
  (LABEL_TAC "tf") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "homs" (MP_TAC o SPEC `i:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["homs"] [] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(t:I->B->B) i`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `SND (M:B group#(A->B->B)) ((a:I->A) i)`]
      MODULE_HOMOMORPHISM_CLAUSES) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV_GEN THEN
    ASM_SIMP_TAC[ETA_AX; MODULE_HOMOMORPHISM_SCALAR_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `j:I`; `x:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:I->B->B) j (t i x) = t i (t j x)` ASSUME_TAC THENL
   [USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "comm" (K ALL_TAC) THEN
  USE_THEN "tf" (MP_TAC o SPEC `i:I`) THEN
  USE_THEN "tf" (MP_TAC o SPEC `j:I`) THEN
  USE_THEN "homs" (MP_TAC o SPEC `i:I`) THEN
  USE_THEN "homs" (MP_TAC o SPEC `j:I`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["tf"; "homs"] [] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:I->B->B) i x IN group_carrier(FST(M:B group#(A->B->B))) /\
    t j x IN group_carrier(FST M) /\
    SND M ((a:I->A) i) x IN group_carrier(FST M) /\
    SND M (a j) x IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:I->B->B) i (t j x) IN group_carrier(FST(M:B group#(A->B->B))) /\
    SND M ((a:I->A) j) (t i x) IN group_carrier(FST M) /\
    SND M (a i) (t j x) IN group_carrier(FST M) /\
    SND M (a i) (SND M (a j) x) IN group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND M ((a:I->A) j) (SND M (a i) x) =
    SND (M:B group#(A->B->B)) (a i) (SND M (a j) (x:B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC ABELIAN_GROUP_DIV_DIV_SWAP THEN
  ASM_REWRITE_TAC[]);;

(* Simultaneous eigenvectors of a commuting family: k a field, M a finite    *)
(* dimensional module, t i commuting endomorphisms, u a submodule stable     *)
(* under the t i, w a submodule not containing u with (t i - a i) u inside   *)
(* w: there is a nonzero x in u with t i x = a i x for all i. (With u the    *)
(* whole module: a system of eigenvalues that occurs in a nonzero quotient   *)
(* occurs in the module.)                                                    *)
let MODULE_COMMUTING_FAMILY_EIGENVECTOR = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (t:I->B->B) (a:I->A) (ix:I->bool) u w.
        field r /\ module r M /\ finitely_generated_module r M /\
        (!i. i IN ix
             ==> module_homomorphism r (M,M) (t i) /\ a i IN ring_carrier r) /\
        (!i j x. i IN ix /\ j IN ix /\ x IN group_carrier(FST M)
                 ==> t i (t j x) = t j (t i x)) /\
        submodule r M u /\ submodule r M w /\ ~(u SUBSET w) /\
        (!i x. i IN ix /\ x IN u
               ==> t i x IN u /\
                   group_div (FST M) (t i x) (SND M (a i) x) IN w)
        ==> ?x. x IN u /\ ~(x = group_id(FST M)) /\
                !i. i IN ix ==> t i x = SND M (a i) x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "homs")
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN u ==> x IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!x y. x IN u /\ y IN u ==> group_div (FST M) x y IN u) /\
    (!b x. b IN ring_carrier r /\ x IN u ==> SND M b x IN u)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `u:B->bool`]
      SUBMODULE_GEN) THEN
    ASM_REWRITE_TAC[subgroup_of; group_div; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> (!x. x IN group_carrier(FST M)
                 ==> (t:I->B->B) i x IN
                     group_carrier(FST(M:B group#(A->B->B)))) /\
            (!x. x IN group_carrier(FST M)
                 ==> SND M ((a:I->A) i) x IN group_carrier(FST M)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> t i (group_div (FST M) x y) =
                       group_div (FST M) (t i x) (t i y)) /\
            (!b x. b IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> t i (SND M b x) = SND M b (t i x)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> SND M (a i) (group_div (FST M) x y) =
                       group_div (FST M) (SND M (a i) x) (SND M (a i) y))`
  (LABEL_TAC "tf") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "homs" (MP_TAC o SPEC `i:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["homs"] [] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(t:I->B->B) i`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `SND (M:B group#(A->B->B)) ((a:I->A) i)`]
      MODULE_HOMOMORPHISM_CLAUSES) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `\i x. group_div (FST(M:B group#(A->B->B))) ((t:I->B->B) i x)
                     (SND M ((a:I->A) i) x)`;
    `ix:I->bool`] MODULE_COMMUTING_FAMILY_COMMON_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `t:I->B->B`; `a:I->A`;
      `ix:I->bool`] MODULE_COMMUTING_FAMILY_SHIFT) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`u:B->bool`; `w:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:I`; `x:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`i:I`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "ker"))) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "ker" (MP_TAC o SPEC `i:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["ker"] [] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
    USE_THEN "tf" (MP_TAC o SPEC `i:I`) THEN MLCOEFF_ASM_SIMP_TAC ["tf"] []]);;

(* A noetherian module M with a commuting family of endomorphisms s i and a  *)
(* stable submodule n such that M is the sum of n and the images of the s i  *)
(* (every submodule containing them is M): an element whose images under all *)
(* s i lie in n lies in n. (If the coinvariants of M / n vanish, so do the   *)
(* invariants.) Proof: a maximal counterexample k, an element x outside k    *)
(* and an index i0 with s i0 M not inside k; both k + s i0 M and the         *)
(* preimage of k under s i0 are larger than k, so they are no                *)
(* counterexamples, which puts x into k.                                     *)
let NOETHERIAN_MODULE_COMMUTING_FAMILY_COINVARIANTS = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (s:I->B->B) (ix:I->bool).
        module r M /\ noetherian_module r M /\
        (!i. i IN ix ==> module_homomorphism r (M,M) (s i)) /\
        (!i j x. i IN ix /\ j IN ix /\ x IN group_carrier(FST M)
                 ==> s i (s j x) = s j (s i x))
        ==> !n. submodule r M n /\
                (!i x. i IN ix /\ x IN n ==> s i x IN n) /\
                (!z. submodule r M z /\ n SUBSET z /\
                     (!i x. i IN ix /\ x IN group_carrier(FST M)
                            ==> s i x IN z)
                     ==> z = group_carrier(FST M))
                ==> !x. x IN group_carrier(FST M) /\
                        (!i. i IN ix ==> s i x IN n)
                        ==> x IN n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "homs") (LABEL_TAC "comm")))) THEN
  SUBGOAL_THEN
   `!j. j IN ix
        ==> (!y. y IN group_carrier(FST M)
                 ==> (s:I->B->B) j y IN
                     group_carrier(FST(M:B group#(A->B->B)))) /\
            s j (group_id(FST M)) = group_id(FST M) /\
            (!y z. y IN group_carrier(FST M) /\ z IN group_carrier(FST M)
                   ==> s j (group_mul (FST M) y z) =
                       group_mul (FST M) (s j y) (s j z))`
  (LABEL_TAC "homf") THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(s:I->B->B) j`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `bad = {n:B->bool |
           submodule r (M:B group#(A->B->B)) n /\
           (!i x. i IN ix /\ x IN n ==> (s:I->B->B) i x IN n) /\
           (!z. submodule r M z /\ n SUBSET z /\
                (!i x. i IN ix /\ x IN group_carrier(FST M) ==> s i x IN z)
                ==> z = group_carrier(FST M)) /\
           ?x. x IN group_carrier(FST M) /\
               (!i. i IN ix ==> s i x IN n) /\ ~(x IN n)}` THEN
  ASM_CASES_TAC `bad:(B->bool)->bool = {}` THENL
   [X_GEN_TAC `n:B->bool` THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN UNDISCH_TAC `bad:(B->bool)->bool = {}` THEN
    EXPAND_TAC "bad" THEN
    DISCH_THEN(MP_TAC o SPEC `n:B->bool` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[NOT_IN_EMPTY; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `F ==> p`) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`]
    NOETHERIAN_MODULE_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `bad:(B->bool)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "bad" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "max"))) THEN
  EXPAND_TAC "bad" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kstab")
   (CONJUNCTS_THEN2 (LABEL_TAC "kz")
     (X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "xk") ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(!y. y IN k ==> y IN group_carrier(FST(M:B group#(A->B->B)))) /\
    group_id(FST M) IN k /\
    (!y. y IN k ==> group_inv (FST M) y IN k) /\
    (!y z. y IN k /\ z IN k ==> group_mul (FST M) y z IN k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `k:B->bool`]
      SUBMODULE_GEN) THEN
    ASM_REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k'. submodule r (M:B group#(A->B->B)) k' /\ k SUBSET k' /\ ~(k' = k) /\
         (!i x. i IN ix /\ x IN k' ==> (s:I->B->B) i x IN k')
         ==> !y. y IN group_carrier(FST M) /\ (!i. i IN ix ==> s i y IN k')
                 ==> y IN k'`
  (LABEL_TAC "good") THENL
   [X_GEN_TAC `k':B->bool` THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN
    STRIP_TAC THEN ASM_CASES_TAC `(y:B) IN k'` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "max" (MP_TAC o SPEC `k':B->bool`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["max"] [PSUBSET] THEN EXPAND_TAC "bad" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B->bool` THEN STRIP_TAC THEN
      USE_THEN "kz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `k':B->bool` THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!i z. i IN ix /\ z IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (s:I->B->B) i z IN (k:B->bool)`
  THENL
   [USE_THEN "kz" (MP_TAC o SPEC `k:B->bool`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["kz"] [SUBSET_REFL] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:B) IN k)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i0 z0. i0 IN ix /\ z0 IN group_carrier(FST(M:B group#(A->B->B))) /\
            ~((s:I->B->B) i0 z0 IN k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `n1 = {y:B | y IN group_carrier(FST(M:B group#(A->B->B))) /\
                (s:I->B->B) i0 y IN k}` THEN
  SUBGOAL_THEN `submodule r (M:B group#(A->B->B)) (n1:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "n1" THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `(s:I->B->B) i0`; `k:B->bool`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MLCOEFF_ASM_SIMP_TAC ["good"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:B. y IN k ==> y IN n1) /\ x IN n1 /\
    (!y. y IN n1 ==> y IN group_carrier(FST(M:B group#(A->B->B))) /\
                     (s:I->B->B) i0 y IN k)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "n1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MLCOEFF_ASM_SIMP_TAC ["good"] [];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j y. j IN ix /\ y IN n1 ==> (s:I->B->B) j y IN (n1:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "n1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`j:I`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "homf" (MP_TAC o SPEC `j:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["homf"] [] THEN
    STRIP_TAC THEN
    CONJ_TAC THENL [MLCOEFF_ASM_SIMP_TAC ["good"] []; ALL_TAC] THEN
    SUBGOAL_THEN `(s:I->B->B) i0 (s j y) = s j (s i0 y)` SUBST1_TAC THENL
     [USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "kstab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `n2 = group_setmul (FST(M:B group#(A->B->B))) k
           (IMAGE ((s:I->B->B) i0) (group_carrier(FST M)))` THEN
  SUBGOAL_THEN `submodule r (M:B group#(A->B->B)) (n2:B->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "n2" THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `k:B->bool`;
      `IMAGE ((s:I->B->B) i0) (group_carrier(FST(M:B group#(A->B->B))))`]
     SUBMODULE_GROUP_SETMUL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN MLCOEFF_ASM_SIMP_TAC ["good"] [] THEN
    MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`] SUBMODULE_CARRIER) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN n2
         ==> ?p z. p IN k /\ z IN group_carrier(FST(M:B group#(A->B->B))) /\
                   y = group_mul (FST M) p ((s:I->B->B) i0 z)) /\
    (!p z. p IN k /\ z IN group_carrier(FST M)
           ==> group_mul (FST M) p (s i0 z) IN n2)`
  (CONJUNCTS_THEN2 (LABEL_TAC "n2a") (LABEL_TAC "n2b")) THENL
   [EXPAND_TAC "n2" THEN
    REWRITE_TAC[group_setmul; IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p. p IN k ==> p IN (n2:B->bool)) /\
    (!z. z IN group_carrier(FST(M:B group#(A->B->B)))
         ==> (s:I->B->B) i0 z IN n2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `p:B` THEN DISCH_TAC THEN
      USE_THEN "n2b" (MP_TAC o SPECL
       [`p:B`; `group_id(FST(M:B group#(A->B->B)))`]) THEN
      USE_THEN "homf" (MP_TAC o SPEC `i0:I`) THEN
      MLCOEFF_ASM_SIMP_TAC ["n2b"; "homf"; "good"] [GROUP_ID; GROUP_MUL_RID];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "n2b" (MP_TAC o SPECL
       [`group_id(FST(M:B group#(A->B->B)))`; `z:B`]) THEN
      USE_THEN "homf" (MP_TAC o SPEC `i0:I`) THEN
      MLCOEFF_ASM_SIMP_TAC ["n2b"; "homf"; "good"] [GROUP_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j y. j IN ix /\ y IN n2 ==> (s:I->B->B) j y IN (n2:B->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:I`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "n2a" (MP_TAC o SPEC `y:B`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["n2a"] [] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `z:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       SUBST_ALL_TAC)))) THEN
    USE_THEN "homf" (MP_TAC o SPEC `j:I`) THEN
    USE_THEN "homf" (MP_TAC o SPEC `i0:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["homf"] [] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:I->B->B) j (group_mul (FST(M:B group#(A->B->B))) p (s i0 z)) =
      group_mul (FST M) (s j p) (s i0 (s j z))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `group_mul (FST(M:B group#(A->B->B))) ((s:I->B->B) j p)
                  (s j (s i0 z))` THEN
      CONJ_TAC THENL
       [MLCOEFF_ASM_SIMP_TAC ["good"] [];
        AP_TERM_TAC THEN USE_THEN "comm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "n2b" MATCH_MP_TAC THEN MLCOEFF_ASM_SIMP_TAC ["good"] []];
    ALL_TAC] THEN
  ASM_CASES_TAC `(x:B) IN n2` THENL
   [ALL_TAC;
    USE_THEN "good" (MP_TAC o SPEC `n2:B->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((s:I->B->B) i0 z0 IN k)` THEN
      MLCOEFF_ASM_SIMP_TAC ["good"] [];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
      MLCOEFF_ASM_SIMP_TAC ["good"] []]] THEN
  USE_THEN "n2a" (MP_TAC o SPEC `x:B`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["n2a"] [] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `z:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     SUBST_ALL_TAC)))) THEN
  USE_THEN "good" (MP_TAC o SPEC `n1:B->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(group_mul (FST(M:B group#(A->B->B))) p ((s:I->B->B) i0 z) IN k)` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `z:B`)] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    USE_THEN "homf" (MP_TAC o SPEC `j:I`) THEN
    USE_THEN "homf" (MP_TAC o SPEC `i0:I`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["homf"] [] THEN REPEAT STRIP_TAC THEN
    EXPAND_TAC "n1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [MLCOEFF_ASM_SIMP_TAC ["good"] []; ALL_TAC] THEN
    SUBGOAL_THEN `(s:I->B->B) i0 (s j z) = s j (s i0 z)` SUBST1_TAC THENL
     [USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "comm" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `p IN group_carrier(FST(M:B group#(A->B->B))) /\
      (s:I->B->B) i0 z IN group_carrier(FST M) /\
      s j p IN group_carrier(FST M) /\
      s j (s i0 z) IN group_carrier(FST M) /\
      s j p IN k`
    STRIP_ASSUME_TAC THENL [MLCOEFF_ASM_SIMP_TAC ["good"] []; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (FST(M:B group#(A->B->B))) ((s:I->B->B) j p)
                (s j (s i0 z)) IN k`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul (FST(M:B group#(A->B->B))) ((s:I->B->B) j p)
                  (s j (s i0 z)) =
        s j (group_mul (FST M) p (s i0 z))`
      SUBST1_TAC THENL [MLCOEFF_ASM_SIMP_TAC ["good"] []; ALL_TAC] THEN
      USE_THEN "xk" (MP_TAC o SPEC `j:I`) THEN
      MLCOEFF_ASM_REWRITE_TAC ["xk"] [];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:I->B->B) j (s i0 z) =
      group_mul (FST(M:B group#(A->B->B))) (group_inv (FST M) (s j p))
                (group_mul (FST M) (s j p) (s j (s i0 z)))`
    SUBST1_TAC THENL [GROUP_TAC; MLCOEFF_ASM_SIMP_TAC ["good"] []];
    DISCH_TAC] THEN
  UNDISCH_TAC
   `~(group_mul (FST(M:B group#(A->B->B))) p ((s:I->B->B) i0 z) IN k)` THEN
  MLCOEFF_ASM_SIMP_TAC ["good"] []);;

(* Both summands lie in the sum of two submodules.                           *)
let SUBMODULE_GROUP_SETMUL_SUPERSET = prove
 (`!r (M:B group#(A->B->B)) p q.
        submodule r M p /\ submodule r M q
        ==> p SUBSET group_setmul (FST M) p q /\
            q SUBSET group_setmul (FST M) p q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET; group_setmul;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC [`x:B`; `group_id(FST(M:B group#(A->B->B)))`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    MAP_EVERY EXISTS_TAC [`group_id(FST(M:B group#(A->B->B)))`; `x:B`] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID]]);;

(* Over a local ring: if a nonzero element of a noetherian module is killed  *)
(* by a commuting family of endomorphisms, then the maximal ideal times M    *)
(* and the images of the family do not generate M: a proper submodule        *)
(* contains them all (Nakayama's lemma and the previous theorem).            *)
let LOCAL_NOETHERIAN_MODULE_COMMUTING_FAMILY_PROPER = prove
 (`!(r:A ring) (M:B group#(A->B->B)) (s:I->B->B) (ix:I->bool) x.
        local_ring r /\ module r M /\ noetherian_module r M /\
        (!i. i IN ix ==> module_homomorphism r (M,M) (s i)) /\
        (!i j y. i IN ix /\ j IN ix /\ y IN group_carrier(FST M)
                 ==> s i (s j y) = s j (s i y)) /\
        x IN group_carrier(FST M) /\ ~(x = group_id(FST M)) /\
        (!i. i IN ix ==> s i x = group_id(FST M))
        ==> ?z. submodule r M z /\ ~(z = group_carrier(FST M)) /\
                (!a y. a IN ring_carrier r /\ ~(ring_unit r a) /\
                       y IN group_carrier(FST M)
                       ==> SND M a y IN z) /\
                (!i y. i IN ix /\ y IN group_carrier(FST M) ==> s i y IN z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "homs")
    (CONJUNCTS_THEN2 (LABEL_TAC "comm") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!i. i IN ix
        ==> (!y. y IN group_carrier(FST M)
                 ==> (s:I->B->B) i y IN
                     group_carrier(FST(M:B group#(A->B->B)))) /\
            s i (group_id(FST M)) = group_id(FST M)`
  (LABEL_TAC "homf") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `(s:I->B->B) i`] MODULE_HOMOMORPHISM_CLAUSES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `imset = {(s:I->B->B) i y | i,y |
             i IN ix /\ y IN group_carrier(FST(M:B group#(A->B->B)))}` THEN
  ABBREV_TAC
   `jm = module_ideal_product r (M:B group#(A->B->B))
           {a | a IN ring_carrier r /\ ~ring_unit r a}
           (group_carrier(FST M))` THEN
  SUBGOAL_THEN
   `(imset:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B))) /\
    (!i y. i IN ix /\ y IN group_carrier(FST M)
           ==> (s:I->B->B) i y IN imset)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "imset" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    X_GEN_TAC `y:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:I` (X_CHOOSE_THEN `w:B`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (M:B group#(A->B->B)) (module_span r M (imset:B->bool)) /\
    submodule r M (jm:B->bool) /\
    ring_ideal r {a:A | a IN ring_carrier r /\ ~ring_unit r a}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; GSYM LOCAL_RING_IDEAL_NONUNITS] THEN
    EXPAND_TAC "jm" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_setmul (FST(M:B group#(A->B->B))) (module_span r M (imset:B->bool))
                 (jm:B->bool)` THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `module_span r (M:B group#(A->B->B)) (imset:B->bool)`;
                 `jm:B->bool`] SUBMODULE_GROUP_SETMUL_SUPERSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sup1") (LABEL_TAC "sup2")) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `module_span r (M:B group#(A->B->B)) (imset:B->bool)`; `jm:B->bool`]
     SUBMODULE_GROUP_SETMUL) THEN
    ASM_REWRITE_TAC[PAIR];
    DISCH_TAC THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `module_span r (M:B group#(A->B->B)) (imset:B->bool)`]
     MODULE_NAKAYAMA_LOCAL)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NOETHERIAN_IMP_FINITELY_GENERATED_MODULE]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `s:I->B->B`;
                   `ix:I->bool`]
      NOETHERIAN_MODULE_COMMUTING_FAMILY_COINVARIANTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `{group_id(FST(M:B group#(A->B->B)))}`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                       `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
        ASM_REWRITE_TAC[PAIR];
        REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        X_GEN_TAC `zs:B->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [ASM_SMT_TAC[SUBMODULE_GEN; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
        UNDISCH_TAC
         `module_span r (M:B group#(A->B->B)) (imset:B->bool) =
          group_carrier(FST M)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC MODULE_SPAN_MINIMAL_GEN THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "imset" THEN
        REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_SIMP_TAC[IN_SING]];
    MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "sup2" MATCH_MP_TAC THEN EXPAND_TAC "jm" THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `{a:A | a IN ring_carrier r /\ ~ring_unit r a}`;
      `group_carrier(FST(M:B group#(A->B->B)))`; `a:A`; `y:B`]
     MODULE_IDEAL_PRODUCT_INC) THEN
    ASM_REWRITE_TAC[PAIR; IN_ELIM_THM];
    MAP_EVERY X_GEN_TAC [`i:I`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "sup1" MATCH_MP_TAC THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* 2a. Crossed homomorphisms.                                                *)
(* ========================================================================= *)

(* The module of crossed homomorphisms and its submodule of principal ones.  *)
let CROSSED_HOMOMORPHISMS_MODULE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> module r M /\ abelian_group(FST M) /\
            module r (product_module (group_carrier G) (\s:K. M)) /\
            submodule r (product_module (group_carrier G) (\s:K. M))
                        (crossed_homomorphisms G M act) /\
            module r
             (subgroup_generated
               (FST(product_module (group_carrier G) (\s:K. M)))
               (crossed_homomorphisms G M act),
              SND(product_module (group_carrier G) (\s:K. M))) /\
            group_carrier
             (subgroup_generated
               (FST(product_module (group_carrier G) (\s:K. M)))
               (crossed_homomorphisms G M act)) =
            crossed_homomorphisms G M act /\
            principal_crossed_homomorphisms G M act SUBSET
            crossed_homomorphisms G M act /\
            submodule r
             (subgroup_generated
               (FST(product_module (group_carrier G) (\s:K. M)))
               (crossed_homomorphisms G M act),
              SND(product_module (group_carrier G) (\s:K. M)))
             (principal_crossed_homomorphisms G M act)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:K group)`;
                 `\s:K. M:B group#(A->B->B)`] MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(product_module (group_carrier (G:K group))
          (\s:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier (G:K group))
          (\s:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`;
    `principal_crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
       (act:K->B->B)`] SUBMODULE_OF_SUBGROUP_GENERATED) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(product_module (group_carrier (G:K group))
          (\s:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier (G:K group))
          (\s:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`]
   MODULE_SUBMODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(product_module (group_carrier (G:K group))
          (\s:K. M:B group#(A->B->B)))`;
    `SND(product_module (group_carrier (G:K group))
          (\s:K. M:B group#(A->B->B)))`;
    `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]);;

(* Two crossed homomorphisms that agree on a set generating G are equal.     *)
let CROSSED_HOMOMORPHISMS_EQ_ON_GENERATORS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) u f f'.
     group_module r G M act /\
     f IN crossed_homomorphisms G M act /\
     f' IN crossed_homomorphisms G M act /\
     group_carrier(subgroup_generated G u) = group_carrier G /\
     (!x. x IN u ==> f x = f' x)
     ==> f = f'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!(h:K->B) y.
      h IN crossed_homomorphisms G (M:B group#(A->B->B)) act /\
      y IN group_carrier G
      ==> h(group_inv G y) =
          group_inv (FST M) (act (group_inv G y) (h y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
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
    ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ASSUME
   `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`) THEN
  MP_TAC(ASSUME
   `(f':K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:K group`;
                 `\x:K. x IN group_carrier G /\ (f:K->B) x = f' x`;
                 `u:K->bool`] SUBGROUP_GENERATED_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GROUP_ID] THEN ASM_SMT_TAC[CROSSED_HOMOMORPHISM_ID];
      ALL_TAC] THEN
    CONJ_TAC THEN ASM_SIMP_TAC[GROUP_INV; GROUP_MUL];
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:K` THEN
    ASM_CASES_TAC `(x:K) IN group_carrier G` THEN ASM_SMT_TAC[]]);;

(* For a finitely generated group and a noetherian module the module of      *)
(* crossed homomorphisms is noetherian: restriction to a finite generating   *)
(* set embeds it into a finite product of copies of the module.              *)
let NOETHERIAN_MODULE_CROSSED_HOMOMORPHISMS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        finitely_generated_group G /\ group_module r G M act /\
        noetherian_module r M
        ==> noetherian_module r
             (subgroup_generated
               (FST(product_module (group_carrier G) (\s:K. M)))
               (crossed_homomorphisms G M act),
              SND(product_module (group_carrier G) (\s:K. M)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finitely_generated_group]) THEN
  DISCH_THEN(X_CHOOSE_THEN `u0:K->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `u = group_carrier G INTER (u0:K->bool)` THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G (u:K->bool)) = group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[GSYM SUBGROUP_GENERATED_RESTRICT] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(u:K->bool) /\ u SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_SIMP_TAC[FINITE_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated
       (FST(product_module (group_carrier G) (\s:K. M:B group#(A->B->B))))
       (crossed_homomorphisms G M (act:K->B->B)),
      SND(product_module (group_carrier G) (\s:K. M:B group#(A->B->B))))`;
    `product_module (u:K->bool) (\s:K. M:B group#(A->B->B))`]
   NOETHERIAN_MODULE_MONOMORPHIC_PREIMAGE) THEN
  EXISTS_TAC `\f:K->B. RESTRICTION (u:K->bool) (\s. f s)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE THEN
      X_GEN_TAC `y:K` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MP_TAC(ISPECL [`r:A ring`; `group_carrier(G:K group)`;
                     `\s:K. M:B group#(A->B->B)`; `y:K`]
        MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `(u:K->bool) SUBSET group_carrier G` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[FST] THEN
      MAP_EVERY X_GEN_TAC [`f:K->B`; `f':K->B`] THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
      MATCH_MP_TAC CROSSED_HOMOMORPHISMS_EQ_ON_GENERATORS THEN
      MAP_EVERY EXISTS_TAC
       [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
        `u:K->bool`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NOETHERIAN_PRODUCT_MODULE THEN ASM_REWRITE_TAC[]]);;

(* (a * c) / (d / e) = (a / (b / e)) * (c / (d / b)) in an abelian group.    *)
let ABELIAN_GROUP_MUL_DIV_DIV_TELESCOPE = prove
 (`!G a b c d e:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G /\
        c IN group_carrier G /\ d IN group_carrier G /\ e IN group_carrier G
        ==> group_div G (group_mul G a c) (group_div G d e) =
            group_mul G (group_div G a (group_div G b e))
                        (group_div G c (group_div G d b))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_DIV_DIV; GROUP_DIV] THEN AP_TERM_TAC THEN
  REWRITE_TAC[group_div] THEN
  SUBGOAL_THEN `group_mul G b d:A = group_mul G d b` SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group]; GROUP_TAC]);;

(* a / (a / b) = b in an abelian group.                                      *)
let ABELIAN_GROUP_DIV_DIV_CANCEL = prove
 (`!G a b:A.
        abelian_group G /\ a IN group_carrier G /\ b IN group_carrier G
        ==> group_div G a (group_div G a b) = b`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV] THEN
  SUBGOAL_THEN
   `group_mul G b (group_inv G a):A = group_mul G (group_inv G a) b`
  SUBST1_TAC THENL
   [ASM_MESON_TAC[abelian_group; GROUP_INV];
    ASM_SIMP_TAC[GROUP_MUL_RINV_CANCEL]]);;

(* What a homomorphism of G-modules preserves.                               *)
let GROUP_MODULE_HOMOMORPHISM_CLAUSES = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
    (act':K->C->C) u.
        group_module_homomorphism r G (M,N) (act,act') u
        ==> (!x. x IN group_carrier(FST M) ==> u x IN group_carrier(FST N)) /\
            u(group_id(FST M)) = group_id(FST N) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> u(group_mul (FST M) x y) =
                       group_mul (FST N) (u x) (u y)) /\
            (!x. x IN group_carrier(FST M)
                 ==> u(group_inv (FST M) x) = group_inv (FST N) (u x)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> u(group_div (FST M) x y) =
                       group_div (FST N) (u x) (u y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> u(SND M a x) = SND N a (u x)) /\
            (!s x. s IN group_carrier G /\ x IN group_carrier(FST M)
                   ==> u(act s x) = act' s (u x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  REWRITE_TAC[]);;

(* The action of a group element respects division in the module.            *)
let GROUP_MODULE_ACTION_DIV = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s x y.
        group_module r G M act /\ s IN group_carrier G /\
        x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
        ==> act s (group_div (FST M) x y) =
            group_div (FST M) (act s x) (act s y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[group_div] THEN ASM_SIMP_TAC[GROUP_INV]);;

(* A crossed homomorphism divided by a principal one is a crossed            *)
(* homomorphism.                                                             *)
let CROSSED_HOMOMORPHISMS_DIV_PRINCIPAL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f b.
        group_module r G M act /\ f IN crossed_homomorphisms G M act /\
        b IN group_carrier(FST M)
        ==> RESTRICTION (group_carrier G)
             (\s. group_div (FST M) (f s) (group_div (FST M) (act s b) b)) IN
            crossed_homomorphisms G M act`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `!s x y. s IN group_carrier G /\ x IN group_carrier(FST M) /\
            y IN group_carrier(FST M)
            ==> (act:K->B->B) s (group_div (FST(M:B group#(A->B->B))) x y) =
                group_div (FST M) (act s x) (act s y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MODULE_ACTION_DIV THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; GROUP_DIV];
    MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; GROUP_DIV] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_DIV_TELESCOPE THEN
    ASM_SIMP_TAC[]]);;

(* Exactness in the middle on cocycles: u injective from M1 to M2 with image *)
(* the kernel of v from M2 to M3. If v o f is the principal crossed          *)
(* homomorphism of v b, then f divided by the principal crossed homomorphism *)
(* of b is u o f1 for a crossed homomorphism f1 with values in M1.           *)
let CROSSED_HOMOMORPHISMS_EXACT_MIDDLE = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (act1:K->B->B) (act2:K->C->C) (act3:K->D->D) (u:B->C) (v:C->D) f b.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        (!x y. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M1) /\
               u x = u y ==> x = y) /\
        (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
             ==> ?x. x IN group_carrier(FST M1) /\ u x = y) /\
        f IN crossed_homomorphisms G M2 act2 /\ b IN group_carrier(FST M2) /\
        (!s. s IN group_carrier G
             ==> v(f s) = group_div (FST M3) (act3 s (v b)) (v b))
        ==> ?f1. f1 IN crossed_homomorphisms G M1 act1 /\
                 !s. s IN group_carrier G
                     ==> group_div (FST M2) (f s) (u(f1 s)) =
                         group_div (FST M2) (act2 s b) b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uh")
    (CONJUNCTS_THEN2 (LABEL_TAC "vh") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vf")))))))))) THEN
  USE_THEN "uh" (STRIP_ASSUME_TAC o MATCH_MP
    GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  USE_THEN "vh" (STRIP_ASSUME_TAC o MATCH_MP
    GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  SUBGOAL_THEN
   `abelian_group(FST(M2:C group#(A->C->C))) /\
    (!s x. s IN group_carrier G /\ x IN group_carrier(FST M1)
           ==> (act1:K->B->B) s x IN
               group_carrier(FST(M1:B group#(A->B->B)))) /\
    (!s x. s IN group_carrier G /\ x IN group_carrier(FST M2)
           ==> (act2:K->C->C) s x IN group_carrier(FST M2)) /\
    (!s x. s IN group_carrier G /\ x IN group_carrier(FST M3)
           ==> (act3:K->D->D) s x IN group_carrier(FST(M3:D group#(A->D->D))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                   `act1:K->B->B`] GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`] GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                   `act3:K->D->D`] GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`] GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (f:K->C) s IN group_carrier(FST(M2:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:K->C) IN crossed_homomorphisms G (M2:C group#(A->C->C)) act2` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `f:K->C`; `b:C`]
    CROSSED_HOMOMORPHISMS_DIV_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SIMP_RULE[RESTRICTION; GROUP_MUL] o
    REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM;
                 RESTRICTION_IN_EXTENSIONAL]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ttc") (LABEL_TAC "ttm")) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> ?x. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
                (u:B->C) x =
                group_div (FST(M2:C group#(A->C->C))) ((f:K->C) s)
                          (group_div (FST M2) (act2 s b) b)`
  (LABEL_TAC "lift") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN USE_THEN "ker" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(v:C->D) b IN group_carrier(FST(M3:D group#(A->D->D)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[GROUP_DIV];
    ALL_TAC] THEN
  ABBREV_TAC
   `f1 = RESTRICTION (group_carrier G)
          (\s:K. @x:B. x IN group_carrier(FST(M1:B group#(A->B->B))) /\
                       (u:B->C) x =
                       group_div (FST(M2:C group#(A->C->C))) (f s)
                                 (group_div (FST M2) (act2 s b) b))` THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (f1:K->B) s IN group_carrier(FST(M1:B group#(A->B->B))) /\
            (u:B->C) (f1 s) =
            group_div (FST(M2:C group#(A->C->C))) (f s)
                      (group_div (FST M2) (act2 s b) b)`
  (LABEL_TAC "f1p") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN EXPAND_TAC "f1" THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "lift" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `f1:K->B` THEN CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "f1" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`s:K`; `t:K`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    USE_THEN "f1p" (MP_TAC o SPEC `s:K`) THEN
    USE_THEN "f1p" (MP_TAC o SPEC `t:K`) THEN
    USE_THEN "f1p" (MP_TAC o SPEC `group_mul G (s:K) t`) THEN
    MLCOEFF_ASM_SIMP_TAC ["f1p"] [GROUP_MUL] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    USE_THEN "f1p" (MP_TAC o SPEC `s:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["f1p"] [] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABELIAN_GROUP_DIV_DIV_CANCEL THEN
    ASM_SIMP_TAC[GROUP_DIV]]);;

(* A group module stays one under restriction of scalars.                    *)
let GROUP_MODULE_RESTRICT_SCALARS = prove
 (`!r s (h:A->C) (G:K group) (M:B group#(C->B->B)) (act:K->B->B).
        ring_homomorphism(r,s) h /\ group_module s G M act
        ==> group_module r G (restrict_scalars h M) act`,
  REWRITE_TAC[group_module; RESTRICT_SCALARS] THEN
  SMT_TAC[MODULE_RESTRICT_SCALARS_GEN;
            MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN]);;

(* If the kernel of a homomorphism f lies in a subgroup h, an element whose  *)
(* image lies in the image of h lies in h.                                   *)
let GROUP_HOMOMORPHISM_KERNEL_IN_SUBGROUP_IMAGE = prove
 (`!G G' (f:A->B) h x.
        group_homomorphism (G,G') f /\ h subgroup_of G /\
        (!y. y IN group_carrier G /\ f y = group_id G' ==> y IN h) /\
        x IN group_carrier G /\ f x IN IMAGE f h
        ==> x IN h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_div G (x:A) z IN h` ASSUME_TAC THENL
   [USE_THEN "ker" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x:A = group_mul G (group_div G x z) z` SUBST1_TAC THENL
   [GROUP_TAC; MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;

(* The principal crossed homomorphisms depend on the action on the module    *)
(* only (the companion of CROSSED_HOMOMORPHISMS_ACTION_EQ).                  *)
let PRINCIPAL_CROSSED_HOMOMORPHISMS_ACTION_EQ = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) act'.
        (!s x. s IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act s x = act' s x)
        ==> principal_crossed_homomorphisms G M act =
            principal_crossed_homomorphisms G M act'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_crossed_homomorphisms] THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[]);;

(* A crossed homomorphism is principal iff it is s |-> s a / a for some a.   *)
let PRINCIPAL_CROSSED_HOMOMORPHISMS_ALT = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) f.
        f IN crossed_homomorphisms G M act
        ==> (f IN principal_crossed_homomorphisms G M act <=>
             ?a. a IN group_carrier(FST M) /\
                 !s. s IN group_carrier G
                     ==> f s = group_div (FST M) (act s a) a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y:K. ~(y IN group_carrier G) ==> (f:K->B) y = ARB`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; group_div] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THENL
   [SIMP_TAC[RESTRICTION];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `y:K` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

(* The values of a crossed homomorphism lie in the module.                   *)
let CROSSED_HOMOMORPHISMS_IN_CARRIER = prove
 (`!G (M:B group#(A->B->B)) (act:K->B->B) f s.
        f IN crossed_homomorphisms G M act /\ s IN group_carrier G
        ==> f s IN group_carrier(FST M)`,
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN MESON_TAC[]);;

(* The composite of a crossed homomorphism with a homomorphism of G-modules. *)
let CROSSED_HOMOMORPHISMS_POSTCOMPOSE = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
    (act':K->C->C) (u:B->C) f.
        group_module r G M act /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        f IN crossed_homomorphisms G M act
        ==> RESTRICTION (group_carrier G) (\s. u (f s)) IN
            crossed_homomorphisms G N act'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  UNDISCH_TAC
   `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
              RESTRICTION_IN_EXTENSIONAL; RESTRICTION] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]);;

(* x / 1 = x.                                                                *)
let GROUP_DIV_RID = prove
 (`!G x:A. x IN group_carrier G ==> group_div G x (group_id G) = x`,
  SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID]);;

(* ========================================================================= *)
(* 2b. The first cohomology module (hcoh_h1_space) through cocycles:         *)
(* every class is hcoh_h1pi of a crossed homomorphism; equality of           *)
(* classes; the projection is linear; the induced map hcoh_h1_map on         *)
(* classes; exactness in the middle.                                         *)
(* ========================================================================= *)

let MLCOEFF_H1_STRUCTURE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act
        ==> module r (hcoh_h1_space G M act) /\
            principal_crossed_homomorphisms G M act subgroup_of
            subgroup_generated
             (FST(product_module (group_carrier G) (\s:K. M)))
             (crossed_homomorphisms G M act) /\
            abelian_group
             (subgroup_generated
               (FST(product_module (group_carrier G) (\s:K. M)))
               (crossed_homomorphisms G M act)) /\
            group_homomorphism
             (subgroup_generated
               (FST(product_module (group_carrier G) (\s:K. M)))
               (crossed_homomorphisms G M act),
              FST(hcoh_h1_space G M act)) (hcoh_h1pi G M act) /\
            (!a f. a IN ring_carrier r /\ f IN crossed_homomorphisms G M act
                   ==> hcoh_h1pi G M act
                        (SND(product_module (group_carrier G) (\s:K. M)) a f) =
                       SND(hcoh_h1_space G M act) a (hcoh_h1pi G M act f)) /\
            IMAGE (hcoh_h1pi G M act) (crossed_homomorphisms G M act) =
            group_carrier(FST(hcoh_h1_space G M act))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HCOH_H1PI_SURJECTIVE) THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN; FST; SND] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[hcoh_h1_space] THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `SND(product_module (group_carrier (G:K group))
            (\s:K. M:B group#(A->B->B)))`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`;
      `SND(product_module (group_carrier (G:K group))
            (\s:K. M:B group#(A->B->B)))`] THEN
    ASM_REWRITE_TAC[]]);;

(* The classes are the hcoh_h1pi f, f a crossed homomorphism.                *)
let MLCOEFF_H1PI_IN = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ f IN crossed_homomorphisms G M act
        ==> hcoh_h1pi G M act f IN group_carrier(FST(hcoh_h1_space G M act))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

let MLCOEFF_H1_CASES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) x.
        group_module r G M act /\
        x IN group_carrier(FST(hcoh_h1_space G M act))
        ==> ?f. f IN crossed_homomorphisms G M act /\
                x = hcoh_h1pi G M act f`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]);;

(* Two crossed homomorphisms have the same class iff they differ by a        *)
(* principal one.                                                            *)
let MLCOEFF_H1PI_EQ = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f f'.
        group_module r G M act /\
        f IN crossed_homomorphisms G M act /\
        f' IN crossed_homomorphisms G M act
        ==> (hcoh_h1pi G M act f = hcoh_h1pi G M act f' <=>
             ?a. a IN group_carrier(FST M) /\
                 !s. s IN group_carrier G
                     ==> group_div (FST M) (f s) (f' s) =
                         group_div (FST M) (act s a) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  REWRITE_TAC[hcoh_h1pi] THEN ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
  REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[group_div; principal_crossed_homomorphisms; IN_IMAGE;
              product_module; PRODUCT_GROUP; FST] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION] THEN
  MESON_TAC[]);;

(* The class of f is the identity iff f is s |-> s a / a.                    *)
let MLCOEFF_H1PI_EQ_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ f IN crossed_homomorphisms G M act
        ==> (hcoh_h1pi G M act f = group_id(FST(hcoh_h1_space G M act)) <=>
             ?a. a IN group_carrier(FST M) /\
                 !s. s IN group_carrier G
                     ==> f s = group_div (FST M) (act s a) a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `f:K->B`] PRINCIPAL_CROSSED_HOMOMORPHISMS_ALT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[hcoh_h1pi; hcoh_h1_space; QUOTIENT_MODULE_ALT; FST] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID; ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN ASM_REWRITE_TAC[]);;

(* The projection is linear, in terms of the pointwise operations.           *)
let MLCOEFF_H1PI_SMUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) a f.
        group_module r G M act /\ a IN ring_carrier r /\
        f IN crossed_homomorphisms G M act
        ==> RESTRICTION (group_carrier G) (\s. SND M a (f s)) IN
            crossed_homomorphisms G M act /\
            hcoh_h1pi G M act
             (RESTRICTION (group_carrier G) (\s. SND M a (f s))) =
            SND(hcoh_h1_space G M act) a (hcoh_h1pi G M act f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G) (\s:K. SND (M:B group#(A->B->B)) a (f s)) =
    SND(product_module (group_carrier G) (\s:K. M)) a f`
  SUBST1_TAC THENL [REWRITE_TAC[product_module; SND]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `product_module (group_carrier (G:K group)) (\s:K. M:B group#(A->B->B))`;
    `crossed_homomorphisms (G:K group) (M:B group#(A->B->B)) (act:K->B->B)`]
   SUBMODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A`; `f:K->B`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[]);;

let MLCOEFF_H1PI_MUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f f'.
        group_module r G M act /\
        f IN crossed_homomorphisms G M act /\
        f' IN crossed_homomorphisms G M act
        ==> RESTRICTION (group_carrier G)
              (\s. group_mul (FST M) (f s) (f' s)) IN
            crossed_homomorphisms G M act /\
            hcoh_h1pi G M act
             (RESTRICTION (group_carrier G)
               (\s. group_mul (FST M) (f s) (f' s))) =
            group_mul (FST(hcoh_h1_space G M act))
                      (hcoh_h1pi G M act f) (hcoh_h1pi G M act f')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G)
      (\s:K. group_mul (FST(M:B group#(A->B->B))) (f s) (f' s)) =
    group_mul
     (subgroup_generated (FST(product_module (group_carrier G) (\s:K. M)))
                         (crossed_homomorphisms G M (act:K->B->B))) f f'`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; product_module; PRODUCT_GROUP;
                FST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The chosen element of the class of f is a crossed homomorphism with the   *)
(* same class (hcoh_h1 and hcoh_h1_map are defined through it).              *)
let MLCOEFF_H1PI_SELECT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) f.
        group_module r G M act /\ f IN crossed_homomorphisms G M act
        ==> (@f'. f' IN hcoh_h1pi G M act f) IN
            crossed_homomorphisms G M act /\
            hcoh_h1pi G M act (@f'. f' IN hcoh_h1pi G M act f) =
            hcoh_h1pi G M act f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  ABBREV_TAC
   `y = @f':K->B. f' IN hcoh_h1pi G (M:B group#(A->B->B)) act f` THEN
  SUBGOAL_THEN `(y:K->B) IN hcoh_h1pi G (M:B group#(A->B->B)) act f`
  MP_TAC THENL
   [EXPAND_TAC "y" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `f:K->B` THEN
    REWRITE_TAC[hcoh_h1pi] THEN MATCH_MP_TAC IN_RIGHT_COSET_SELF THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_h1pi] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`subgroup_generated
        (FST(product_module (group_carrier (G:K group))
              (\s:K. M:B group#(A->B->B))))
        (crossed_homomorphisms G M (act:K->B->B))`;
      `principal_crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
         (act:K->B->B)`;
      `f:K->B`] RIGHT_COSET) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subgroup_generated
      (FST(product_module (group_carrier (G:K group))
            (\s:K. M:B group#(A->B->B))))
      (crossed_homomorphisms G M (act:K->B->B))`;
    `principal_crossed_homomorphisms (G:K group) (M:B group#(A->B->B))
       (act:K->B->B)`;
    `y:K->B`; `f:K->B`] IN_RIGHT_COSET_EQ) THEN
  ASM_REWRITE_TAC[]);;

(* The induced map hcoh_h1_map on the class of a cocycle.                    *)
let MLCOEFF_H1_MAP_H1PI = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
    (act':K->C->C) (u:B->C) f.
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        f IN crossed_homomorphisms G M act
        ==> RESTRICTION (group_carrier G) (\s. u (f s)) IN
            crossed_homomorphisms G N act' /\
            hcoh_h1_map G N act' u (hcoh_h1pi G M act f) =
            hcoh_h1pi G N act' (RESTRICTION (group_carrier G) (\s. u (f s)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f:K->B`] MLCOEFF_H1PI_SELECT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `y = @f':K->B. f' IN hcoh_h1pi G (M:B group#(A->B->B)) act f` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier G) (\s:K. (u:B->C) (f s)) IN
    crossed_homomorphisms G (N:C group#(A->C->C)) act' /\
    RESTRICTION (group_carrier G) (\s:K. u ((y:K->B) s)) IN
    crossed_homomorphisms G N act'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CROSSED_HOMOMORPHISMS_POSTCOMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `M:B group#(A->B->B)`; `act:K->B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hcoh_h1_map] THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier G
         ==> (y:K->B) s IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!s. s IN group_carrier G ==> (f:K->B) s IN group_carrier(FST M))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(y:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
    UNDISCH_TAC
     `(f:K->B) IN crossed_homomorphisms G (M:B group#(A->B->B)) act` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `y:K->B`; `f:K->B`] MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ya"))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
    `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((y:K->B) s))`;
    `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((f:K->B) s))`]
   MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> free_in `act:K->B->B` (concl th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "u5") (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "u7"))))))) THEN
  EXISTS_TAC `(u:B->C) a` THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  TRANS_TAC EQ_TRANS
   `(u:B->C) (group_div (FST(M:B group#(A->B->B))) ((y:K->B) s) (f s))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "u5" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    USE_THEN "ya" (MP_TAC o SPEC `s:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["ya"] [] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* The induced map is a homomorphism of the first cohomology modules.        *)
let MLCOEFF_H1_MAP_HOMOMORPHISM = prove
 (`!r G (M:B group#(A->B->B)) (N:C group#(A->C->C)) (act:K->B->B)
    (act':K->C->C) (u:B->C).
        group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') u
        ==> module_homomorphism r
             (hcoh_h1_space G M act,hcoh_h1_space G N act')
             (hcoh_h1_map G N act' u)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "u3") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "u6")
      (K ALL_TAC))))))) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:(K->B)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `x:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:K->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                   `u:B->C`; `f:K->B`] MLCOEFF_H1_MAP_H1PI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:(K->B)->bool`; `x':(K->B)->bool`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `x:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `x':(K->B)->bool`] MLCOEFF_H1_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':K->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:K->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `f:K->B`; `f':K->B`] MLCOEFF_H1PI_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                   `u:B->C`; `f:K->B`] MLCOEFF_H1_MAP_H1PI) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                   `u:B->C`; `f':K->B`] MLCOEFF_H1_MAP_H1PI) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`; `u:B->C`;
      `RESTRICTION (group_carrier G)
        (\s:K. group_mul (FST(M:B group#(A->B->B))) ((f:K->B) s) (f' s))`]
     MLCOEFF_H1_MAP_H1PI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`;
      `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((f:K->B) s))`;
      `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((f':K->B) s))`]
     MLCOEFF_H1PI_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "u3" MATCH_MP_TAC THEN
    ASM_SMT_TAC[CROSSED_HOMOMORPHISMS_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:(K->B)->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `x:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:K->B`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `a:A`; `f:K->B`] MLCOEFF_H1PI_SMUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                   `u:B->C`; `f:K->B`] MLCOEFF_H1_MAP_H1PI) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
      `N:C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`; `u:B->C`;
      `RESTRICTION (group_carrier G)
        (\s:K. SND (M:B group#(A->B->B)) (a:A) ((f:K->B) s))`]
     MLCOEFF_H1_MAP_H1PI) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `N:C group#(A->C->C)`; `act':K->C->C`; `a:A`;
      `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((f:K->B) s))`]
     MLCOEFF_H1PI_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "u6" MATCH_MP_TAC THEN
    ASM_SMT_TAC[CROSSED_HOMOMORPHISMS_IN_CARRIER]]);;

(* The map induced by a scalar is the scalar on the first cohomology.        *)
let MLCOEFF_H1_MAP_SMUL = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) a x.
        group_module r G M act /\ a IN ring_carrier r /\
        x IN group_carrier(FST(hcoh_h1_space G M act))
        ==> hcoh_h1_map G M act (SND M a) x =
            SND(hcoh_h1_space G M act) a x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `x:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `act:K->B->B`;
                 `SND (M:B group#(A->B->B)) (a:A)`; `f:K->B`]
    MLCOEFF_H1_MAP_H1PI) THEN
  ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_SMUL] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `a:A`; `f:K->B`] MLCOEFF_H1PI_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* Exactness in the middle for classes: u injective with image the kernel of *)
(* v, v onto. A class of M2 that dies in M3 comes from M1.                   *)
let MLCOEFF_H1_EXACT_MIDDLE = prove
 (`!r G (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (act1:K->B->B) (act2:K->C->C) (act3:K->D->D) (u:B->C) (v:C->D) x.
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        (!x y. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M1) /\
               u x = u y ==> x = y) /\
        (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
             ==> ?x. x IN group_carrier(FST M1) /\ u x = y) /\
        (!z. z IN group_carrier(FST M3)
             ==> ?y. y IN group_carrier(FST M2) /\ v y = z) /\
        x IN group_carrier(FST(hcoh_h1_space G M2 act2)) /\
        hcoh_h1_map G M3 act3 v x = group_id(FST(hcoh_h1_space G M3 act3))
        ==> ?y. y IN group_carrier(FST(hcoh_h1_space G M1 act1)) /\
                hcoh_h1_map G M2 act2 u y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uh")
    (CONJUNCTS_THEN2 (LABEL_TAC "vh") (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 (LABEL_TAC "sur")
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `act2:K->C->C`; `x:(K->C)->bool`] MLCOEFF_H1_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->C`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `M3:D group#(A->D->D)`; `act2:K->C->C`; `act3:K->D->D`;
                 `v:C->D`; `f:K->C`] MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`; `act3:K->D->D`;
    `RESTRICTION (group_carrier G) (\s:K. (v:C->D) ((f:K->C) s))`]
   MLCOEFF_H1PI_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b3:D` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "vf3" o SIMP_RULE[RESTRICTION]))) THEN
  USE_THEN "sur" (MP_TAC o SPEC `b3:D`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["sur"] [] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `act1:K->B->B`; `act2:K->C->C`; `act3:K->D->D`;
    `u:B->C`; `v:C->D`; `f:K->C`; `b:C`]
   CROSSED_HOMOMORPHISMS_EXACT_MIDDLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:K->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `hcoh_h1pi G (M1:B group#(A->B->B)) (act1:K->B->B) f1` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `M2:C group#(A->C->C)`; `act1:K->B->B`; `act2:K->C->C`;
                 `u:B->C`; `f1:K->B`] MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
    `f:K->C`; `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((f1:K->B) s))`]
   MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `b:C` THEN ASM_SIMP_TAC[RESTRICTION]);;

(* ========================================================================= *)
(* 3. The Hecke operators (hcoh_h1) on cocycles: congruence of the           *)
(* corestriction sum, the operator on a principal crossed homomorphism       *)
(* (principal, with the norm sum as primitive), naturality on cocycles and   *)
(* of the norm sum; an eigenclass of M1 that dies in M2 has the eigenvalue   *)
(* by which the norm acts on the invariants of M3.                           *)
(* ========================================================================= *)

let MLCOEFF_SHORT_EXACT = prove
 (`!(r:A ring) (M1:B group#(A->B->B)) (M2:C group#(A->C->C))
    (M3:D group#(A->D->D)) (u:B->C) (v:C->D).
     short_exact_module_sequence r (M1,M2,M3) (u,v)
     ==> (!x y. x IN group_carrier(FST M1) /\ y IN group_carrier(FST M1) /\
                u x = u y ==> x = y) /\
         (!z. z IN group_carrier(FST M3)
              ==> ?y. y IN group_carrier(FST M2) /\ v y = z) /\
         (!y. y IN group_carrier(FST M2) /\ v y = group_id(FST M3)
              ==> ?x. x IN group_carrier(FST M1) /\ u x = y) /\
         (!x. x IN group_carrier(FST M1) ==> v(u x) = group_id(FST M3))`,
  REWRITE_TAC[FORALL_PAIR_THM; short_exact_module_sequence;
              module_monomorphism; module_exactness; module_epimorphism;
              group_monomorphism; group_epimorphism; group_image;
              group_kernel; FST] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXTENSION; IN_IMAGE; IN_ELIM_THM]) THEN
  REPEAT CONJ_TAC THEN ASM_SMT_TAC[]);;

(* The conjugation map of a Hecke correspondence lands in the group.         *)
let MLCOEFF_TWIST_MAP_IN = prove
 (`!(G:K group) s1 s2 (c:K->K) t.
        s1 subgroup_of G /\ s2 subgroup_of G /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        t IN s2
        ==> c t IN group_carrier G`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
               FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[subgroup_of; SUBSET]);;

(* The corestriction sum only sees the values on s2.                         *)
let MLCOEFF_COR_FUN_CONG = prove
 (`!(G:K group) s2 (M:B group#(A->B->B)) (act:K->B->B) h h'.
        s2 subgroup_of G /\ (!t. t IN s2 ==> h t = h' t)
        ==> hcoh_cor_fun G s2 M act h = hcoh_cor_fun G s2 M act h'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_cor_fun; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC HCOH_SLIP_IN THEN ASM_REWRITE_TAC[]);;

(* The difference s x / x is a module endomorphism, for every s in G.        *)
let MLCOEFF_DELTA_CLAUSES = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s.
        group_module r G M act /\ s IN group_carrier G
        ==> (!x. x IN group_carrier(FST M)
                 ==> group_div (FST M) (act s x) x IN group_carrier(FST M)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                   ==> group_div (FST M) (act s (group_div (FST M) x y))
                                 (group_div (FST M) x y) =
                       group_div (FST M) (group_div (FST M) (act s x) x)
                                         (group_div (FST M) (act s y) y)) /\
            (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                   ==> group_div (FST M) (act s (SND M a x)) (SND M a x) =
                       SND M a (group_div (FST M) (act s x) x)) /\
            (!x. x IN group_carrier(FST M)
                 ==> (group_div (FST M) (act s x) x = group_id(FST M) <=>
                      act s x = x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `s:K`]
    MODULE_HOMOMORPHISM_GROUP_MODULE_DIFFERENCE) THEN
  ASM_REWRITE_TAC[GSYM group_div] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
  ASM_SMT_TAC[GROUP_MODULE_ACTION]);;

(* The Hecke operator on the principal crossed homomorphism of b is the      *)
(* principal crossed homomorphism of the norm sum of b.                      *)
let MLCOEFF_Z1_PRINCIPAL = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) act tphi f b.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        b IN group_carrier(FST M) /\
        (!s. s IN group_carrier G ==> f s = group_div (FST M) (act s b) b)
        ==> !s. s IN group_carrier G
                ==> hcoh_z1 G s2 c M act tphi f s =
                    group_div (FST M) (act s (hcoh_norm0 G s2 M act tphi b))
                                      (hcoh_norm0 G s2 M act tphi b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tw" o REWRITE_RULE[hcoh_is_twist])
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fb"))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "t5") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN `(tphi:B->B) b IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:K` THEN DISCH_TAC THEN REWRITE_TAC[hcoh_z1] THEN
  SUBGOAL_THEN
   `hcoh_cor_fun G s2 (M:B group#(A->B->B)) (act:K->B->B)
      (\t. (tphi:B->B) (f ((c:K->K) t))) =
    hcoh_cor_fun G s2 M act
      (\t. group_mul (FST M) (act t (tphi b)) (group_inv (FST M) (tphi b)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MLCOEFF_COR_FUN_CONG THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:K->K) t IN group_carrier G` ASSUME_TAC THENL
     [MATCH_MP_TAC MLCOEFF_TWIST_MAP_IN THEN
      MAP_EVERY EXISTS_TAC [`s1:K->bool`; `s2:K->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "fb" (MP_TAC o SPEC `(c:K->K) t`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["fb"] [] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM group_div] THEN
    USE_THEN "t5" (MP_TAC o SPECL [`(act:K->B->B) ((c:K->K) t) b`; `b:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "tw" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `(tphi:B->B) b`]
    HCOH_COR_FUN_COBOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; HCOH_NORM0_APPLY; group_div]);;

(* Naturality of the Hecke operator on cocycles.                             *)
let MLCOEFF_Z1_NATURAL = prove
 (`!r G s1 s2 (c:K->K) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (act':K->C->C) (u:B->C) tphiA tphiB f s.
        group_module r G M act /\ group_module r G N act' /\
        s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        module_homomorphism r (M,M) tphiA /\
        (!a. a IN group_carrier(FST M) ==> u(tphiA a) = tphiB(u a)) /\
        f IN crossed_homomorphisms G M act /\ s IN group_carrier G
        ==> u(hcoh_z1 G s2 c M act tphiA f s) =
            hcoh_z1 G s2 c N act' tphiB
              (RESTRICTION (group_carrier G) (\t. u (f t))) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "u7"))))))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST M)
        ==> (tphiA:B->B) x IN group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "ta1") THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> group_inv G (hcoh_rep q) IN group_carrier G /\
            (c:K->K) (hcoh_slip G s2 q s) IN group_carrier G /\
            (tphiA:B->B) (f (c (hcoh_slip G s2 q s))) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`; `s:K`]
      HCOH_SLIP_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    SUBGOAL_THEN `(c:K->K) (hcoh_slip G s2 q s) IN group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MLCOEFF_TWIST_MAP_IN THEN
      MAP_EVERY EXISTS_TAC [`s1:K->bool`; `s2:K->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "ta1" MATCH_MP_TAC THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `act:K->B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HCOH_Z1_APPLY] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`; `u:B->C`;
    `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
    `\q:K->bool. (act:K->B->B) (group_inv G (hcoh_rep q))
                   ((tphiA:B->B) (f ((c:K->K) (hcoh_slip G s2 q s))))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP; group_module_homomorphism;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "mem" (MP_TAC o SPEC `q:K->bool`) THEN
  MLCOEFF_ASM_REWRITE_TAC ["mem"] [] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `(f:K->B) ((c:K->K) (hcoh_slip G s2 q s)) IN
    group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `act:K->B->B`] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* Naturality of the norm sum.                                               *)
let MLCOEFF_NORM0_NATURAL = prove
 (`!r G s2 (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (act':K->C->C) (u:B->C) tphiA tphiB b.
        group_module r G M act /\ group_module r G N act' /\
        s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        module_homomorphism r (M,M) tphiA /\
        (!a. a IN group_carrier(FST M) ==> u(tphiA a) = tphiB(u a)) /\
        b IN group_carrier(FST M)
        ==> u(hcoh_norm0 G s2 M act tphiA b) =
            hcoh_norm0 G s2 N act' tphiB (u b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (LABEL_TAC "u7"))))))) THEN
  SUBGOAL_THEN
   `(tphiA:B->B) b IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `M:B group#(A->B->B)`;
                   `tphiA:B->B`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> group_inv G (hcoh_rep q:K) IN group_carrier G`
  (LABEL_TAC "mem") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `s2:K->bool`; `q:K->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`] GROUP_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[HCOH_NORM0_APPLY] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`; `u:B->C`;
    `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
    `\q:K->bool. (act:K->B->B) (group_inv G (hcoh_rep q)) ((tphiA:B->B) b)`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[GROUP_MODULE_IMP_ABELIAN_GROUP; group_module_homomorphism;
                  MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

(* For a short exact sequence M1 -> M2 -> M3 of G-modules over a field and   *)
(* one Hecke datum with compatible twists: if the norm sum acts on the       *)
(* invariants of M3 as the scalar ce, a class of M1 that dies in M2 and is   *)
(* an eigenvector of the Hecke operator with eigenvalue lam <> ce is zero.   *)
(* (On cocycles: u o f = d(b), z1 f / lam f = d(a); then                     *)
(* w = norm(b) / lam b / u a is invariant with v w = (ce - lam) v b, so      *)
(* (ce - lam) b / w = u a'' and (ce - lam) f = d(a'').)                      *)
let MLCOEFF_H1_EIGEN_KERNEL = prove
 (`!(r:A ring) (G:K group) s1 s2 (c:K->K)
    (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
    (act1:K->B->B) (act2:K->C->C) (act3:K->D->D) (u:B->C) (v:C->D)
    tphi1 tphi2 tphi3 ce lam x.
        field r /\
        group_module r G M1 act1 /\ group_module r G M2 act2 /\
        group_module r G M3 act3 /\
        s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        group_module_homomorphism r G (M1,M2) (act1,act2) u /\
        group_module_homomorphism r G (M2,M3) (act2,act3) v /\
        short_exact_module_sequence r (M1,M2,M3) (u,v) /\
        module_homomorphism r (M1,M1) tphi1 /\
        hcoh_is_twist s2 c M1 act1 tphi1 /\
        module_homomorphism r (M2,M2) tphi2 /\
        hcoh_is_twist s2 c M2 act2 tphi2 /\
        (!a. a IN group_carrier(FST M1) ==> u(tphi1 a) = tphi2(u a)) /\
        (!b. b IN group_carrier(FST M2) ==> v(tphi2 b) = tphi3(v b)) /\
        ce IN ring_carrier r /\ lam IN ring_carrier r /\ ~(lam = ce) /\
        (!z. z IN group_invariants G M3 act3
             ==> hcoh_norm0 G s2 M3 act3 tphi3 z = SND M3 ce z) /\
        x IN group_carrier(FST(hcoh_h1_space G M1 act1)) /\
        hcoh_h1 G s2 c M1 act1 tphi1 x =
        SND(hcoh_h1_space G M1 act1) lam x /\
        hcoh_h1_map G M2 act2 u x = group_id(FST(hcoh_h1_space G M2 act2))
        ==> x = group_id(FST(hcoh_h1_space G M1 act1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "ninv" o check (fun th ->
    can (find_term (fun t ->
      is_const t && fst(dest_const t) = "hcoh_norm0")) (concl th))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MLCOEFF_SHORT_EXACT) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (LABEL_TAC "vu")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `M2:C group#(A->C->C)`; `act1:K->B->B`; `act2:K->C->C`;
                 `u:B->C`] GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "u5") (CONJUNCTS_THEN2 (LABEL_TAC "u6")
      (LABEL_TAC "u7"))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                 `M3:D group#(A->D->D)`; `act2:K->C->C`; `act3:K->D->D`;
                 `v:C->D`] GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "v5") (CONJUNCTS_THEN2 (LABEL_TAC "v6")
      (LABEL_TAC "v7"))))))) THEN
  SUBGOAL_THEN
   `module r (M1:B group#(A->B->B)) /\ module r (M2:C group#(A->C->C)) /\
    module r (M3:D group#(A->D->D)) /\
    abelian_group(FST M2) /\ abelian_group(FST M3) /\
    (!s y. s IN group_carrier G /\ y IN group_carrier(FST M1)
           ==> (act1:K->B->B) s y IN group_carrier(FST M1)) /\
    (!s y. s IN group_carrier G /\ y IN group_carrier(FST M2)
           ==> (act2:K->C->C) s y IN group_carrier(FST M2)) /\
    (!s y. s IN group_carrier G /\ y IN group_carrier(FST M3)
           ==> (act3:K->D->D) s y IN group_carrier(FST M3))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                   `act1:K->B->B`] GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`] GROUP_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M3:D group#(A->D->D)`;
                   `act3:K->D->D`] GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP_GEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `x:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (f:K->B) s IN group_carrier(FST(M1:B group#(A->B->B)))`
  (LABEL_TAC "fc") THENL
   [ASM_SMT_TAC[CROSSED_HOMOMORPHISMS_IN_CARRIER]; ALL_TAC] THEN
  UNDISCH_TAC
   `hcoh_h1_map G (M2:C group#(A->C->C)) (act2:K->C->C) (u:B->C)
      (hcoh_h1pi G (M1:B group#(A->B->B)) (act1:K->B->B) f) =
    group_id(FST(hcoh_h1_space G M2 act2))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `M2:C group#(A->C->C)`; `act1:K->B->B`; `act2:K->C->C`;
                 `u:B->C`; `f:K->B`] MLCOEFF_H1_MAP_H1PI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`; `act2:K->C->C`;
    `RESTRICTION (group_carrier G) (\s:K. (u:B->C) ((f:K->B) s))`]
   MLCOEFF_H1PI_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> LABEL_TAC "ubr" th THEN
              LABEL_TAC "ub" (SIMP_RULE[RESTRICTION] th)))) THEN
  UNDISCH_TAC
   `hcoh_h1 G s2 (c:K->K) (M1:B group#(A->B->B)) (act1:K->B->B) tphi1
      (hcoh_h1pi G M1 act1 f) =
    SND(hcoh_h1_space G M1 act1) lam (hcoh_h1pi G M1 act1 f)` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `tphi1:B->B`; `f:K->B`] HCOH_H1_H1PI) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `lam:A`; `f:K->B`] MLCOEFF_H1PI_SMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`;
                 `c:K->K`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
                 `tphi1:B->B`; `f:K->B`]
    HCOH_Z1_IN_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
    `hcoh_z1 G s2 (c:K->K) (M1:B group#(A->B->B)) (act1:K->B->B) tphi1 f`;
    `RESTRICTION (group_carrier G)
      (\s:K. SND (M1:B group#(A->B->B)) (lam:A) ((f:K->B) s))`]
   MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "za" o SIMP_RULE[RESTRICTION]))) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> hcoh_z1 G s2 (c:K->K) (M1:B group#(A->B->B)) (act1:K->B->B)
              tphi1 f s IN group_carrier(FST M1)`
  (LABEL_TAC "zc") THENL
   [ASM_SMT_TAC[CROSSED_HOMOMORPHISMS_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hcoh_norm0 G s2 (M2:C group#(A->C->C)) (act2:K->C->C) tphi2 (b:C) IN
    group_carrier(FST M2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `s2:K->bool`;
                   `M2:C group#(A->C->C)`; `act2:K->C->C`; `tphi2:C->C`]
      MODULE_HOMOMORPHISM_HCOH_NORM0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:C->D) b IN group_invariants G (M3:D group#(A->D->D)) (act3:K->D->D)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`FST(M3:D group#(A->D->D))`;
                   `(act3:K->D->D) s ((v:C->D) b)`; `(v:C->D) b`]
      GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ub" (MP_TAC o SPEC `s:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["ub"] [] THEN
    DISCH_THEN(MP_TAC o AP_TERM `v:C->D`) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:C->D) (hcoh_norm0 G s2 (M2:C group#(A->C->C)) (act2:K->C->C) tphi2 b) =
    SND (M3:D group#(A->D->D)) ce (v b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `s2:K->bool`; `M2:C group#(A->C->C)`;
      `M3:D group#(A->D->D)`; `act2:K->C->C`; `act3:K->D->D`; `v:C->D`;
      `tphi2:C->C`; `tphi3:D->D`; `b:C`] MLCOEFF_NORM0_NATURAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ninv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `nb = hcoh_norm0 G s2 (M2:C group#(A->C->C)) (act2:K->C->C) tphi2
           (b:C)` THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (u:B->C) (hcoh_z1 G s2 (c:K->K) (M1:B group#(A->B->B))
                       (act1:K->B->B) tphi1 f s) =
            group_div (FST(M2:C group#(A->C->C))) (act2 s nb) nb`
  (LABEL_TAC "unb") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
      `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`; `act1:K->B->B`;
      `act2:K->C->C`; `u:B->C`; `tphi1:B->B`; `tphi2:C->C`; `f:K->B`; `s:K`]
     MLCOEFF_Z1_NATURAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
      `M2:C group#(A->C->C)`; `act2:K->C->C`; `tphi2:C->C`;
      `RESTRICTION (group_carrier G) (\t:K. (u:B->C) ((f:K->B) t))`; `b:C`]
     MLCOEFF_Z1_PRINCIPAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:B->C) a IN group_carrier(FST(M2:C group#(A->C->C))) /\
    SND M2 (lam:A) (b:C) IN group_carrier(FST M2) /\
    group_div (FST M2) nb (SND M2 lam b) IN group_carrier(FST M2) /\
    group_div (FST M2) (group_div (FST M2) nb (SND M2 lam b)) (u a) IN
    group_carrier(FST M2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `SND (M2:C group#(A->C->C)) (lam:A) (b:C) IN group_carrier(FST M2)`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> (act2:K->C->C) s
              (group_div (FST(M2:C group#(A->C->C)))
                (group_div (FST M2) nb (SND M2 (lam:A) (b:C))) ((u:B->C) a)) =
            group_div (FST M2) (group_div (FST M2) nb (SND M2 lam b)) (u a)`
  (LABEL_TAC "winv") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`; `s:K`] MLCOEFF_DELTA_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (CONJUNCTS_THEN2
     (LABEL_TAC "d2") (CONJUNCTS_THEN2 (LABEL_TAC "d3") (LABEL_TAC "d4"))))
    THEN
    SUBGOAL_THEN
     `(f:K->B) s IN group_carrier(FST(M1:B group#(A->B->B))) /\
      hcoh_z1 G s2 (c:K->K) M1 (act1:K->B->B) tphi1 f s IN
      group_carrier(FST M1) /\
      SND M1 (lam:A) (f s) IN group_carrier(FST M1) /\
      act1 s (a:B) IN group_carrier(FST M1)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(f:K->B) s IN group_carrier(FST(M1:B group#(A->B->B)))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[MODULE_SMUL_GEN];
      ALL_TAC] THEN
    USE_THEN "za" (MP_TAC o SPEC `s:K`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["za"] [] THEN
    DISCH_THEN(MP_TAC o AP_TERM `u:B->C`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "e1") THEN
    SUBGOAL_THEN
     `group_div (FST(M2:C group#(A->C->C)))
        ((act2:K->C->C) s (group_div (FST M2) nb (SND M2 (lam:A) (b:C))))
        (group_div (FST M2) nb (SND M2 lam b)) =
      group_div (FST M2) (group_div (FST M2) (act2 s nb) nb)
                (SND M2 lam (group_div (FST M2) (act2 s b) b))`
    (LABEL_TAC "e2") THENL
     [USE_THEN "d2" (MP_TAC o SPECL
       [`nb:C`; `SND (M2:C group#(A->C->C)) (lam:A) (b:C)`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN USE_THEN "d3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "d4" (MP_TAC o SPEC
     `group_div (FST(M2:C group#(A->C->C)))
        (group_div (FST M2) nb (SND M2 (lam:A) (b:C))) ((u:B->C) a)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "d2" (MP_TAC o SPECL
     [`group_div (FST(M2:C group#(A->C->C))) nb (SND M2 (lam:A) (b:C))`;
      `(u:B->C) a`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "e2" SUBST1_TAC THEN USE_THEN "e1" SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN USE_THEN "d1" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (M3:D group#(A->D->D)) (ce:A) ((v:C->D) b) IN
    group_carrier(FST M3) /\
    SND M3 (lam:A) (v b) IN group_carrier(FST M3) /\
    v b IN group_carrier(FST M3)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(v:C->D) b IN group_carrier(FST(M3:D group#(A->D->D)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[MODULE_SMUL_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(v:C->D)
     (group_div (FST(M2:C group#(A->C->C)))
       (group_div (FST M2) nb (SND M2 (lam:A) (b:C))) ((u:B->C) a)) =
    SND (M3:D group#(A->D->D)) (ring_sub r ce lam) (v b)`
  (LABEL_TAC "vw") THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(M3:D group#(A->D->D))`;
                   `SND(M3:D group#(A->D->D))`] MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; GROUP_DIV; GROUP_DIV_RID]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ce:A) lam IN ring_carrier r /\
    ring_unit r (ring_sub r ce lam)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `d = ring_sub r (ce:A) lam` THEN
  SUBGOAL_THEN
   `SND (M2:C group#(A->C->C)) (d:A) (b:C) IN group_carrier(FST M2) /\
    SND (M3:D group#(A->D->D)) d ((v:C->D) b) IN group_carrier(FST M3)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?a2. a2 IN group_carrier(FST(M1:B group#(A->B->B))) /\
         (u:B->C) a2 =
         group_div (FST(M2:C group#(A->C->C))) (SND M2 (d:A) (b:C))
           (group_div (FST M2) (group_div (FST M2) nb (SND M2 (lam:A) b))
                      (u (a:B)))`
  (X_CHOOSE_THEN `a2:B` STRIP_ASSUME_TAC) THENL
   [USE_THEN "ker" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
    USE_THEN "v5" (MP_TAC o SPECL
     [`SND (M2:C group#(A->C->C)) (d:A) (b:C)`;
      `group_div (FST(M2:C group#(A->C->C)))
        (group_div (FST M2) nb (SND M2 (lam:A) (b:C))) ((u:B->C) a)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "vw" SUBST1_TAC THEN
    USE_THEN "v6" (MP_TAC o SPECL [`d:A`; `b:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier G
        ==> SND (M1:B group#(A->B->B)) (d:A) ((f:K->B) s) =
            group_div (FST M1) (act1 s a2) a2`
  (LABEL_TAC "df") THENL
   [X_GEN_TAC `s:K` THEN DISCH_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M2:C group#(A->C->C)`;
                   `act2:K->C->C`; `s:K`] MLCOEFF_DELTA_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d1") (CONJUNCTS_THEN2
     (LABEL_TAC "d2") (CONJUNCTS_THEN2 (LABEL_TAC "d3") (LABEL_TAC "d4"))))
    THEN
    SUBGOAL_THEN
     `(f:K->B) s IN group_carrier(FST(M1:B group#(A->B->B))) /\
      (act1:K->B->B) s a2 IN group_carrier(FST M1)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (M1:B group#(A->B->B)) (d:A) ((f:K->B) s) IN group_carrier(FST M1)`
    ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL_GEN]; ALL_TAC] THEN
    USE_THEN "d3" (MP_TAC o SPECL [`d:A`; `b:C`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "d3s" o SYM)] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "u6" (MP_TAC o SPECL [`d:A`; `(f:K->B) s`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ub" (MP_TAC o SPEC `s:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "d3s" SUBST1_TAC THEN
    USE_THEN "u5" (MP_TAC o SPECL [`(act1:K->B->B) s a2`; `a2:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "u7" (MP_TAC o SPECL [`s:K`; `a2:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `(u:B->C) a2`)) THEN
    USE_THEN "d2" (MP_TAC o SPECL
     [`SND (M2:C group#(A->C->C)) (d:A) (b:C)`;
      `group_div (FST(M2:C group#(A->C->C)))
        (group_div (FST M2) nb (SND M2 (lam:A) (b:C))) ((u:B->C) a)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "winv" (MP_TAC o SPEC `s:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `group_div (FST(M2:C group#(A->C->C)))
        (group_div (FST M2) (group_div (FST M2) nb (SND M2 (lam:A) (b:C)))
                   ((u:B->C) a))
        (group_div (FST M2) (group_div (FST M2) nb (SND M2 lam b)) (u a)) =
      group_id(FST M2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_DIV_RID THEN
    USE_THEN "d1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `module r (hcoh_h1_space G (M1:B group#(A->B->B))
                            (act1:K->B->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[MLCOEFF_H1_STRUCTURE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`;
                 `act1:K->B->B`; `d:A`; `f:K->B`] MLCOEFF_H1PI_SMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `M1:B group#(A->B->B)`; `act1:K->B->B`;
    `RESTRICTION (group_carrier G)
      (\s:K. SND (M1:B group#(A->B->B)) (d:A) ((f:K->B) s))`]
   MLCOEFF_H1PI_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `a2:B` THEN ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `hcoh_h1_space G (M1:B group#(A->B->B)) (act1:K->B->B)`;
    `d:A`; `hcoh_h1pi G (M1:B group#(A->B->B)) (act1:K->B->B) f`]
   MODULE_SMUL_UNIT_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* 4. The level group Gamma_H(N) acting through the reduction mod m: the     *)
(* module structure, the data of the Hecke operator T_l (subgroup, cosets,   *)
(* conjugation, twist by the diagonal element), the index l + 1, the         *)
(* commutation of the T_l, finite generation of H^1.                         *)
(* ========================================================================= *)

let MLCOEFF_GAMMA_H_CARRIER = prove
 (`!N (H:int->bool).
        H subgroup_of unit_group(integer_mod_ring N)
        ==> group_carrier
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H)) =
            cohcarrier_gamma_h N H`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
  MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN ASM_REWRITE_TAC[]);;

(* Reduction mod m is a homomorphism from any subgroup of SL2(Z) to          *)
(* GL2(Z/m) (the local lemma gc317_redhom of cohshapirohecke.ml).            *)
let MLCOEFF_RED_HOMOMORPHISM = prove
 (`!m (s:int^2^2->bool).
        group_homomorphism
         (subgroup_generated (special_linear_group integer_ring) s,
          general_linear_group(integer_mod_ring m))
         (ring_matrix_map (ring_of_int (integer_mod_ring m)):
          int^2^2->int^2^2)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
  MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
   [`integer_ring`; `integer_mod_ring m`; `ring_of_int (integer_mod_ring m)`]
    GROUP_HOMOMORPHISM_SPECIAL_LINEAR_GROUP)) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
   [special_linear_group] THEN
  SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN]);;

let MLCOEFF_RED_IN_GL = prove
 (`!m (x:int^2^2).
        x IN group_carrier(special_linear_group integer_ring)
        ==> ring_matrix_map (ring_of_int (integer_mod_ring m)) x IN
            group_carrier(general_linear_group(integer_mod_ring m))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`m:num`;
    `group_carrier(special_linear_group integer_ring):int^2^2->bool`]
    MLCOEFF_RED_HOMOMORPHISM) THEN
  REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER; group_homomorphism;
              SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* The module structure of a coefficient module over the level group.        *)
let MLCOEFF_GROUP_MODULE = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B).
        ml_coeff_module r m vm rho
        ==> group_module r
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             vm (ml_red_act m rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_coeff_module; ml_red_act] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `general_linear_group(integer_mod_ring m):(int^2^2)group`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m)):int^2^2->int^2^2`]
   GROUP_MODULE_PULLBACK) THEN
  ASM_REWRITE_TAC[MLCOEFF_RED_HOMOMORPHISM]);;

let MLCOEFF_GROUP_MODULE_HOMOMORPHISM = prove
 (`!(r:A ring) N (H:int->bool) m (v1:B group#(A->B->B))
    (v2:C group#(A->C->C)) (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) u.
        group_module_homomorphism r (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u
        ==> group_module_homomorphism r
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (v1,v2) (ml_red_act m rho1,ml_red_act m rho2) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_red_act] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `general_linear_group(integer_mod_ring m):(int^2^2)group`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`; `rho1:int^2^2->B->B`;
    `rho2:int^2^2->C->C`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m)):int^2^2->int^2^2`;
    `u:B->C`] GROUP_MODULE_HOMOMORPHISM_PULLBACK) THEN
  ASM_REWRITE_TAC[MLCOEFF_RED_HOMOMORPHISM]);;

(* The data of the Hecke correspondence at l, in the form in which the       *)
(* tree's theorems take them (with s1 the whole group).                      *)
let MLCOEFF_HECKE_SETUP = prove
 (`!N (H:int->bool) l.
        H subgroup_of unit_group(integer_mod_ring N) /\ ~(l = 0)
        ==> group_carrier
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H)) subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H) /\
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H) /\
            FINITE
             {right_coset
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) x |
              x |
              x IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h N H))} /\
            group_homomorphism
             (subgroup_generated
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l),
              subgroup_generated
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (group_carrier
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))))
             (hcoh_c_top l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP COHCARRIER_GAMMA_H_SUBGROUP) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               COHCARRIER_GAMMA_H_UPPER_RIGHT_COSETS_FINITE] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET; SUBSET_REFL] THEN
  SUBGOAL_THEN `hcoh_c_top l = cohcarrier_conj_upper l` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; hcoh_c_top]; ALL_TAC] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_HOMOMORPHISM]);;

(* The diagonal element diag(l,1) mod m.                                     *)
let MLCOEFF_DIAG_ELEM = prove
 (`!m l. ring_matrix_map (ring_of_int (integer_mod_ring m))
           (ring_mat2 (&l) (&0) (&0) (&1)) =
         cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)`,
  REWRITE_TAC[cuspidal_diag_elem; RING_MATRIX_MAP_MAT2; RING_OF_INT_OF_NUM;
              RING_OF_INT_0; RING_OF_INT_1]);;

let MLCOEFF_DIAG_ELEM_IN_GL = prove
 (`!m l. coprime(l,m)
         ==> cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l) IN
             group_carrier(general_linear_group (integer_mod_ring m))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cuspidal_diag_elem; IN_GENERAL_LINEAR_GROUP_MAT2; RING_OF_NUM;
              RING_0; RING_1] THEN
  SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_SUB_RZERO; RING_OF_NUM;
           RING_0; RING_1] THEN
  REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_NUM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_COPRIME_LREM; GSYM num_coprime] THEN
  ASM_REWRITE_TAC[]);;

let MLCOEFF_DIAG_ELEM_ONE = prove
 (`!m l. (l == 1) (mod m)
         ==> cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l) =
             group_id(general_linear_group (integer_mod_ring m))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[cuspidal_diag_elem; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2;
              RING_MAT2_EQ] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ; INTEGER_MOD_RING_CHAR] THEN
  ASM_REWRITE_TAC[]);;

(* diag(l,1) * conj_upper l s = s * diag(l,1) as integer matrices.           *)
let MLCOEFF_INT_MATRIX_MUL_MAT2 = prove
 (`!a b c d a' b' c' d':int.
        ring_matrix_mul integer_ring (ring_mat2 a b c d)
                                     (ring_mat2 a' b' c' d') =
        ring_mat2 (a * a' + b * c') (a * b' + b * d')
                  (c * a' + d * c') (c * b' + d * d')`,
  REWRITE_TAC[GSYM(el 3 (CONJUNCTS SPECIAL_LINEAR_GROUP));
              SPECIAL_LINEAR_GROUP_INTEGER_MAT2]);;

let MLCOEFF_DIAG_CONJ_UPPER = prove
 (`!l s. ~(l = 0) /\ s IN cohcarrier_gamma0_upper l
         ==> ring_matrix_mul integer_ring (ring_mat2 (&l) (&0) (&0) (&1))
                                          (cohcarrier_conj_upper l s) =
             ring_matrix_mul integer_ring s (ring_mat2 (&l) (&0) (&0) (&1))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
  REWRITE_TAC[IN_COHCARRIER_GAMMA0_UPPER_MAT2; COHCARRIER_CONJ_UPPER_MAT2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `beta:int` SUBST_ALL_TAC o
    REWRITE_RULE[int_divides] o
    check (fun th -> concl th = `(&l:int) divides b`)) THEN
  ASM_SIMP_TAC[INT_DIV_MUL; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[MLCOEFF_INT_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
  CONV_TAC INT_RING);;

(* The action of diag(l,1) mod m is a twist for the conjugation at l.        *)
let MLCOEFF_TWIST = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) l.
        ml_coeff_module r m vm rho /\ ~(l = 0) /\ coprime(l,m)
        ==> module_homomorphism r (vm,vm)
             (rho (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)))
            /\
            hcoh_is_twist
             (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
             (hcoh_c_top l) vm (ml_red_act m rho)
             (rho (cuspidal_diag_elem m
                    (ring_of_num (integer_mod_ring m) l)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_coeff_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "amul"
    (el 3 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
  MP_TAC(SPECL [`m:num`; `l:num`] MLCOEFF_DIAG_ELEM_IN_GL) THEN
  MP_TAC(SPECL [`m:num`; `l:num`] MLCOEFF_DIAG_ELEM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `dl = cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)` THEN
  DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `group_module (r:A ring) (general_linear_group (integer_mod_ring m))
        (vm:B group#(A->B->B)) (rho:int^2^2->B->B)` THEN
    REWRITE_TAC[group_module] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hcoh_is_twist; ml_red_act; hcoh_c_top; IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `a:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring) /\
    cohcarrier_conj_upper l s IN
    group_carrier(special_linear_group integer_ring)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `H:int->bool`; `l:num`; `s:int^2^2`]
      COHCARRIER_CONJ_UPPER_IN_GAMMA_H) THEN
    UNDISCH_TAC `(s:int^2^2) IN cohcarrier_gamma0_upper l` THEN
    ASM_REWRITE_TAC[cohcarrier_gamma0_upper; cohcarrier_gamma_h;
                    congruence_subgroup_0; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m))
      (cohcarrier_conj_upper l s) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MLCOEFF_RED_IN_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group (integer_mod_ring m)) dl
      (ring_matrix_map (ring_of_int (integer_mod_ring m))
        (cohcarrier_conj_upper l s)) =
    group_mul (general_linear_group (integer_mod_ring m))
      (ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2)) dl`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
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
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MLCOEFF_DIAG_CONJ_UPPER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(rho:int^2^2->B->B)
     (group_mul (general_linear_group (integer_mod_ring m)) dl
       (ring_matrix_map (ring_of_int (integer_mod_ring m))
         (cohcarrier_conj_upper l s))) a` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The Hecke operator of ml_aut_defs.ml in the form of the commutation       *)
(* theorem HCOH_H1_C_TOP_COMMUTE (twist = the action of the integer matrix). *)
let MLCOEFF_HECKE_COEFF_ALT = prove
 (`!N (H:int->bool) m (vm:B group#(A->B->B)) (rho:int^2^2->B->B) l.
        ml_hecke_coeff N H m vm rho l =
        hcoh_h1
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
         (hcoh_c_top l) vm (ml_red_act m rho)
         (ml_red_act m rho (ring_mat2 (&l) (&0) (&0) (&1)))`,
  REWRITE_TAC[ml_hecke_coeff] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ml_red_act; MLCOEFF_DIAG_ELEM]);;

(* The index of Gamma_H(N) INTER Gamma^0(l) in Gamma_H(N), by right cosets.  *)
let MLCOEFF_INDEX_UPPER_PRIME = prove
 (`!N (H:int->bool) l.
        H subgroup_of unit_group(integer_mod_ring N) /\
        prime l /\ ~(l divides N)
        ==> CARD
             {right_coset
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) x |
              x |
              x IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h N H))} = l + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`; `l:num`]
    COHCARRIER_INDEX_GAMMA_H_UPPER_PRIME) THEN
  MP_TAC(SPECL [`N:num`; `H:int->bool`; `l:num`]
    COHCARRIER_GAMMA_H_UPPER_COSETS_FINITE) THEN
  MP_TAC(GEN `n:num` (ISPECL
   [`subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N (H:int->bool))`;
    `cohcarrier_gamma_h N (H:int->bool) INTER cohcarrier_gamma0_upper l`]
   HAS_SIZE_LEFT_RIGHT_COSETS)) THEN
  ASM_SIMP_TAC[COHCARRIER_GAMMA_H_UPPER_SUBGROUP_OF;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               COHCARRIER_GAMMA_H_SUBGROUP] THEN
  REWRITE_TAC[HAS_SIZE] THEN MESON_TAC[]);;

let MLCOEFF_RED_ACT_DIAG = prove
 (`!m (rho:int^2^2->B->B) l.
        ml_red_act m rho (ring_mat2 (&l) (&0) (&0) (&1)) =
        rho (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))`,
  REWRITE_TAC[ml_red_act; MLCOEFF_DIAG_ELEM]);;

(* The Hecke operators T_l, T_l' (l, l' primes not dividing N m) commute on  *)
(* H^1 with coefficients: HCOH_H1_C_TOP_COMMUTE for the monoid of the        *)
(* integer matrices that are invertible mod m.                               *)
let MLCOEFF_HECKE_COMMUTE = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) l l' x.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module r m vm rho /\
        prime l /\ ~(l divides N) /\ coprime(l,m) /\
        prime l' /\ ~(l' divides N) /\ coprime(l',m) /\
        x IN group_carrier(FST(ml_h1_coeff N H m vm rho))
        ==> ml_hecke_coeff N H m vm rho l (ml_hecke_coeff N H m vm rho l' x) =
            ml_hecke_coeff N H m vm rho l' (ml_hecke_coeff N H m vm rho l x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MLCOEFF_HECKE_COEFF_ALT; ml_h1_coeff] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(l' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ml_coeff_module]) THEN
  FIRST_ASSUM((fun th -> LABEL_TAC "aid"
    (el 2 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) o
    check (fun th -> rand(concl th) = `rho:int^2^2->B->B`)) THEN
  FIRST_ASSUM((fun th -> LABEL_TAC "amul"
    (el 3 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) o
    check (fun th -> rand(concl th) = `rho:int^2^2->B->B`)) THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (ring_matrix_1 integer_ring:int^2^2) =
    group_id(general_linear_group (integer_mod_ring m)) /\
    (!a b:int^2^2.
       ring_matrix_map (ring_of_int (integer_mod_ring m))
         (ring_matrix_mul integer_ring a b) =
       group_mul (general_linear_group (integer_mod_ring m))
         (ring_matrix_map (ring_of_int (integer_mod_ring m)) a)
         (ring_matrix_map (ring_of_int (integer_mod_ring m)) b))`
  (CONJUNCTS_THEN2 (LABEL_TAC "r1") (LABEL_TAC "r2")) THENL
   [CONJ_TAC THENL
     [MP_TAC(INST_TYPE [`:2`,`:N`] (ISPECL
       [`integer_ring`; `integer_mod_ring m`;
        `ring_of_int (integer_mod_ring m)`] RING_MATRIX_MAP_1)) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  GENERAL_LINEAR_GROUP];
      REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
      REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; ring_matrix;
                  INTEGER_RING; IN_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (ring_matrix_1 integer_ring:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    (!a b:int^2^2.
       ring_matrix_map (ring_of_int (integer_mod_ring m)) a IN
       group_carrier(general_linear_group (integer_mod_ring m)) /\
       ring_matrix_map (ring_of_int (integer_mod_ring m)) b IN
       group_carrier(general_linear_group (integer_mod_ring m))
       ==> ring_matrix_map (ring_of_int (integer_mod_ring m))
             (ring_matrix_mul integer_ring a b) IN
           group_carrier(general_linear_group (integer_mod_ring m))) /\
    (!y:int^2^2.
       y IN congruence_subgroup_0 N
       ==> ring_matrix_map (ring_of_int (integer_mod_ring m)) y IN
           group_carrier(general_linear_group (integer_mod_ring m)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ID; GROUP_MUL] THEN
    REWRITE_TAC[congruence_subgroup_0; IN_ELIM_THM] THEN
    SIMP_TAC[MLCOEFF_RED_IN_GL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a:int^2^2.
       ring_matrix_map (ring_of_int (integer_mod_ring m)) a IN
       group_carrier(general_linear_group (integer_mod_ring m))
       ==> module_homomorphism r (vm,vm)
             (ml_red_act m (rho:int^2^2->B->B) a)) /\
    (!y. y IN group_carrier(FST(vm:B group#(A->B->B)))
         ==> ml_red_act m rho (ring_matrix_1 integer_ring) y = y) /\
    (!a b y.
       ring_matrix_map (ring_of_int (integer_mod_ring m)) a IN
       group_carrier(general_linear_group (integer_mod_ring m)) /\
       ring_matrix_map (ring_of_int (integer_mod_ring m)) b IN
       group_carrier(general_linear_group (integer_mod_ring m)) /\
       y IN group_carrier(FST vm)
       ==> ml_red_act m rho (ring_matrix_mul integer_ring a b) y =
           ml_red_act m rho a (ml_red_act m rho b y))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ml_red_act] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `group_module (r:A ring) (general_linear_group (integer_mod_ring m))
          (vm:B group#(A->B->B)) (rho:int^2^2->B->B)` THEN
      REWRITE_TAC[group_module] THEN SIMP_TAC[];
      USE_THEN "r1" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "aid" MATCH_ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "r2" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "amul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (ring_mat2 (&l) (&0) (&0) (&1)) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m))
      (ring_mat2 (&l') (&0) (&0) (&1)) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MLCOEFF_DIAG_ELEM; MLCOEFF_DIAG_ELEM_IN_GL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hcoh_is_twist (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
      (hcoh_c_top l) (vm:B group#(A->B->B))
      (ml_red_act m (rho:int^2^2->B->B))
      (ml_red_act m rho (ring_mat2 (&l) (&0) (&0) (&1))) /\
    hcoh_is_twist (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l')
      (hcoh_c_top l') vm (ml_red_act m rho)
      (ml_red_act m rho (ring_mat2 (&l') (&0) (&0) (&1)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MLCOEFF_RED_ACT_DIAG] THEN
    MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                   `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`; `l:num`]
      MLCOEFF_TWIST) THEN
    MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                   `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`; `l':num`]
      MLCOEFF_TWIST) THEN
    ASM_REWRITE_TAC[ml_coeff_module] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:num`; `H:int->bool`; `vm:B group#(A->B->B)`;
    `ml_red_act m (rho:int^2^2->B->B)`;
    `{a:int^2^2 |
       ring_matrix_map (ring_of_int (integer_mod_ring m)) a IN
       group_carrier(general_linear_group (integer_mod_ring m))}`;
    `ml_red_act m (rho:int^2^2->B->B)`; `l:num`; `l':num`]
   HCOH_H1_C_TOP_COMMUTE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN SIMP_TAC[GROUP_MUL];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* H^1 with coefficients in a finitely generated module over a noetherian    *)
(* ring is finitely generated (Gamma_H(N) is finitely generated).            *)
let MLCOEFF_H1_NOETHERIAN = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B).
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        noetherian_ring r /\ ml_coeff_module r m vm rho /\
        finitely_generated_module r vm
        ==> module r (ml_h1_coeff N H m vm rho) /\
            noetherian_module r (ml_h1_coeff N H m vm rho) /\
            finitely_generated_module r (ml_h1_coeff N H m vm rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  REWRITE_TAC[ml_h1_coeff] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[hcoh_h1_space] THEN
    MATCH_MP_TAC NOETHERIAN_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NOETHERIAN_MODULE_CROSSED_HOMOMORPHISMS THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_GAMMA_H_FINITELY_GENERATED THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED]];
    DISCH_TAC THEN MATCH_MP_TAC NOETHERIAN_IMP_FINITELY_GENERATED_MODULE THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* 5. The five theorems. First the data of T_l on H^1 with                   *)
(* coefficients, for a prime l not dividing N m.                             *)
(* ========================================================================= *)

let MLCOEFF_GOOD_PRIME = prove
 (`!N m l. prime l /\ ~(l divides N * m)
           ==> ~(l = 0) /\ ~(l divides N) /\ ~(l divides m) /\ coprime(l,m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
  ASM_MESON_TAC[PRIME_0; DIVIDES_RMUL; DIVIDES_LMUL]);;

let MLCOEFF_HECKE_DATA = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) l.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module r m vm rho /\ ~(l = 0) /\ coprime(l,m)
        ==> group_module r
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             vm (ml_red_act m rho) /\
            group_carrier
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H)) subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H) /\
            (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
            subgroup_of
            subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H) /\
            FINITE
             {right_coset
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) x |
              x |
              x IN group_carrier
                    (subgroup_generated (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h N H))} /\
            group_homomorphism
             (subgroup_generated
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l),
              subgroup_generated
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               (group_carrier
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))))
             (hcoh_c_top l) /\
            module_homomorphism r (vm,vm)
             (rho (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)))
            /\
            hcoh_is_twist
             (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
             (hcoh_c_top l) vm (ml_red_act m rho)
             (rho (cuspidal_diag_elem m
                    (ring_of_num (integer_mod_ring m) l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `l:num`] MLCOEFF_HECKE_SETUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`; `l:num`]
    MLCOEFF_TWIST) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let MLCOEFF_EQUIVARIANT_DIAG = prove
 (`!(r:A ring) m (v1:B group#(A->B->B)) (v2:C group#(A->C->C))
    (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) u l.
        group_module_homomorphism r (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u /\
        coprime(l,m)
        ==> !a. a IN group_carrier(FST v1)
                ==> u(rho1 (cuspidal_diag_elem m
                             (ring_of_num (integer_mod_ring m) l)) a) =
                    rho2 (cuspidal_diag_elem m
                           (ring_of_num (integer_mod_ring m) l)) (u a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o el 6 o CONJUNCTS o
    MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[MLCOEFF_DIAG_ELEM_IN_GL]);;

let MLCOEFF_HECKE_ENDO = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) l.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module r m vm rho /\ ~(l = 0) /\ coprime(l,m)
        ==> module_homomorphism r
             (ml_h1_coeff N H m vm rho,ml_h1_coeff N H m vm rho)
             (ml_hecke_coeff N H m vm rho l)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_HECKE_DATA) THEN
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_HCOH_H1 THEN
  EXISTS_TAC
   `group_carrier(subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))` THEN
  ASM_REWRITE_TAC[]);;

let MLCOEFF_H1_MAP_COEFF = prove
 (`!(r:A ring) N (H:int->bool) m (v1:B group#(A->B->B))
    (v2:C group#(A->C->C)) (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) u.
        ml_coeff_module r m v1 rho1 /\ ml_coeff_module r m v2 rho2 /\
        group_module_homomorphism r (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u
        ==> module_homomorphism r
             (ml_h1_coeff N H m v1 rho1,ml_h1_coeff N H m v2 rho2)
             (hcoh_h1_map
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               v2 (ml_red_act m rho2) u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_h1_coeff] THEN
  MATCH_MP_TAC MLCOEFF_H1_MAP_HOMOMORPHISM THEN
  ASM_SIMP_TAC[MLCOEFF_GROUP_MODULE; MLCOEFF_GROUP_MODULE_HOMOMORPHISM]);;

let MLCOEFF_HECKE_NATURAL = prove
 (`!(r:A ring) N (H:int->bool) m (v1:B group#(A->B->B))
    (v2:C group#(A->C->C)) (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) u l x.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module r m v1 rho1 /\ ml_coeff_module r m v2 rho2 /\
        group_module_homomorphism r (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u /\
        ~(l = 0) /\ coprime(l,m) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v1 rho1))
        ==> ml_hecke_coeff N H m v2 rho2 l
             (hcoh_h1_map
               (subgroup_generated (special_linear_group integer_ring)
                                   (cohcarrier_gamma_h N H))
               v2 (ml_red_act m rho2) u x) =
            hcoh_h1_map
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             v2 (ml_red_act m rho2) u (ml_hecke_coeff N H m v1 rho1 l x)`,
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `rho1:int^2^2->B->B`; `l:num`]
    MLCOEFF_HECKE_DATA) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`; `l:num`]
    MLCOEFF_HECKE_DATA) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:num`; `v1:B group#(A->B->B)`;
                 `v2:C group#(A->C->C)`; `rho1:int^2^2->B->B`;
                 `rho2:int^2^2->C->C`; `u:B->C`; `l:num`]
    MLCOEFF_EQUIVARIANT_DIAG) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
                 `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`]
    MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HCOH_H1_NATURAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`;
    `group_carrier(subgroup_generated (special_linear_group integer_ring)
                                      (cohcarrier_gamma_h N H))`] THEN
  ASM_REWRITE_TAC[]);;

(* For l == 1 (mod m) the twist is the identity, and the norm of an          *)
(* invariant element is its multiple by the number l + 1 of cosets.          *)

let MLCOEFF_INVARIANT_NORM = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) l z.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module r m vm rho /\
        prime l /\ ~(l divides N) /\ (l == 1) (mod m) /\
        z IN group_invariants
              (subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H))
              vm (ml_red_act m rho)
        ==> hcoh_norm0
             (subgroup_generated (special_linear_group integer_ring)
                                 (cohcarrier_gamma_h N H))
             (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l)
             vm (ml_red_act m rho)
             (rho (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)))
             z =
            SND vm (ring_of_num r (l + 1)) z`,
  let cs =
   `{right_coset
      (subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H))
      (cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l) x |
     x |
     x IN group_carrier
           (subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H))}` in
  REPEAT GEN_TAC THEN REWRITE_TAC[group_invariants; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (vm:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ml_coeff_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `l:num`] MLCOEFF_HECKE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `l:num`]
    MLCOEFF_INDEX_UPPER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o
    REWRITE_RULE[ml_coeff_module]) THEN
  DISCH_THEN(MP_TAC o SPEC `z:B` o el 2 o CONJUNCTS) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP MLCOEFF_DIAG_ELEM_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[HCOH_NORM0_APPLY] THEN
  TRANS_TAC EQ_TRANS
   (mk_comb(mk_comb(`group_sum (FST(vm:B group#(A->B->B))):
                      ((int^2^2->bool)->bool)->((int^2^2->bool)->B)->B`,cs),
            `\q:int^2^2->bool. (z:B)`)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:int^2^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC GROUP_INV THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H)`;
      `cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l`;
      `q:int^2^2->bool`] HCOH_REP) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(vm:B group#(A->B->B))`; cs; `z:B`]
    GROUP_SUM_CONST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(vm:B group#(A->B->B))`;
                 `SND(vm:B group#(A->B->B))`] MODULE_OF_NUM_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ML_COEFF_SUB. A prime l == 1 (mod N m) with th(T_l) <> l + 1 shows that   *)
(* an eigenvector of H^1(v1) does not die in H^1(v2).                        *)
(* ------------------------------------------------------------------------- *)

let MLCOEFF_CONG_ONE_PRIME = prove
 (`!l n m. prime l /\ (l == 1) (mod (n * m))
           ==> ~(l divides n * m) /\ (l == 1) (mod n) /\ (l == 1) (mod m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN SUBGOAL_THEN `l divides 1` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]];
    POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
    POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE]);;

let MLCOEFF_EIGEN_INJECTIVE = prove
 (`!(k:A ring) N (H:int->bool) m
    (v1:B group#(A->B->B)) (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) (rho3:int^2^2->D->D)
    (u:B->C) (v:C->D) l lam x.
        H subgroup_of unit_group(integer_mod_ring N) /\ field k /\
        ml_coeff_module k m v1 rho1 /\ ml_coeff_module k m v2 rho2 /\
        ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u /\
        group_module_homomorphism k (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        short_exact_module_sequence k (v1,v2,v3) (u,v) /\
        prime l /\ ~(l divides N) /\ coprime(l,m) /\ (l == 1) (mod m) /\
        lam IN ring_carrier k /\ ~(lam = ring_of_num k (l + 1)) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v1 rho1)) /\
        ml_hecke_coeff N H m v1 rho1 l x =
        SND(ml_h1_coeff N H m v1 rho1) lam x /\
        hcoh_h1_map
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         v2 (ml_red_act m rho2) u x =
        group_id(FST(ml_h1_coeff N H m v2 rho2))
        ==> x = group_id(FST(ml_h1_coeff N H m v1 rho1))`,
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `rho1:int^2^2->B->B`]
    MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`]
    MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v3:D group#(A->D->D)`; `rho3:int^2^2->D->D`]
    MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`N:num`; `H:int->bool`; `l:num`] MLCOEFF_HECKE_SETUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
                 `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`]
    MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
                 `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`]
    MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `rho1:int^2^2->B->B`; `l:num`]
    MLCOEFF_TWIST) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`; `l:num`]
    MLCOEFF_TWIST) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `v1:B group#(A->B->B)`;
                 `v2:C group#(A->C->C)`; `rho1:int^2^2->B->B`;
                 `rho2:int^2^2->C->C`; `u:B->C`; `l:num`]
    MLCOEFF_EQUIVARIANT_DIAG) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`; `v2:C group#(A->C->C)`;
                 `v3:D group#(A->D->D)`; `rho2:int^2^2->C->C`;
                 `rho3:int^2^2->D->D`; `v:C->D`; `l:num`]
    MLCOEFF_EQUIVARIANT_DIAG) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v3:D group#(A->D->D)`; `rho3:int^2^2->D->D`; `l:num`]
    MLCOEFF_INVARIANT_NORM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N H)`;
    `group_carrier(subgroup_generated (special_linear_group integer_ring)
                                      (cohcarrier_gamma_h N H))`;
    `cohcarrier_gamma_h N H INTER cohcarrier_gamma0_upper l`;
    `hcoh_c_top l`;
    `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `ml_red_act m (rho1:int^2^2->B->B)`; `ml_red_act m (rho2:int^2^2->C->C)`;
    `ml_red_act m (rho3:int^2^2->D->D)`; `u:B->C`; `v:C->D`;
    `(rho1:int^2^2->B->B)
       (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))`;
    `(rho2:int^2^2->C->C)
       (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))`;
    `(rho3:int^2^2->D->D)
       (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l))`;
    `ring_of_num (k:A ring) (l + 1)`; `lam:A`;
    `x:(int^2^2->B)->bool`] MLCOEFF_H1_EIGEN_KERNEL) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let ML_COEFF_SUB = prove
 (`!N (H:int->bool) m (k:A ring)
   (v1:B group#(A->B->B)) (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
   (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) (rho3:int^2^2->D->D)
   (u:B->C) (v:C->D) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     ~(m = 0) /\ coprime(N,m) /\ field k /\
     ml_coeff_module k m v1 rho1 /\ ml_coeff_module k m v2 rho2 /\
     ml_coeff_module k m v3 rho3 /\
     (?b. FINITE b /\ module_basis k v1 b) /\
     (?b. FINITE b /\ module_basis k v2 b) /\
     (?b. FINITE b /\ module_basis k v3 b) /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (v1,v2) (rho1,rho2) u /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (v2,v3) (rho2,rho3) v /\
     short_exact_module_sequence k (v1,v2,v3) (u,v) /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     ml_non_eisenstein k sp th /\
     ml_coeff_eigen N H m v1 rho1 sp th
     ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N * m:num` o
    GEN_REWRITE_RULE I [ml_non_eisenstein]) THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:(int^2^2->B)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ml_coeff_eigen]) THEN
  MP_TAC(SPECL [`l0:num`; `N:num`; `m:num`] MLCOEFF_CONG_ONE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l0:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
                 `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`]
    MLCOEFF_H1_MAP_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "uin" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "usm" (el 5 (CONJUNCTS th))) THEN
  REWRITE_TAC[ml_coeff_eigen] THEN
  EXISTS_TAC
   `hcoh_h1_map
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H))
     (v2:C group#(A->C->C)) (ml_red_act m rho2) (u:B->C)
     (x:(int^2^2->B)->bool)` THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "uin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
      `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
      `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
      `u:B->C`; `v:C->D`; `l0:num`; `(th:num+int->A) (INL l0)`;
      `x:(int^2^2->B)->bool`] MLCOEFF_EIGEN_INJECTIVE) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
      `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
      `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`; `l:num`;
      `x:(int^2^2->B)->bool`] MLCOEFF_HECKE_NATURAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ML_COEFF_MIDDLE.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLCOEFF_H1_MODULE = prove
 (`!(r:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B).
        ml_coeff_module r m vm rho ==> module r (ml_h1_coeff N H m vm rho)`,
  REWRITE_TAC[ml_h1_coeff] THEN
  MESON_TAC[MLCOEFF_H1_STRUCTURE; MLCOEFF_GROUP_MODULE]);;

let MLCOEFF_H1_FIELD = prove
 (`!(k:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) b.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        field k /\ ml_coeff_module k m vm rho /\
        FINITE b /\ module_basis k vm b
        ==> module k (ml_h1_coeff N H m vm rho) /\
            finitely_generated_module k (ml_h1_coeff N H m vm rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_H1_NOETHERIAN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_NOETHERIAN_RING;
                  MODULE_BASIS_IMP_FINITELY_GENERATED];
    SIMP_TAC[]]);;

let MLCOEFF_EXACT_MIDDLE_COEFF = prove
 (`!(k:A ring) N (H:int->bool) m
    (v1:B group#(A->B->B)) (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
    (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) (rho3:int^2^2->D->D)
    (u:B->C) (v:C->D) x.
        ml_coeff_module k m v1 rho1 /\ ml_coeff_module k m v2 rho2 /\
        ml_coeff_module k m v3 rho3 /\
        group_module_homomorphism k (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u /\
        group_module_homomorphism k (general_linear_group (integer_mod_ring m))
          (v2,v3) (rho2,rho3) v /\
        short_exact_module_sequence k (v1,v2,v3) (u,v) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v2 rho2)) /\
        hcoh_h1_map
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         v3 (ml_red_act m rho3) v x =
        group_id(FST(ml_h1_coeff N H m v3 rho3))
        ==> ?y. y IN group_carrier(FST(ml_h1_coeff N H m v1 rho1)) /\
                hcoh_h1_map
                 (subgroup_generated (special_linear_group integer_ring)
                                     (cohcarrier_gamma_h N H))
                 v2 (ml_red_act m rho2) u y = x`,
  REWRITE_TAC[ml_h1_coeff] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MLCOEFF_H1_EXACT_MIDDLE THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v3:D group#(A->D->D)`; `ml_red_act m (rho3:int^2^2->D->D)`;
    `v:C->D`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLCOEFF_SHORT_EXACT) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN ASM_REWRITE_TAC[] THEN
      NO_TAC) THEN
  MATCH_MP_TAC MLCOEFF_GROUP_MODULE_HOMOMORPHISM THEN ASM_REWRITE_TAC[]);;

(* The image of an eigenvector under the map induced by a homomorphism of    *)
(* coefficient modules is an eigenvector when it is not zero.                *)

let MLCOEFF_EIGEN_IMAGE = prove
 (`!(k:A ring) N (H:int->bool) m
    (v1:B group#(A->B->B)) (v2:C group#(A->C->C))
    (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) (u:B->C)
    (sp:num->bool) (th:num+int->A) x.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module k m v1 rho1 /\ ml_coeff_module k m v2 rho2 /\
        group_module_homomorphism k (general_linear_group (integer_mod_ring m))
          (v1,v2) (rho1,rho2) u /\
        (!l. prime l ==> th(INL l) IN ring_carrier k) /\
        x IN group_carrier(FST(ml_h1_coeff N H m v1 rho1)) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
             ==> ml_hecke_coeff N H m v1 rho1 l x =
                 SND(ml_h1_coeff N H m v1 rho1) (th(INL l)) x) /\
        ~(hcoh_h1_map
           (subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H))
           v2 (ml_red_act m rho2) u x =
          group_id(FST(ml_h1_coeff N H m v2 rho2)))
        ==> ml_coeff_eigen N H m v2 rho2 sp th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
                 `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`]
    MLCOEFF_H1_MAP_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "uin" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "usm" (el 5 (CONJUNCTS th))) THEN
  REWRITE_TAC[ml_coeff_eigen] THEN
  EXISTS_TAC
   `hcoh_h1_map
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H))
     (v2:C group#(A->C->C)) (ml_red_act m rho2) (u:B->C)
     (x:(int^2^2->B)->bool)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "uin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
    `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
    `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`; `l:num`;
    `x:(int^2^2->B)->bool`] MLCOEFF_HECKE_NATURAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

let ML_COEFF_MIDDLE = prove
 (`!N (H:int->bool) m (k:A ring)
   (v1:B group#(A->B->B)) (v2:C group#(A->C->C)) (v3:D group#(A->D->D))
   (rho1:int^2^2->B->B) (rho2:int^2^2->C->C) (rho3:int^2^2->D->D)
   (u:B->C) (v:C->D) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     ~(m = 0) /\ coprime(N,m) /\ field k /\
     ml_coeff_module k m v1 rho1 /\ ml_coeff_module k m v2 rho2 /\
     ml_coeff_module k m v3 rho3 /\
     (?b. FINITE b /\ module_basis k v1 b) /\
     (?b. FINITE b /\ module_basis k v2 b) /\
     (?b. FINITE b /\ module_basis k v3 b) /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (v1,v2) (rho1,rho2) u /\
     group_module_homomorphism k (general_linear_group (integer_mod_ring m))
       (v2,v3) (rho2,rho3) v /\
     short_exact_module_sequence k (v1,v2,v3) (u,v) /\
     (!l. prime l ==> th(INL l) IN ring_carrier k) /\
     ml_coeff_eigen N H m v2 rho2 sp th
     ==> ml_coeff_eigen N H m v1 rho1 sp th \/
         ml_coeff_eigen N H m v3 rho3 sp th`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:(int^2^2->C)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ml_coeff_eigen]) THEN
  ASM_CASES_TAC
   `hcoh_h1_map
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H))
     (v3:D group#(A->D->D)) (ml_red_act m rho3) (v:C->D)
     (x:(int^2^2->C)->bool) =
    group_id(FST(ml_h1_coeff N H m v3 rho3))`
  THENL
   [DISJ1_TAC;
    DISJ2_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
      `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
      `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`; `v:C->D`;
      `sp:num->bool`; `th:num+int->A`; `x:(int^2^2->C)->bool`]
      MLCOEFF_EIGEN_IMAGE) THEN
    ASM_REWRITE_TAC[]] THEN
  (* The image of x in H^1(v3) is zero: x comes from y0 in H^1(v1). *)
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
    `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`; `v3:D group#(A->D->D)`;
    `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `rho3:int^2^2->D->D`;
    `u:B->C`; `v:C->D`; `x:(int^2^2->C)->bool`]
    MLCOEFF_EXACT_MIDDLE_COEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:(int^2^2->B)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `rho1:int^2^2->B->B`; `b:B->bool`]
    MLCOEFF_H1_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`]
    MLCOEFF_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
                 `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`]
    MLCOEFF_H1_MAP_COEFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "uhom") THEN
  USE_THEN "uhom" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "udiv" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "usm" (el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ml_h1_coeff N H m (v1:B group#(A->B->B)) rho1`]
    MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ml_h1_coeff N H m (v2:C group#(A->C->C)) rho2`]
    MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ml_h1_coeff N H m (v1:B group#(A->B->B)) rho1`;
    `ml_hecke_coeff N H m (v1:B group#(A->B->B)) rho1`;
    `\l. (th:num+int->A) (INL l)`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides N * m)}`;
    `{y | y IN group_carrier(FST(ml_h1_coeff N H m (v1:B group#(A->B->B))
                                   rho1)) /\
          hcoh_h1_map
           (subgroup_generated (special_linear_group integer_ring)
                               (cohcarrier_gamma_h N H))
           (v2:C group#(A->C->C)) (ml_red_act m rho2) (u:B->C) y IN
          {SND (ml_h1_coeff N H m v2 rho2) (a:A) x | a |
           a IN ring_carrier (k:A ring)}}`;
    `group_kernel
      (FST(ml_h1_coeff N H m (v1:B group#(A->B->B)) rho1),
       FST(ml_h1_coeff N H m (v2:C group#(A->C->C)) rho2))
      (hcoh_h1_map
        (subgroup_generated (special_linear_group integer_ring)
                            (cohcarrier_gamma_h N H))
        v2 (ml_red_act m rho2) (u:B->C))`]
    MODULE_COMMUTING_FAMILY_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ml_coeff_eigen; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:(int^2^2->B)->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLCOEFF_HECKE_ENDO THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`l:num`; `l':num`; `y:(int^2^2->B)->bool`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
    MP_TAC(SPECL [`N:num`; `m:num`; `l':num`] MLCOEFF_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLCOEFF_HECKE_COMMUTE THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE_GEN THEN
    EXISTS_TAC `ml_h1_coeff N H m (v2:C group#(A->C->C)) rho2` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SUBMODULE_CYCLIC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBMODULE_GROUP_KERNEL_GEN THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; group_kernel; NOT_FORALL_THM;
                NOT_IMP] THEN
    EXISTS_TAC `y0:(int^2^2->B)->bool` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_1 (k:A ring)` THEN
    ASM_SIMP_TAC[RING_1; MODULE_1_SMUL_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `y:(int^2^2->B)->bool`] THEN
  REWRITE_TAC[IN_ELIM_THM; group_kernel] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(th:num+int->A) (INL l) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v1:B group#(A->B->B)`; `rho1:int^2^2->B->B`; `l:num`]
    MLCOEFF_HECKE_ENDO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS o
    MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `v2:C group#(A->C->C)`; `rho2:int^2^2->C->C`; `l:num`]
    MLCOEFF_HECKE_ENDO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o el 5 o CONJUNCTS o
    MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  SUBGOAL_THEN
   `hcoh_h1_map
     (subgroup_generated (special_linear_group integer_ring)
                         (cohcarrier_gamma_h N H))
     (v2:C group#(A->C->C)) (ml_red_act m rho2) (u:B->C)
     (ml_hecke_coeff N H m (v1:B group#(A->B->B)) rho1 l y) =
    SND (ml_h1_coeff N H m v2 rho2) ((th:num+int->A) (INL l))
        (hcoh_h1_map
          (subgroup_generated (special_linear_group integer_ring)
                              (cohcarrier_gamma_h N H))
          v2 (ml_red_act m rho2) u y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
      `v1:B group#(A->B->B)`; `v2:C group#(A->C->C)`;
      `rho1:int^2^2->B->B`; `rho2:int^2^2->C->C`; `u:B->C`; `l:num`;
      `y:(int^2^2->B)->bool`] MLCOEFF_HECKE_NATURAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `FST(ml_h1_coeff N H m (v2:C group#(A->C->C)) rho2)`;
      `SND(ml_h1_coeff N H m (v2:C group#(A->C->C)) rho2)`]
      MODULE_SMUL_SMUL_SYM) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (ml_h1_coeff N H m (v1:B group#(A->B->B)) rho1)
        ((th:num+int->A) (INL l)) y IN
    group_carrier(FST(ml_h1_coeff N H m v1 rho1))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    EXISTS_TAC `ring_mul k ((th:num+int->A) (INL l)) a` THEN
    ASM_SIMP_TAC[RING_MUL; MODULE_MUL_SMUL_GEN];
    MATCH_MP_TAC GROUP_DIV THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* ML_COEFF_TWIST. H^1 and the transfer depend on the action on the module   *)
(* only; a twist multiplied by a scalar multiplies the Hecke operator.       *)
(* ------------------------------------------------------------------------- *)

let MLCOEFF_H1_ACTION_EQ = prove
 (`!(G:K group) (M:B group#(A->B->B)) (act:K->B->B) act'.
        (!s x. s IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act s x = act' s x)
        ==> hcoh_h1_space G M act = hcoh_h1_space G M act' /\
            (!f. hcoh_h1pi G M act f = hcoh_h1pi G M act' f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hcoh_h1_space; hcoh_h1pi] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP CROSSED_HOMOMORPHISMS_ACTION_EQ) THEN
  FIRST_ASSUM(SUBST1_TAC o
    MATCH_MP PRINCIPAL_CROSSED_HOMOMORPHISMS_ACTION_EQ) THEN
  REWRITE_TAC[]);;

let MLCOEFF_COR_FUN_ACTION_EQ = prove
 (`!(G:K group) s2 (M:B group#(A->B->B)) (act:K->B->B) act' w.
        s2 subgroup_of G /\
        (!s x. s IN group_carrier G /\ x IN group_carrier(FST M)
               ==> act s x = act' s x) /\
        (!t. t IN s2 ==> w t IN group_carrier(FST M))
        ==> hcoh_cor_fun G s2 M act w = hcoh_cor_fun G s2 M act' w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hcoh_cor_fun; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:K` THEN DISCH_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
  X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_eq o snd o dest_imp o snd o
    strip_forall o concl)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_SMT_TAC[HCOH_REP];
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC HCOH_SLIP_IN THEN
    ASM_REWRITE_TAC[]]);;

let MLCOEFF_H1_SMUL_TWIST = prove
 (`!r (G:K group) s1 s2 (c:K->K) (M:B group#(A->B->B)) (act:K->B->B) act'
    tphi a x.
        group_module r G M act /\ s1 subgroup_of G /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        group_homomorphism (subgroup_generated G s2,subgroup_generated G s1)
                           c /\
        module_homomorphism r (M,M) tphi /\
        hcoh_is_twist s2 c M act tphi /\
        (!s y. s IN group_carrier G /\ y IN group_carrier(FST M)
               ==> act' s y = act s y) /\
        a IN ring_carrier r /\
        x IN group_carrier(FST(hcoh_h1_space G M act))
        ==> hcoh_h1 G s2 c M act' (\y. SND M a (tphi y)) x =
            SND(hcoh_h1_space G M act) a (hcoh_h1 G s2 c M act tphi x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (M:B group#(A->B->B))` ASSUME_TAC THENL
   [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `x:(K->B)->bool`] MLCOEFF_H1_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `f1:K->B`] MLCOEFF_H1PI_SELECT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[hcoh_h1; hcoh_z1] THEN
  ABBREV_TAC
   `f0 = @f:K->B. f IN hcoh_h1pi G (M:B group#(A->B->B)) (act:K->B->B) f1` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!t. t IN s2
        ==> (tphi:B->B) ((f0:K->B) ((c:K->K) t)) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o
      MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
    MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC [`G:K group`; `act:K->B->B`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLCOEFF_TWIST_MAP_IN THEN
    MAP_EVERY EXISTS_TAC [`s1:K->bool`; `s2:K->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN s2
        ==> SND M (a:A) ((tphi:B->B) ((f0:K->B) ((c:K->K) t))) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `M:B group#(A->B->B)`; `act':K->B->B`;
                 `act:K->B->B`] MLCOEFF_H1_ACTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
  MP_TAC(ISPECL
   [`G:K group`; `s2:K->bool`; `M:B group#(A->B->B)`; `act':K->B->B`;
    `act:K->B->B`;
    `\s:K. SND (M:B group#(A->B->B)) (a:A) ((tphi:B->B) (f0 ((c:K->K) s)))`]
    MLCOEFF_COR_FUN_ACTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s2:K->bool`; `M:B group#(A->B->B)`;
    `act:K->B->B`; `a:A`; `\s:K. (tphi:B->B) ((f0:K->B) ((c:K->K) s))`]
    HCOH_COR_FUN_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
    MATCH_MP MLCOEFF_H1_STRUCTURE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`; `s1:K->bool`; `s2:K->bool`; `c:K->K`;
    `M:B group#(A->B->B)`; `act:K->B->B`; `tphi:B->B`; `f0:K->B`]
    HCOH_Z1_IN_CROSSED_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[hcoh_z1]);;

let MLCOEFF_RING_OF_NUM_UNIT = prove
 (`!m l. coprime(l,m)
         ==> ring_unit (integer_mod_ring m)
                       (ring_of_num (integer_mod_ring m) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_NUM] THEN
  REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INT_COPRIME_LREM; GSYM num_coprime] THEN
  ASM_REWRITE_TAC[]);;

let MLCOEFF_DIAG_ELEM_DET = prove
 (`!m l. ring_matrix_det (integer_mod_ring m)
           (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) l)) =
         ring_of_num (integer_mod_ring m) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cuspidal_diag_elem] THEN
  SIMP_TAC[RING_MATRIX_DET_MAT2; RING_OF_NUM; RING_0; RING_1; RING_MUL_RID;
           RING_MUL_RZERO; RING_SUB_RZERO]);;

(* A character of the units: the value at 1, values at units are units.      *)
let MLCOEFF_EPS = prove
 (`!(k:A ring) m (eps:int->A).
        group_homomorphism (unit_group(integer_mod_ring m),unit_group k) eps
        ==> eps (ring_1 (integer_mod_ring m)) = ring_1 k /\
            (!u. ring_unit (integer_mod_ring m) u
                 ==> ring_unit k (eps u) /\ eps u IN ring_carrier k)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  MESON_TAC[RING_UNIT_IN_CARRIER]);;

(* On the level group (determinant 1) the action twisted by eps o det is the *)
(* original action.                                                          *)
let MLCOEFF_TWIST_ACTION = prove
 (`!(k:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) (eps:int->A) s x.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module k m vm rho /\
        group_homomorphism (unit_group(integer_mod_ring m),unit_group k) eps /\
        s IN group_carrier
              (subgroup_generated (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h N H)) /\
        x IN group_carrier(FST vm)
        ==> ml_red_act m
             (\s x. SND vm (eps (ring_matrix_det (integer_mod_ring m) s))
                           (rho s x)) s x =
            ml_red_act m rho s x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_red_act] THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MLCOEFF_GAMMA_H_CARRIER; COHCARRIER_GAMMA_H_SUBGROUP;
                  SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring m)
     (ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2)) =
    ring_1 (integer_mod_ring m)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `integer_mod_ring m`;
      `ring_of_int (integer_mod_ring m)`; `s:int^2^2`]
      RING_MATRIX_DET_MAP) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_SPECIAL_LINEAR_GROUP]) THEN
    SIMP_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING;
             RING_OF_INT_1];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o MATCH_MP MLCOEFF_EPS) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o
    REWRITE_RULE[ml_coeff_module]) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_1_SMUL_GEN) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MLCOEFF_RED_IN_GL]);;

let MLCOEFF_TWIST_HECKE = prove
 (`!(k:A ring) N (H:int->bool) m (vm:B group#(A->B->B))
    (rho:int^2^2->B->B) (eps:int->A) l x.
        H subgroup_of unit_group(integer_mod_ring N) /\
        ml_coeff_module k m vm rho /\
        group_homomorphism (unit_group(integer_mod_ring m),unit_group k) eps /\
        ~(l = 0) /\ coprime(l,m) /\
        x IN group_carrier(FST(ml_h1_coeff N H m vm rho))
        ==> ml_hecke_coeff N H m vm
             (\s x. SND vm (eps (ring_matrix_det (integer_mod_ring m) s))
                           (rho s x)) l x =
            SND(ml_h1_coeff N H m vm rho)
               (eps (ring_of_num (integer_mod_ring m) l))
               (ml_hecke_coeff N H m vm rho l x)`,
  REWRITE_TAC[ml_hecke_coeff; ml_h1_coeff; MLCOEFF_DIAG_ELEM_DET] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`; `l:num`]
    MLCOEFF_HECKE_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC MLCOEFF_H1_SMUL_TWIST THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`;
    `group_carrier(subgroup_generated (special_linear_group integer_ring)
                                      (cohcarrier_gamma_h N H))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCOEFF_TWIST_ACTION THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `N:num`; `H:int->bool`] THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o SPEC `ring_of_num (integer_mod_ring m) l` o
      CONJUNCT2 o MATCH_MP MLCOEFF_EPS) THEN
    ASM_SIMP_TAC[MLCOEFF_RING_OF_NUM_UNIT]]);;

let ML_COEFF_TWIST = prove
 (`!N (H:int->bool) m (k:A ring) (vm:B group#(A->B->B))
   (rho:int^2^2->B->B) (eps:int->A) (sp:num->bool) (th:num+int->A).
     ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
     ~(m = 0) /\ coprime(N,m) /\ field k /\ ml_coeff_module k m vm rho /\
     group_homomorphism (unit_group(integer_mod_ring m),unit_group k) eps /\
     (!l. prime l ==> th(INL l) IN ring_carrier k)
     ==> (ml_coeff_eigen N H m vm
            (\s:int^2^2 x:B.
                SND vm (eps (ring_matrix_det (integer_mod_ring m) s))
                       (rho s x))
            sp
            (\t:num+int. ring_mul k
                 (eps (ring_of_num (integer_mod_ring m) (OUTL t))) (th t)) <=>
          ml_coeff_eigen N H m vm rho sp th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ml_h1_coeff N H m (vm:B group#(A->B->B))
     (\s:int^2^2 x:B.
         SND vm ((eps:int->A) (ring_matrix_det (integer_mod_ring m) s))
                (rho s x)) =
    ml_h1_coeff N H m vm rho`
  ASSUME_TAC THENL
   [REWRITE_TAC[ml_h1_coeff] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (special_linear_group integer_ring)
                          (cohcarrier_gamma_h N H)`;
      `vm:B group#(A->B->B)`;
      `ml_red_act m
        (\s:int^2^2 x:B.
            SND (vm:B group#(A->B->B))
                ((eps:int->A) (ring_matrix_det (integer_mod_ring m) s))
                (rho s x))`;
      `ml_red_act m (rho:int^2^2->B->B)`] MLCOEFF_H1_ACTION_EQ) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCOEFF_TWIST_ACTION THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `N:num`; `H:int->bool`] THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ml_coeff_eigen] THEN ASM_REWRITE_TAC[OUTL] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a ==> (c <=> c')) ==> (a /\ b /\ c <=> a /\ b /\ c')`) THEN
  DISCH_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a ==> (c <=> c')) ==> ((a ==> c) <=> (a ==> c'))`) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `H:int->bool`; `m:num`; `vm:B group#(A->B->B)`;
    `rho:int^2^2->B->B`; `eps:int->A`; `l:num`; `x:(int^2^2->B)->bool`]
    MLCOEFF_TWIST_HECKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `ring_of_num (integer_mod_ring m) l` o
    CONJUNCT2 o MATCH_MP MLCOEFF_EPS) THEN
  ASM_SIMP_TAC[MLCOEFF_RING_OF_NUM_UNIT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(th:num+int->A) (INL l) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`]
    MLCOEFF_H1_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `N:num`; `H:int->bool`; `m:num`;
                 `vm:B group#(A->B->B)`; `rho:int^2^2->B->B`; `l:num`]
    MLCOEFF_HECKE_ENDO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP MODULE_HOMOMORPHISM_CLAUSES) THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ml_h1_coeff N H m (vm:B group#(A->B->B)) rho`]
    MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ml_h1_coeff N H m (vm:B group#(A->B->B)) rho`]
    MODULE_MUL_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  MATCH_MP_TAC MODULE_SMUL_UNIT_EQ_GEN THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ML_COEFF_REDUCE. H^1 with coefficients in a restriction of scalars; a     *)
(* uniformizer of the discrete valuation ring; the proper submodule of       *)
(* H^1 of the lattice; the kernel of the reduction of classes.               *)
(* ------------------------------------------------------------------------- *)

let MLCOEFF_RESTRICT_SCALARS = prove
 (`!(pl:R->A) (G:K group) s2 (c:K->K) (M:B group#(A->B->B)) (act:K->B->B)
    tphi.
        hcoh_h1_space G (restrict_scalars pl M) act =
        restrict_scalars pl (hcoh_h1_space G M act) /\
        (!f. hcoh_h1pi G (restrict_scalars pl M) act f =
             hcoh_h1pi G M act f) /\
        (!x. hcoh_h1 G s2 c (restrict_scalars pl M) act tphi x =
             hcoh_h1 G s2 c M act tphi x) /\
        (!(u:D->B) x. hcoh_h1_map G (restrict_scalars pl M) act u x =
                      hcoh_h1_map G M act u x)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `crossed_homomorphisms G (restrict_scalars (pl:R->A) M) (act:K->B->B) =
    crossed_homomorphisms G (M:B group#(A->B->B)) act /\
    principal_crossed_homomorphisms G (restrict_scalars pl M) act =
    principal_crossed_homomorphisms G M act`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; principal_crossed_homomorphisms;
                RESTRICT_SCALARS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. hcoh_h1pi G (restrict_scalars (pl:R->A) M) (act:K->B->B) f =
        hcoh_h1pi G (M:B group#(A->B->B)) act f`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[hcoh_h1pi; product_module; RESTRICT_SCALARS; FST; SND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hcoh_h1; hcoh_h1_map; hcoh_z1; hcoh_cor_fun;
                  RESTRICT_SCALARS] THEN
  ASM_REWRITE_TAC[restrict_scalars; hcoh_h1_space; QUOTIENT_MODULE_ALT;
                  product_module; FST; SND]);;

let MLCOEFF_DVR_UNIFORMIZER = prove
 (`!(ro:R ring) (k:A ring) (pl:R->A).
        DVR ro /\ residue_map (ro,k) pl
        ==> ring_homomorphism (ro,k) pl /\ integral_domain ro /\
            local_ring ro /\ noetherian_ring ro /\
            (!a. a IN ring_kernel (ro,k) pl <=>
                 a IN ring_carrier ro /\ ~(ring_unit ro a)) /\
            ?unif. unif IN ring_carrier ro /\ ~(unif = ring_0 ro) /\
                   ~(ring_unit ro unif) /\
                   !a. a IN ring_carrier ro /\ ~(ring_unit ro a)
                       ==> ?b. b IN ring_carrier ro /\
                               a = ring_mul ro unif b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DVR; residue_map; ring_epimorphism] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; PID_IMP_NOETHERIAN_RING;
               IN_ELIM_THM] THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `{x:R | x IN ring_carrier ro /\ ~(ring_unit ro x)}` o
    CONJUNCT2 o GEN_REWRITE_RULE I [PID]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM LOCAL_RING_IDEAL_NONUNITS]; ALL_TAC] THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `unif:R` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_THEN(LABEL_TAC "dv") THEN
  SUBGOAL_THEN `~(ring_unit ro (unif:R))` ASSUME_TAC THENL
   [USE_THEN "dv" (MP_TAC o SPEC `unif:R`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["dv"] [RING_DIVIDES_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `unif:R` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(field(ro:R ring))` THEN
    REWRITE_TAC[FIELD_EQ_ALL_UNITS] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[integral_domain; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    X_GEN_TAC `a:R` THEN STRIP_TAC THEN
    USE_THEN "dv" (MP_TAC o SPEC `a:R`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["dv"] [RING_DIVIDES_ZERO];
    X_GEN_TAC `a:R` THEN STRIP_TAC THEN
    USE_THEN "dv" (MP_TAC o SPEC `a:R`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["dv"] [] THEN
    REWRITE_TAC[ring_divides] THEN SIMP_TAC[]]);;

(* H^1 of the lattice: a proper submodule that contains the multiples by     *)
(* nonunits and the images of the T_l - c(l).                                *)
let MLCOEFF_REDUCE_PROPER = prove
 (`!(ro:R ring) N (H:int->bool) m (lm:C group#(R->C->C))
    (rhol:int^2^2->C->C) (c:num->R) (sp:num->bool) x.
        ~(N = 0) /\ H subgroup_of unit_group(integer_mod_ring N) /\
        local_ring ro /\ noetherian_ring ro /\
        ml_coeff_module ro m lm rhol /\ finitely_generated_module ro lm /\
        x IN group_carrier(FST(ml_h1_coeff N H m lm rhol)) /\
        ~(x = group_id(FST(ml_h1_coeff N H m lm rhol))) /\
        (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
             ==> c l IN ring_carrier ro /\
                 ml_hecke_coeff N H m lm rhol l x =
                 SND(ml_h1_coeff N H m lm rhol) (c l) x)
        ==> ?z. submodule ro (ml_h1_coeff N H m lm rhol) z /\
                ~(z = group_carrier(FST(ml_h1_coeff N H m lm rhol))) /\
                (!a y. a IN ring_carrier ro /\ ~(ring_unit ro a) /\
                       y IN group_carrier(FST(ml_h1_coeff N H m lm rhol))
                       ==> SND(ml_h1_coeff N H m lm rhol) a y IN z) /\
                (!l y. prime l /\ ~(l IN sp) /\ ~(l divides N * m) /\
                       y IN group_carrier(FST(ml_h1_coeff N H m lm rhol))
                       ==> group_div (FST(ml_h1_coeff N H m lm rhol))
                            (ml_hecke_coeff N H m lm rhol l y)
                            (SND(ml_h1_coeff N H m lm rhol) (c l) y) IN z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eig"))))))))) THEN
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`;
                 `lm:C group#(R->C->C)`; `rhol:int^2^2->C->C`]
    MLCOEFF_H1_NOETHERIAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol`;
    `ml_hecke_coeff N H m (lm:C group#(R->C->C)) rhol`; `c:num->R`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides N * m)}`]
    MODULE_COMMUTING_FAMILY_SHIFT) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCOEFF_HECKE_ENDO THEN ASM_REWRITE_TAC[];
        USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
        MLCOEFF_ASM_REWRITE_TAC ["eig"] [] THEN SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`l:num`; `l':num`; `y:(int^2^2->C)->bool`] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`N:num`; `m:num`; `l:num`] MLCOEFF_GOOD_PRIME) THEN
      MP_TAC(SPECL [`N:num`; `m:num`; `l':num`] MLCOEFF_GOOD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MLCOEFF_HECKE_COMMUTE THEN EXISTS_TAC `ro:R ring` THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol`;
    `\l y. group_div (FST(ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol))
                     (ml_hecke_coeff N H m lm rhol l y)
                     (SND(ml_h1_coeff N H m lm rhol) ((c:num->R) l) y)`;
    `{l | prime l /\ ~(l IN sp) /\ ~(l divides N * m)}`;
    `x:(int^2^2->C)->bool`]
    LOCAL_NOETHERIAN_MODULE_COMMUTING_FAMILY_PROPER) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["eig"] [] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN
    MP_TAC(ISPECL [`ro:R ring`;
                   `ml_h1_coeff N H m (lm:C group#(R->C->C)) rhol`]
      MODULE_SMUL_GEN) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM CONJ_ASSOC]]);;

(* A class of H^1 of the lattice that dies in H^1 of the reduction is a      *)
(* multiple of the uniformizer (exactness in the middle for the sequence     *)
(* lm -> lm -> wm given by the uniformizer and the reduction; lm has no      *)
(* torsion).                                                                 *)
let MLCOEFF_REDUCE_KERNEL = prove
 (`!(ro:R ring) N (H:int->bool) m (lm:C group#(R->C->C))
    (rhol:int^2^2->C->C) (wm:B group#(R->B->B)) (rhow:int^2^2->B->B)
    (u:C->B) unif b y.
        ml_coeff_module ro m lm rhol /\ ml_coeff_module ro m wm rhow /\
        integral_domain ro /\ module_basis ro lm b /\
        group_module_homomorphism ro
          (general_linear_group (integer_mod_ring m))
          (lm,wm) (rhol,rhow) u /\
        unif IN ring_carrier ro /\ ~(unif = ring_0 ro) /\
        (!z. z IN group_carrier(FST wm)
             ==> ?y. y IN group_carrier(FST lm) /\ u y = z) /\
        (!y. y IN group_carrier(FST lm) /\ u y = group_id(FST wm)
             ==> ?z. z IN group_carrier(FST lm) /\ SND lm unif z = y) /\
        y IN group_carrier(FST(ml_h1_coeff N H m lm rhol)) /\
        hcoh_h1_map
         (subgroup_generated (special_linear_group integer_ring)
                             (cohcarrier_gamma_h N H))
         wm (ml_red_act m rhow) u y =
        group_id(FST(ml_h1_coeff N H m wm rhow))
        ==> ?z. z IN group_carrier(FST(ml_h1_coeff N H m lm rhol)) /\
                y = SND(ml_h1_coeff N H m lm rhol) unif z`,
  REWRITE_TAC[ml_h1_coeff] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module ro (lm:C group#(R->C->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ml_coeff_module; group_module]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`;
                 `lm:C group#(R->C->C)`; `rhol:int^2^2->C->C`]
    MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`;
                 `wm:B group#(R->B->B)`; `rhow:int^2^2->B->B`]
    MLCOEFF_GROUP_MODULE) THEN
  MP_TAC(ISPECL [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`;
                 `lm:C group#(R->C->C)`; `wm:B group#(R->B->B)`;
                 `rhol:int^2^2->C->C`; `rhow:int^2^2->B->B`; `u:C->B`]
    MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ro:R ring`;
    `subgroup_generated (special_linear_group integer_ring)
                        (cohcarrier_gamma_h N H)`;
    `lm:C group#(R->C->C)`; `lm:C group#(R->C->C)`; `wm:B group#(R->B->B)`;
    `ml_red_act m (rhol:int^2^2->C->C)`; `ml_red_act m (rhol:int^2^2->C->C)`;
    `ml_red_act m (rhow:int^2^2->B->B)`;
    `SND (lm:C group#(R->C->C)) (unif:R)`; `u:C->B`;
    `y:(int^2^2->C)->bool`] MLCOEFF_H1_EXACT_MIDDLE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_SMUL THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`p:C`; `q:C`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`ro:R ring`; `lm:C group#(R->C->C)`; `b:C->bool`; `unif:R`; `p:C`;
        `q:C`] MODULE_BASIS_SMUL_INJECTIVE) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `z:(int^2^2->C)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    EXISTS_TAC `z:(int^2^2->C)->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MLCOEFF_H1_MAP_SMUL THEN EXISTS_TAC `ro:R ring` THEN
    ASM_REWRITE_TAC[]]);;

let MLCOEFF_COEFF_RESTRICT_SCALARS = prove
 (`!(pl:R->A) N (H:int->bool) m (vm:B group#(A->B->B)) (rho:int^2^2->B->B).
        ml_h1_coeff N H m (restrict_scalars pl vm) rho =
        restrict_scalars pl (ml_h1_coeff N H m vm rho) /\
        (!l x. ml_hecke_coeff N H m (restrict_scalars pl vm) rho l x =
               ml_hecke_coeff N H m vm rho l x)`,
  REWRITE_TAC[ml_h1_coeff; ml_hecke_coeff; MLCOEFF_RESTRICT_SCALARS]);;

let ML_COEFF_REDUCE = prove
 (`!N (H:int->bool) m (ro:R ring) (k:A ring) (pl:R->A)
   (lm:C group#(R->C->C)) (rhol:int^2^2->C->C)
   (vm:B group#(A->B->B)) (rho:int^2^2->B->B) (u:C->B) (c:num->R)
   (sp:num->bool) (th:num+int->A) x.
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
     x IN group_carrier(FST(ml_h1_coeff N H m lm rhol)) /\
     ~(x = group_id(FST(ml_h1_coeff N H m lm rhol))) /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides N * m)
          ==> c l IN ring_carrier ro /\ pl(c l) = th(INL l) /\
              ml_hecke_coeff N H m lm rhol l x =
              SND(ml_h1_coeff N H m lm rhol) (c l) x)
     ==> ml_coeff_eigen N H m vm rho sp th`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "usm") (CONJUNCTS_THEN2 (LABEL_TAC "ueq")
         (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")))))))))))))))))) THEN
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
  (* H^1 of the lattice and its proper submodule zs. *)
  MP_TAC(ISPECL
   [`ro:R ring`; `N:num`; `H:int->bool`; `m:num`; `lm:C group#(R->C->C)`;
    `rhol:int^2^2->C->C`; `c:num->R`; `sp:num->bool`;
    `x:(int^2^2->C)->bool`] MLCOEFF_REDUCE_PROPER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPEC `l:num`) THEN
    MLCOEFF_ASM_REWRITE_TAC ["eig"] [] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zs:((int^2^2->C)->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zsm") (LABEL_TAC "zst"))))) THEN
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
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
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
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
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
(* The interface and the type invention setting as they were.                *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_coeff_saved_interface;;
type_invention_error := ml_aut_coeff_saved_tie;;
