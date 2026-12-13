(* ========================================================================= *)
(* Modularity lifting, the automorphic side: THE OPERATOR OF THE CENTRAL     *)
(* ELEMENT IS AN AUTOMORPHISM OF THE CORNER.                                 *)
(*                                                                           *)
(* The setting is that of FLT/ml_aut_cornermult_ln.ml: the level N, the      *)
(* corner C = es i0 (H^1(Gamma_0(N), O)) with its realization e of the       *)
(* localized cohomology Mo, a set LT of primes of line type, and an image    *)
(* ring (Ti, sT, eI) of the local Hecke algebra Th. Further: a finite set    *)
(* INs of primes q with q^2 | N and q = 1 mod p, with product m, so that     *)
(* N = N0 m^2 with N0 prime to m; a finite basis of Mo over Ti; a point piTi *)
(* of Ti over O whose kernel has a nonzero annihilator and whose system of   *)
(* eigenvalues is that of a newform of a level prime to m.                   *)
(*                                                                           *)
(* ML_XI_AUTOMORPHISM: the map x |-> es i0 (ml_xi_level O p N0 INs (e x)),   *)
(* read on Mo through e, is a bijection of Mo: for every y of Mo there is    *)
(* exactly one x of Mo with es i0 (ml_xi_level O p N0 INs (e x)) = e y.      *)
(* ML_XI_LEVEL_SPAN_INJECTIVE: for every ring homomorphism j of O into a     *)
(* field F the operator ml_xi_level F p N0 INs is injective on the span over *)
(* F of the changes of coefficients along j of the classes of the corner.    *)
(* ML_XI_LEVEL_POINT_INJECTIVE: the same for j = jf o hAp, Ap a ring over O  *)
(* (hAp) and F a field over Ap (jf), with the span written as in the         *)
(* theorems on the multiplicity at a point (ML_T1_CORNER_MULT): the span     *)
(* over F of the classes x |-> jf (hAp (y x)), y in the corner.              *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(* (1) ML_XI_LEVEL_OLD: over a field of characteristic 0, on the classes of  *)
(* the system of a newform of a level dividing N0 that every U_q, q in INs,  *)
(* kills, the operator is the scalar u = the product of the numbers          *)
(* CARD (ml_xi_units p q) * (q + 1): such a class is mlrsq_up of a class of  *)
(* the level without q (ML_XI_KER), there the operator of the prime q is     *)
(* the scalar (ML_XI_PRIME_UP), and the operator of the product is the       *)
(* composite of the operators of the primes (ML_XI_LEVEL). u is prime to p   *)
(* (MLXP_SCALAR_COPRIME: Cauchy's theorem in the units modulo q), so it is a *)
(* unit of O.                                                                *)
(* (2) For x in the part of Mo killed by the kernel of piTi the class e x,   *)
(* over the field of fractions of O, has the system of the newform of the    *)
(* point and is killed by the U_q, q in INs (MLHK_UQ_ZERO_AT_POINT);         *)
(* by (1) and the injectivity of the change of coefficients the operator is  *)
(* u on e x (MLXP_SCALAR_ON_PART).                                           *)
(* (3) X = e^-1 o es i0 o ml_xi_level o e commutes with the scalars of O and *)
(* with the T_l, l outside sp, which generate Ti: it is linear over Ti       *)
(* (MLXP_HOMOMORPHISM_GENERATED). For a <> 0 in the annihilator of the       *)
(* kernel of piTi, X = u on a Mo; so a (X - u) = 0, and by the basis of Mo   *)
(* over the local ring Ti the image of X - u lies in (the non-units) Mo      *)
(* (MLXP_KILLED_IN_NONUNITS). By Nakayama's lemma X is onto                  *)
(* (MLXP_UNIT_PART_SURJECTIVE).                                              *)
(* (4) Every element b of the operator algebra of the level N over O has a   *)
(* partner over F that agrees with b on the changes of coefficients          *)
(* (MLXP_OP_SUBALGEBRA_REPRESENT); with the partner E of es i0 the map       *)
(* E o ml_xi_level F is an endomorphism of the span of the corner over F     *)
(* that is onto by (3), hence injective (MLXP_SPAN_ONTO_INJECTIVE: a space   *)
(* of finite dimension). This gives ML_XI_LEVEL_SPAN_INJECTIVE, and at the   *)
(* field of fractions of O the injectivity of X (MLXP_SPAN_CORE; the change  *)
(* of coefficients to the field of fractions is injective).                  *)
(*                                                                           *)
(* Lemmas free of modular notions: MLXP_HOMOMORPHISM_GENERATED,              *)
(* MLXP_KILLED_IN_NONUNITS, MLXP_UNIT_PART_SURJECTIVE,                       *)
(* MLXP_SPAN_ONTO_INJECTIVE, MLXP_OP_SUBALGEBRA_REPRESENT,                   *)
(* MLXP_UNITS_CARD_COPRIME.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

(* The files that this file needs, in the order of a fresh load.             *)
let ml_aut_xi_positive_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_xi_up.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_xi_ker.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_xi_pos.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_cornermult_ln.ml";;

let ml_aut_xi_positive_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* The variant of prove that accepts hypotheses (it is prove when the files  *)
(* that this file needs bind only theorems without hypotheses).              *)
let mlxp_prove (tm,tac) =
  let th = TAC_PROOF(([],tm),tac) in
  let t' = concl th in
  if t' = tm then th else
  try EQ_MP (ALPHA t' tm) th
  with Failure _ -> failwith "mlxp_prove: wrong theorem";;

(* ========================================================================= *)
(* 1. GENERAL LEMMAS.                                                        *)
(* ========================================================================= *)

(* An additive map between two modules over a ring r that commutes with the  *)
(* scalars of a set of generators of r is a homomorphism of modules.         *)

let MLXP_HOMOMORPHISM_GENERATED = prove
 (`!(r:A ring) s (G:B group) (e:A->B->B) (H:C group) (e':A->C->C) f.
        ring_carrier(subring_generated r s) = ring_carrier r /\
        module r (G,e) /\ module r (H,e') /\
        group_homomorphism (G,H) f /\
        (!a x. a IN ring_carrier r /\ a IN s /\ x IN group_carrier G
               ==> f (e a x) = e' a (f x))
        ==> module_homomorphism r ((G,e),(H,e')) f`,
  REPEAT GEN_TAC THEN INTRO_TAC "gen mG mH fh gens" THEN
  ASM_REWRITE_TAC[module_homomorphism] THEN
  USE_THEN "fh" (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `\a:A. !x:B. x IN group_carrier G ==> (f:B->C) (e a x) = e' a (f x)`;
    `s:A->bool`] SUBRING_GENERATED_INDUCT_STRONG) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ALL_TAC; USE_THEN "gen" SUBST1_TAC THEN MESON_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "gens" (fun th -> MESON_TAC[th]);
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[RING_0];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[RING_1];
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MODULE_ASM_SIMP_TAC[RING_NEG];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[RING_ADD];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[RING_MUL]]);;

(* In a module with a finite basis over a local ring, an element killed by a *)
(* nonzero scalar lies in the product of the module with the ideal of the    *)
(* non-units: its coordinates are zero divisors.                             *)

let MLXP_KILLED_IN_NONUNITS = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) b a y.
        local_ring r /\ module r (G,e) /\ FINITE b /\
        module_basis r (G,e) b /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\
        y IN group_carrier G /\ e a y = group_id G
        ==> y IN module_ideal_product r (G,e)
                   {c | c IN ring_carrier r /\ ~ring_unit r c}
                   (group_carrier G)`,
  REPEAT GEN_TAC THEN INTRO_TAC "loc md fb bas ain anz yin kill" THEN
  USE_THEN "bas" (CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "span") o
    GEN_REWRITE_RULE I [module_basis]) THEN
  USE_THEN "ind" (CONJUNCTS_THEN2 (LABEL_TAC "bsub") (LABEL_TAC "indep") o
    GEN_REWRITE_RULE I [module_independent]) THEN
  USE_THEN "loc" (LABEL_TAC "nui" o
    GEN_REWRITE_RULE I [LOCAL_RING_IDEAL_NONUNITS]) THEN
  SUBGOAL_THEN `!v:B. v IN b ==> v IN group_carrier G` (LABEL_TAC "bin")
  THENL [USE_THEN "bsub" MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `\v:B. v`;
                 `b:B->bool`; `y:B`] MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL) THEN
  REWRITE_TAC[IMAGE_ID] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "yeq"))) THEN
  SUBGOAL_THEN `!v:B. v IN b ==> ring_mul r a ((c:B->A) v) = ring_0 r`
  (LABEL_TAC "ac0") THENL
   [USE_THEN "indep" (MP_TAC o SPECL
     [`b:B->bool`; `\v:B. ring_mul r (a:A) ((c:B->A) v)`]) THEN
    REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) a y` THEN CONJ_TAC THENL
     [ALL_TAC; USE_THEN "kill" ACCEPT_TAC] THEN
    USE_THEN "yeq" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`G:B group`; `G:B group`; `(e:A->B->B) a`; `b:B->bool`;
      `\v:B. (e:A->B->B) ((c:B->A) v) v`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
        ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
        ASM_SMT_TAC[MODULE_HOMOMORPHISM_SCALAR;
                      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM];
        ASM_SIMP_TAC[FINITE_RESTRICT];
        X_GEN_TAC `v:B` THEN DISCH_TAC THEN
        USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:B. v IN b ==> ~ring_unit r ((c:B->A) v)`
  (LABEL_TAC "cnu") THENL
   [X_GEN_TAC `v:B` THEN DISCH_TAC THEN REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "ac0" (MP_TAC o SPEC `v:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\z:A. ring_mul r z (w:A)`) THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_RID; RING_MUL_LZERO];
    ALL_TAC] THEN
  USE_THEN "yeq" SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_SUM THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `v:B` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* p (y / p) = y in an abelian group.                                        *)

let MLXP_ABELIAN_MUL_DIV = prove
 (`!G (p:A) y.
        abelian_group G /\ p IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G p (group_div G y p) = y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
  DISCH_THEN(MP_TAC o SPECL [`p:A`; `group_mul G y (group_inv G p):A`]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
               GROUP_MUL_RID]);;

(* An endomorphism f of a module with a finite basis over a local ring that  *)
(* is a unit scalar u on a G for one nonzero scalar a is onto: f - u maps G  *)
(* into (the non-units) G, and Nakayama's lemma applies to the image of f.   *)

let MLXP_UNIT_PART_SURJECTIVE = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) b f u a.
        local_ring r /\ module r (G,e) /\ FINITE b /\
        module_basis r (G,e) b /\
        module_homomorphism r ((G,e),(G,e)) f /\ ring_unit r u /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\
        (!x. x IN group_carrier G ==> f (e a x) = e u (e a x))
        ==> !y. y IN group_carrier G
                ==> ?x. x IN group_carrier G /\ f x = y`,
  REPEAT GEN_TAC THEN INTRO_TAC "loc md fb bas fh uu ain anz sc" THEN
  USE_THEN "fh" (LABEL_TAC "fin" o REWRITE_RULE[FST] o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  USE_THEN "uu" (LABEL_TAC "uin" o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  USE_THEN "md" (LABEL_TAC "ab" o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ABBREV_TAC
   `mg = module_ideal_product r (G:B group,e:A->B->B)
           {c | c IN ring_carrier r /\ ~ring_unit r c} (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) mg` (LABEL_TAC "msub")
  THENL
   [EXPAND_TAC "mg" THEN MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "msub" (LABEL_TAC "msg" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `!z:B. z IN mg ==> z IN group_carrier G` (LABEL_TAC "mcar")
  THENL
   [USE_THEN "msub" (MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G ==> group_div G (f x) (e (u:A) x) IN mg`
  (LABEL_TAC "dm") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:B->B) x IN group_carrier G /\ (e:A->B->B) u x IN group_carrier G /\
      e a x IN group_carrier G /\ e u (e a x) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "mg" THEN MATCH_MP_TAC MLXP_KILLED_IN_NONUNITS THEN
    MAP_EVERY EXISTS_TAC [`b:B->bool`; `a:A`] THEN
    ASM_SIMP_TAC[GROUP_DIV] THEN
    USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_DIV th]) THEN
    SUBGOAL_THEN
     `(e:A->B->B) a (f (x:B)) = e u (e a x) /\ e a (e u x) = e u (e a x)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `(f:B->B) ((e:A->B->B) a x)` THEN CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "fh" (fun th ->
            MATCH_MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_SMUL th)) THEN
          ASM_REWRITE_TAC[];
          USE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        USE_THEN "md" (fun th ->
          MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[GROUP_DIV_REFL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (f:B->B) (group_carrier G)`]
   MODULE_NAKAYAMA_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> X_GEN_TAC `y:B` THEN DISCH_TAC THEN MP_TAC th) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_BASIS_IMP_FINITELY_GENERATED THEN
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `f:B->B`] SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[group_image];
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x0:B. x0 IN group_carrier G /\ (e:A->B->B) u x0 = y`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(e:A->B->B) (ring_inv r u) y` THEN CONJ_TAC THENL
     [MODULE_ASM_SIMP_TAC[RING_INV];
      USE_THEN "md" (fun th -> ASM_SIMP_TAC
       [GSYM(MATCH_MP MODULE_MUL_SMUL th); RING_INV; RING_MUL_RINV;
        MATCH_MP MODULE_1_SMUL th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) x0 IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(f:B->B) x0`; `group_div G y ((f:B->B) x0)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "dm" (MP_TAC o SPEC `x0:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `group_div G y ((f:B->B) x0) = group_inv G (group_div G (f x0) y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_div; GROUP_INV_MUL; GROUP_INV_INV; GROUP_INV];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLXP_ABELIAN_MUL_DIV THEN
    ASM_REWRITE_TAC[]]);;

(* An endomorphism g of a finitely generated module over a field that maps   *)
(* a set s into its span and onto it (every element of s is the image of an *)
(* element of the span) is injective on the span of s.                       *)

let MLXP_SPAN_ONTO_INJECTIVE = prove
 (`!(k:A ring) (G:B group) (e:A->B->B) gf s.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        module_homomorphism k ((G,e),(G,e)) gf /\
        (!y. y IN group_carrier G /\ y IN s
             ==> gf y IN module_span k (G,e) s /\
                 ?x. x IN module_span k (G,e) s /\ gf x = y)
        ==> !z. z IN module_span k (G,e) s /\ gf z = group_id G
                ==> z = group_id G`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld md fg gh hyp" THEN
  ABBREV_TAC `sv = module_span (k:A ring) (G:B group,e:A->B->B) s` THEN
  SUBGOAL_THEN `submodule (k:A ring) (G:B group,e:A->B->B) sv`
  (LABEL_TAC "vs") THENL
   [EXPAND_TAC "sv" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    USE_THEN "md" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "vs" (LABEL_TAC "vsg" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "vsg" (LABEL_TAC "cw" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `module_homomorphism (k:A ring)
     ((subgroup_generated (G:B group) sv,(e:A->B->B)),
      (subgroup_generated G sv,e)) gf`
  (LABEL_TAC "gv") THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                   `gf:B->B`] MLCRP_SPAN_ENDOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "hyp" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (k:A ring) (subgroup_generated (G:B group) sv,(e:A->B->B))`
  (LABEL_TAC "vm") THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (k:A ring)
      (subgroup_generated (G:B group) sv,(e:A->B->B))`
  (LABEL_TAC "vfg") THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `sv:B->bool`]
      FINITELY_GENERATED_MODULE_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC FINITELY_GENERATED_MODULE_SUBMODULE THEN
    ASM_SIMP_TAC[FIELD_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (gf:B->B) sv = sv` (LABEL_TAC "onto") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "gv" (MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[FST];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                   `IMAGE (gf:B->B) sv`] MODULE_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`;
                     `(G:B group,e:A->B->B)`; `gf:B->B`; `sv:B->bool`]
        SUBMODULE_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      STRIP_TAC THEN USE_THEN "hyp" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated (G:B group) sv`;
                 `e:A->B->B`; `gf:B->B`]
    MODULE_ENDOMORPHISM_SURJECTIVE_IMP_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`z:B`; `group_id G:B`] th)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    USE_THEN "gh" (ACCEPT_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM)]);;

(* The operator algebra of a commuting family op on a module (W,e) over r,   *)
(* and a second module (W',e') over r' with operators op' and an additive    *)
(* map rho of W into W' that is semilinear along j and carries op to op':    *)
(* every element b of the operator algebra has a partner fb, an endomorphism *)
(* of (W',e') with fb o rho = rho o b.                                       *)

let MLXP_OP_SUBALGEBRA_REPRESENT = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:I->bool) (op:I->B->B)
    (r':C ring) (W':D group) (e':C->D->D) (op':I->D->D) (rho:B->D) (j:A->C).
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x)) /\
        module r' (W',e') /\ group_homomorphism (W,W') rho /\
        (!c. c IN ring_carrier r ==> j c IN ring_carrier r') /\
        (!c x. c IN ring_carrier r /\ x IN group_carrier W
               ==> rho (e c x) = e' (j c) (rho x)) /\
        (!gn. gn IN gens
              ==> module_homomorphism r' ((W',e'),(W',e')) (op' gn) /\
                  (!x. x IN group_carrier W
                       ==> op' gn (rho x) = rho (op gn x)))
        ==> !b. b IN ring_carrier
                      (cohcarrier_heckedata_op_subalgebra r (W,e) gens op)
                ==> ?fb. module_homomorphism r' ((W',e'),(W',e')) fb /\
                         (!x. x IN group_carrier W
                              ==> fb (rho x) = rho (b x))`,
  REPEAT GEN_TAC THEN INTRO_TAC "md oph opc md' rh jin sl gp" THEN
  USE_THEN "rh" (STRIP_ASSUME_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:I->bool`;
                 `op:I->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MLCM_LABELS
   ["a0"; "a1"; "aneg"; "aadd"; "asub"; "amul"; "ain"; "ahom"; "asc";
    "agen"]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:I->bool`; `op:I->B->B`;
    `\b:B->B. ?fb:D->D.
        module_homomorphism (r':C ring) ((W',e'),(W',e')) fb /\
        (!x:B. x IN group_carrier W ==> fb ((rho:B->D) x) = rho (b x))`]
    MLRCOMB_OP_SUBALGEBRA_INDUCT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `gn:I` THEN DISCH_TAC THEN EXISTS_TAC `(op':I->D->D) gn` THEN
    REMOVE_THEN "gp" (MP_TAC o SPEC `gn:I`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    EXISTS_TAC `(e':C->D->D) ((j:A->C) c)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RESTRICTION]];
    EXISTS_TAC `(e':C->D->D) (ring_0 r')` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[RING_0];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[]];
    EXISTS_TAC `\z:D. z` THEN REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `b:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bc")
     (X_CHOOSE_THEN `fb:D->D` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC
     `\z:D. (e':C->D->D) (ring_neg r' (ring_1 r')) ((fb:D->D) z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `(W':D group,e':C->D->D)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
      ASM_SIMP_TAC[RING_NEG; RING_1];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(b:B->B) x IN group_carrier W` ASSUME_TAC THENL
       [USE_THEN "ain" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MODULE_ASM_SIMP_TAC[RING_NEG; RING_1]];
    MAP_EVERY X_GEN_TAC [`a:B->B`; `b:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
     (LABEL_TAC "bc") (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `f1:D->D` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `f2:D->D` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `\z:D. group_mul W' ((f1:D->D) z) (f2 z)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_MUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(a:B->B) x IN group_carrier W /\ (b:B->B) x IN group_carrier W`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "ain" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`a:B->B`; `b:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ac") (CONJUNCTS_THEN2
     (LABEL_TAC "bc") (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `f1:D->D` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `f2:D->D` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `\z:D. (f1:D->D) ((f2:D->D) z)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `(W':D group,e':C->D->D)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(b:B->B) x IN group_carrier W` ASSUME_TAC THENL
       [USE_THEN "ain" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]]]);;

(* A product along a list without repetitions, and along list_of_set.        *)

let MLXP_ITLIST_NPRODUCT = prove
 (`!(f:A->num) l.
        LENGTH l = CARD(set_of_list l)
        ==> ITLIST (\q n. f q * n) l 1 = nproduct (set_of_list l) f`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ITLIST; set_of_list; NPRODUCT_CLAUSES] THEN
  SIMP_TAC[NPRODUCT_CLAUSES; CARD_CLAUSES; FINITE_SET_OF_LIST; LENGTH] THEN
  COND_CASES_TAC THENL
   [DISCH_TAC THEN MP_TAC(ISPEC `t:A list` CARD_SET_OF_LIST_LE) THEN
    POP_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`];
    REWRITE_TAC[SUC_INJ] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
    REFL_TAC]);;

let MLXP_ITLIST_LIST_OF_SET = prove
 (`!(f:A->num) s.
        FINITE s
        ==> ITLIST (\q n. f q * n) (list_of_set s) 1 = nproduct s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->num`; `list_of_set (s:A->bool)`]
    MLXP_ITLIST_NPRODUCT) THEN
  ASM_SIMP_TAC[LIST_OF_SET_PROPERTIES]);;

(* ========================================================================= *)
(* 2. THE SCALAR. The units modulo q of order prime to p are a group whose   *)
(* order is prime to p (Cauchy's theorem); for q = 1 mod p and p odd the     *)
(* product of the numbers CARD (ml_xi_units p q) * (q + 1) is prime to p.    *)
(* ========================================================================= *)

let MLXP_UNITS_CARD_COPRIME = prove
 (`!p q. prime p /\ prime q ==> coprime(CARD(ml_xi_units p q),p)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  ASSUME_TAC(SPECL [`p:num`; `q:num`] ML_XI_UNITS_SUBGROUP) THEN
  SUBGOAL_THEN `FINITE(ml_xi_units p q)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(integer_mod_ring q)` THEN CONJ_TAC THENL
     [REWRITE_TAC[FINITE_INTEGER_MOD_RING] THEN ASM_MESON_TAC[PRIME_0];
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      REWRITE_TAC[UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
      MESON_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group(integer_mod_ring q)) (ml_xi_units p q)`;
    `p:num`] CAUCHY_GROUP_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ml_xi_units; cohcarrier_tw_units; IN_ELIM_THM; IN_SING;
              FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`unit_group(integer_mod_ring q)`; `x:int`; `c:num`]
    GROUP_POW_EQ_ID) THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW; INTEGER_MOD_RING_POW; UNIT_GROUP;
                  INTEGER_MOD_RING; INT_REM_EQ] THEN
  ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_SYM]);;

let MLXP_SCALAR_COPRIME = prove
 (`!p sq. prime p /\ ~(p = 2) /\ FINITE sq /\
          (!q. q IN sq ==> prime q /\ (q == 1) (mod p))
          ==> coprime(nproduct sq (\q. CARD(ml_xi_units p q) * (q + 1)),p)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `q:num` THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
  MATCH_MP_TAC GL2_AFFINE_SUM_OLD_COPRIME THEN
  ASM_MESON_TAC[PRIME_ODD; MLXP_UNITS_CARD_COPRIME]);;

(* ========================================================================= *)
(* 3. THE OPERATOR ON THE OLD PART (over a field of characteristic 0 with    *)
(* the system of a newform). One prime: the operator of the prime q is       *)
(* linear, and on a class of the system at the level M q^2 that U_q kills it *)
(* is the scalar CARD (ml_xi_units p q) * (q + 1).                           *)
(* ========================================================================= *)

let MLXP_PRIME_HOMOMORPHISM = mlxp_prove
 (`!(k:A ring) p M q.
     ~(M = 0) /\ prime q /\ ~(q divides M)
     ==> module_homomorphism k
          (cohcarrier_h1 (M * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
             (ring_module k),
           cohcarrier_h1 (M * q EXP 2)
             (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
             (ring_module k))
          (ml_xi_prime k p M q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_xi_prime] THEN
  MP_TAC(ISPECL
   [`M:num`; `q:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `k:A ring`; `ml_xi_elt (k:A ring) p q`]
   ML_XI_OP_CLAUSES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MG_S_PAIRS_TORUS; ML_XI_ELT_HOMOMORPHISM] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ASM_MESON_TAC[PRIME_COPRIME_EQ]];
    SIMP_TAC[]]);;

let MLXP_PRIME_OLD = mlxp_prove
 (`!(rk:K ring) p M q sp c M0 f0 e z.
     ml_xi_system rk M sp c M0 f0 e /\ prime q /\ ~(q divides M) /\
     q IN sp /\ z IN ml_xi_part rk (M * q EXP 2) sp c /\
     cohcarrier_hecke_t (M * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
       q (ring_module rk) z =
     group_id(FST(cohcarrier_h1 (M * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
       (ring_module rk)))
     ==> ml_xi_prime rk p M q z =
         SND(cohcarrier_h1 (M * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
              (ring_module rk))
          (ring_of_num rk (CARD(ml_xi_units p q) * (q + 1))) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `M:num`; `q:num`; `sp:num->bool`; `c:num->K`; `M0:num`;
    `f0:complex->complex`; `e:complex->K`] ML_XI_KER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->K` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int^2^2->K`
   (CONJUNCTS_THEN2 (LABEL_TAC "yp") (SUBST_ALL_TAC o SYM))) THEN
  MP_TAC(ISPECL [`rk:K ring`; `p:num`; `M:num`; `q:num`; `y:int^2^2->K`]
    ML_XI_PRIME_UP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ml_xi_system]) THEN
    SIMP_TAC[];
    MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN USE_THEN "yp" MP_TAC THEN
    REWRITE_TAC[ml_xi_part; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let MLXP_PRIME_OLD_SMUL = mlxp_prove
 (`!(rk:K ring) p M q sp c M0 f0 e z s.
     ml_xi_system rk M sp c M0 f0 e /\ prime q /\ ~(q divides M) /\
     q IN sp /\ z IN ml_xi_part rk (M * q EXP 2) sp c /\
     cohcarrier_hecke_t (M * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
       q (ring_module rk) z =
     group_id(FST(cohcarrier_h1 (M * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
       (ring_module rk))) /\
     s IN ring_carrier rk
     ==> ml_xi_prime rk p M q
          (SND(cohcarrier_h1 (M * q EXP 2)
                (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
                (ring_module rk)) s z) =
         SND(cohcarrier_h1 (M * q EXP 2)
              (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
              (ring_module rk))
          (ring_mul rk (ring_of_num rk (CARD(ml_xi_units p q) * (q + 1))) s)
          z`,
  REPEAT GEN_TAC THEN INTRO_TAC "sys pq qm qs zp uq sin" THEN
  SUBGOAL_THEN `~(M = 0)` (LABEL_TAC "m0") THENL
   [USE_THEN "sys" (MP_TAC o GEN_REWRITE_RULE I [ml_xi_system]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `p:num`; `M:num`; `q:num`; `sp:num->bool`; `c:num->K`;
    `M0:num`; `f0:complex->complex`; `e:complex->K`; `z:int^2^2->K`]
   MLXP_PRIME_OLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "old")] THEN
  MP_TAC(ISPECL [`rk:K ring`; `p:num`; `M:num`; `q:num`]
    MLXP_PRIME_HOMOMORPHISM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lin" o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN]) THEN
  MP_TAC(ISPECL
   [`M * q EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (M * q EXP 2)))`;
    `rk:K ring`] MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(LABEL_TAC "md" o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `(z:int^2^2->K) IN group_carrier(FST(cohcarrier_h1 (M * q EXP 2)
       (group_carrier(unit_group(integer_mod_ring (M * q EXP 2))))
       (ring_module rk)))`
  (LABEL_TAC "zc") THENL
   [MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN USE_THEN "zp" MP_TAC THEN
    REWRITE_TAC[ml_xi_part; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "lin" (fun th -> USE_THEN "sin" (fun s -> USE_THEN "zc" (fun zc ->
    SUBST1_TAC(MATCH_MP th (CONJ s zc))))) THEN
  USE_THEN "old" SUBST1_TAC THEN
  USE_THEN "md" (fun th -> USE_THEN "sin" (fun s -> USE_THEN "zc" (fun zc ->
    SUBST1_TAC(MATCH_MP (MATCH_MP MODULE_MUL_SMUL th)
      (CONJ (ISPECL [`rk:K ring`; `CARD(ml_xi_units p q) * (q + 1)`]
              RING_OF_NUM) (CONJ s zc))) THEN
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th) THEN
    REWRITE_TAC[s; zc; RING_OF_NUM]))));;

(* The product: on a class of the system of a newform of a level dividing N  *)
(* that every U_q, q in sq, kills, the operator of the product of sq is the  *)
(* product of the scalars. (The level L = N m^2 is a variable.)              *)

let ML_XI_LEVEL_OLD = mlxp_prove
 (`!(rk:K ring) p N sq L sp c M0 f0 e z.
     N * nproduct sq (\r. r) EXP 2 = L /\
     ml_xi_system rk L sp c M0 f0 e /\ M0 divides N /\ FINITE sq /\
     (!r. r IN sq ==> prime r /\ ~(r divides N)) /\
     z IN ml_xi_part rk L sp c /\
     (!q. q IN sq
          ==> cohcarrier_hecke_t L
                (group_carrier(unit_group(integer_mod_ring L)))
                q (ring_module rk) z =
              group_id(FST(cohcarrier_h1 L
                (group_carrier(unit_group(integer_mod_ring L)))
                (ring_module rk))))
     ==> ml_xi_level rk p N sq z =
         SND(cohcarrier_h1 L (group_carrier(unit_group(integer_mod_ring L)))
              (ring_module rk))
          (ring_of_num rk
            (nproduct sq (\q. CARD(ml_xi_units p q) * (q + 1)))) z`,
  REPEAT GEN_TAC THEN INTRO_TAC "lev sys m0 fin pr zp uq" THEN
  USE_THEN "sys" (MLCM_LABELS
    ["l0"; "fsp"; "prL"; "fld"; "ch0"; "m0L"; "nf"; "q1"; "ne"; "emono";
     "ec"] o GEN_REWRITE_RULE I [ml_xi_system]) THEN
  SUBGOAL_THEN `~(N = 0)` (LABEL_TAC "n0") THENL
   [USE_THEN "l0" MP_TAC THEN USE_THEN "lev" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`; `rk:K ring`]
   MLDM_H1_FACTS) THEN
  REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(LABEL_TAC "md" o GEN_REWRITE_RULE RAND_CONV [GSYM PAIR] o
    CONJUNCT1) THEN
  SUBGOAL_THEN
   `(z:int^2^2->K) IN group_carrier(FST(cohcarrier_h1 L
       (group_carrier(unit_group(integer_mod_ring L))) (ring_module rk)))`
  (LABEL_TAC "zc") THENL
   [MATCH_MP_TAC MLT1_PARABOLIC_IN_H1 THEN USE_THEN "zp" MP_TAC THEN
    REWRITE_TAC[ml_xi_part; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `sq:num->bool`; `rk:K ring`; `p:num`]
    ML_XI_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->K` o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\q:num. CARD(ml_xi_units p q) * (q + 1)`; `sq:num->bool`]
    MLXP_ITLIST_LIST_OF_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!l. (!q. MEM q l ==> q IN sq)
        ==> ITLIST
             (\q w. ml_xi_prime rk p
                     (N * nproduct (sq DELETE q) (\r. r) EXP 2) q w)
             l (z:int^2^2->K) =
            SND(cohcarrier_h1 L
                 (group_carrier(unit_group(integer_mod_ring L)))
                 (ring_module rk))
             (ring_of_num rk
               (ITLIST (\q n. (CARD(ml_xi_units p q) * (q + 1)) * n) l 1))
             z`
  (fun th -> MATCH_MP_TAC th THEN ASM_SIMP_TAC[MEM_LIST_OF_SET]) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; MEM] THENL
   [REWRITE_TAC[RING_OF_NUM_1] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL th)) THEN
    USE_THEN "zc" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(h:num) IN sq /\ (!q. MEM q t ==> q IN sq)`
  (CONJUNCTS_THEN2 (LABEL_TAC "hs") (LABEL_TAC "ts")) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  USE_THEN "ts" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "uq" (fun th -> USE_THEN "hs" (fun hs ->
    LABEL_TAC "uh" (MATCH_MP th hs))) THEN
  MP_TAC(SPECL [`N:num`; `sq:num->bool`; `h:num`] MLXI_COORD_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MLCM_LABELS
   ["a1"; "a2"; "a3"; "a4"; "a5"; "a6"; "a7"; "a8"; "a9"; "a10"; "a11";
    "a12"]) THEN
  USE_THEN "lev" (fun lev ->
    REMOVE_THEN "a10" (LABEL_TAC "eqL" o C TRANS lev)) THEN
  SUBGOAL_THEN
   `ml_xi_system (rk:K ring) (N * nproduct (sq DELETE h) (\r. r) EXP 2) sp
      (c:num->K) M0 f0 (e:complex->K)`
  (LABEL_TAC "sysh") THENL
   [REWRITE_TAC[ml_xi_system] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `r:num` THEN STRIP_TAC THEN USE_THEN "prL" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "eqL" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIVIDES_RMUL THEN USE_THEN "m0" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:K ring`; `p:num`; `N * nproduct (sq DELETE h) (\r. r) EXP 2`;
    `h:num`; `sp:num->bool`; `c:num->K`; `M0:num`; `f0:complex->complex`;
    `e:complex->K`; `z:int^2^2->K`;
    `ring_of_num (rk:K ring)
      (ITLIST (\q n. (CARD(ml_xi_units p q) * (q + 1)) * n) t 1)`]
   MLXP_PRIME_OLD_SMUL) THEN
  USE_THEN "eqL" (fun th -> REWRITE_TAC[th]) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ];
      USE_THEN "prL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "eqL" (SUBST1_TAC o SYM) THEN REWRITE_TAC[EXP_2] THEN
      CONV_TAC NUMBER_RULE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL]]);;

(* ========================================================================= *)
(* 4. LEMMAS FOR THE CORNER. On the part of a module killed by the kernel of *)
(* a point pt of a ring Tr over O with a section h, every a of Tr acts as    *)
(* the scalar pt a; the level N0 of N = N0 m^2; the change of coefficients   *)
(* along a ring homomorphism.                                                *)
(* ========================================================================= *)

let MLXP_KERNEL_PART_SCALAR = prove
 (`!(Tr:A ring) (O:B ring) pt h (G:C group) (e:A->C->C) a x.
        ring_homomorphism (Tr,O) pt /\ ring_homomorphism (O,Tr) h /\
        (!c. c IN ring_carrier O ==> pt (h c) = c) /\
        module Tr (G,e) /\ a IN ring_carrier Tr /\ x IN group_carrier G /\
        (!b. b IN ring_kernel (Tr,O) pt ==> e b x = group_id G)
        ==> e a x = e (h (pt a)) x`,
  REPEAT GEN_TAC THEN INTRO_TAC "ph hh sec md ain xin kill" THEN
  SUBGOAL_THEN
   `(pt:A->B) a IN ring_carrier O /\ (h:B->A) (pt a) IN ring_carrier Tr`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  USE_THEN "kill" (MP_TAC o SPEC `ring_sub Tr a ((h:B->A) (pt a))`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN USE_THEN "ph" (fun th ->
      ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB th;
                   RING_SUB_REFL]);
    ALL_TAC] THEN
  USE_THEN "md" (fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SUB_SMUL th]) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
  MODULE_ASM_SIMP_TAC[]);;

let MLXP_INSERT_LEVEL = prove
 (`!N N0 (sq:num->bool).
        ~(N = 0) /\ FINITE sq /\
        (!q. q IN sq ==> prime q /\ ~(q EXP 3 divides N)) /\
        N0 * nproduct sq (\r. r) EXP 2 = N
        ==> ~(N0 = 0) /\ (!r. r IN sq ==> prime r /\ ~(r divides N0))`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 fin pr lev" THEN CONJ_TAC THENL
   [USE_THEN "n0" MP_TAC THEN USE_THEN "lev" (SUBST1_TAC o SYM) THEN
    SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
    ALL_TAC] THEN
  X_GEN_TAC `r:num` THEN DISCH_THEN(LABEL_TAC "rs") THEN
  USE_THEN "pr" (fun th -> USE_THEN "rs" (fun rs ->
    STRIP_ASSUME_TAC(MATCH_MP th rs))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "pr" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `r:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN UNDISCH_TAC `~(r EXP 3 divides N)` THEN REWRITE_TAC[] THEN
  USE_THEN "lev" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `r EXP 3 = r * r * r`; EXP_2] THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE);;

(* The change of coefficients along a ring homomorphism j of O into F' on    *)
(* the classes of Gamma_0(L): additive, semilinear, and compatible with the  *)
(* operators of the generators of the level L.                               *)

let MLXP_CAST_FACTS = prove
 (`!(O:A ring) (F':B ring) (j:A->B) L (sp:num->bool).
        ring_homomorphism (O,F') j /\ ~(L = 0)
        ==> group_homomorphism
             (FST(cohcarrier_h1 L
                   (group_carrier(unit_group(integer_mod_ring L)))
                   (ring_module O)),
              FST(cohcarrier_h1 L
                   (group_carrier(unit_group(integer_mod_ring L)))
                   (ring_module F')))
             (cohcarrier_coeff_map L
               (group_carrier(unit_group(integer_mod_ring L))) j) /\
            (!c f. c IN ring_carrier O /\
                   f IN group_carrier(FST(cohcarrier_h1 L
                     (group_carrier(unit_group(integer_mod_ring L)))
                     (ring_module O)))
                   ==> cohcarrier_coeff_map L
                         (group_carrier(unit_group(integer_mod_ring L))) j
                         (SND(cohcarrier_h1 L
                           (group_carrier(unit_group(integer_mod_ring L)))
                           (ring_module O)) c f) =
                       SND(cohcarrier_h1 L
                           (group_carrier(unit_group(integer_mod_ring L)))
                           (ring_module F')) (j c)
                        (cohcarrier_coeff_map L
                          (group_carrier(unit_group(integer_mod_ring L)))
                          j f)) /\
            (!gn f. gn IN cohcarrier_gens L sp /\
                    f IN group_carrier(FST(cohcarrier_h1 L
                      (group_carrier(unit_group(integer_mod_ring L)))
                      (ring_module O)))
                    ==> cohcarrier_op_family L
                          (group_carrier(unit_group(integer_mod_ring L)))
                          (ring_module F') gn
                          (cohcarrier_coeff_map L
                            (group_carrier(unit_group(integer_mod_ring L)))
                            j f) =
                        cohcarrier_coeff_map L
                          (group_carrier(unit_group(integer_mod_ring L))) j
                          (cohcarrier_op_family L
                            (group_carrier(unit_group(integer_mod_ring L)))
                            (ring_module O) gn f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(ISPEC `unit_group(integer_mod_ring L)` CARRIER_SUBGROUP_OF) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`O:A ring`; `F':B ring`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN ASM_REWRITE_TAC[ring_module; FST];
    MAP_EVERY X_GEN_TAC [`c:A`; `f:int^2^2->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_SMUL THEN EXISTS_TAC `O:A ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    REWRITE_TAC[ring_module; FST; SND; RING_ADDITIVE_GROUP] THEN
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_homomorphism (O:A ring,F':B ring) j` THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`gn:num+int`; `f:int^2^2->A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MLLIFT_COEFF_MAP_OP_FAMILY THEN
    MAP_EVERY EXISTS_TAC [`O:A ring`; `F':B ring`; `sp:num->bool`] THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
    ASM_REWRITE_TAC[ring_module; FST]]);;

(* ========================================================================= *)
(* 5. THE STATEMENTS. The 23 variables and the 52 hypotheses: the corner of  *)
(* a level with primes of line type (FLT/ml_aut_cornermult_ln.ml), the       *)
(* set INs, the image ring with a finite basis of Mo over it, and a point    *)
(* piTi of the image ring over O with a nonzero annihilator of its kernel    *)
(* and the system of a newform of a level prime to the product of INs. The   *)
(* level is N = N0 m^2, m the product of INs.                                *)
(* ========================================================================= *)

let mlxp_ins = `INs:num->bool`;;
let mlxp_n0 = `N0:num`;;
let mlxp_vars = butlast mlcl_cvs @ [mlcl_ltv; mlxp_ins] @ mlcl_img_vars;;
let mlxp_fr = `Fr:F ring`;;
let mlxp_jf = mk_var("jf",mk_fun_ty mlcl_tyo `:F`);;
let mlxp_ctx = mlxp_vars @ [mlxp_n0; mlxp_fr; mlxp_jf];;
let mlxp_parse (s:string) = mlcm_parse_ctx mlxp_ctx s;;
let mlxp_inset =
 [mlxp_parse "FINITE INs";
  mlxp_parse ("!q. q IN INs ==> prime q /\\ q EXP 2 divides N /\\ " ^
              "(q == 1) (mod p)")];;
let mlxp_block =
  mlxp_parse ("?b. FINITE b /\\ module_basis Ti (" ^ mlcm_s_mo ^ ",eI) b");;
let mlxp_ann = mlxp_parse
 ("~(IMAGE piTi {a | a IN ring_carrier Ti /\\ " ^
  "!b. b IN ring_kernel (Ti,O) piTi ==> ring_mul Ti a b = ring_0 Ti} = " ^
  "{ring_0 O})");;
let mlxp_newp = mlxp_parse
 ("?M0 f0 e0. M0 divides N /\\ coprime(M0,nproduct INs (\\q. q)) /\\ " ^
  "newform M0 2 f0 /\\ qcoefficient (&1) f0 1 = Cx(&1) /\\ " ^
  "gamma0_normalized_eigenform M0 2 f0 /\\ " ^
  "ring_monomorphism (subring_generated complex_ring " ^
  "{qcoefficient (&1) f0 l | l | prime l /\\ ~(l divides M0) /\\ " ^
  "~(l IN sp)},O) " ^
  "e0 /\\ (!l. prime l /\\ ~(l IN sp) ==> e0 (qcoefficient (&1) f0 l) = " ^
  "piTi (sT (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")))");;
let mlxp_hyps =
  mlcl_core_ln @ mlxp_inset @ mlcl_img @ [mlxp_block] @ mlcl_pti @
  [mlxp_ann; mlxp_newp];;
if not(length mlxp_vars = 23 && length mlxp_hyps = 52)
then failwith "mlxp: the shape of the statements" else ();;
let mlxp_lev = mlxp_parse "N0 * nproduct INs (\\r. r) EXP 2 = N";;
let mlxp_fof = mlxp_parse "field_of_fractions (O,Fr) jf";;
let mlxp_labs =
  mlcm_fin_labs @ mlcm_ant0_labs @ ["L1"; "L2"; "L3"; "LT"] @
  mlcm_corner_labs @
  ["insf"; "insp"; "sepi"; "sker"; "seI"; "blk"; "pthom"; "ptstr"; "ann";
   "newp"];;

(* Texts of subterms: the part of Mo killed by the kernel of the point, the  *)
(* value of the point at T_l, the change of coefficients along jf, the       *)
(* scalar.                                                                   *)
let mlxp_s_kill x =
  "(!a. a IN ring_kernel (Ti,O) piTi ==> eI a " ^ x ^ " = group_id " ^
  mlcm_s_mo ^ ")";;
let mlxp_s_cl = "(piTi (sT (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")))";;
let mlxp_s_cast = "(cohcarrier_coeff_map N " ^ mlcm_s_top ^ " jf)";;
let mlxp_s_u =
  "(nproduct INs (\\q. CARD (ml_xi_units p q) * (q + 1)))";;
let mlxp_s_xi a = "(ml_xi_level " ^ a ^ " p N0 INs)";;

(* ========================================================================= *)
(* 6. THE PART OF THE POINT. For x in the part of Mo killed by the kernel of *)
(* piTi the class e x is an eigenclass of T_l, l outside sp, with the value  *)
(* of the point (MLXP_PART_EIGEN).                                           *)
(* ========================================================================= *)

(* The elements T_l of the local algebra, l a prime outside sp.              *)
let mlxp_tlc_tac : tactic =
  MLCM_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> " ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^
    " IN ring_carrier " ^ mlcm_s_th] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "tlc")) THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `gamma0_hecke_algebra N sp` THEN
    CONJ_TAC THENL [USE_THEN "pjhom" ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
    USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let mlxp_eigen_tm =
  let vs = butlast mlcl_cvs @ [mlcl_ltv] @ mlcl_img_vars in
  list_mk_forall(vs,
    mk_imp(list_mk_conj(mlcl_core_ln @ mlcl_img @ mlcl_pti),
      mlcm_parse_ctx vs
       ("!x l. x IN group_carrier " ^ mlcm_s_mo ^ " /\\ " ^
        mlxp_s_kill "x" ^ " /\\ prime l /\\ ~(l IN sp) " ^
        "==> cohcarrier_hecke_t N " ^ mlcm_s_top ^
        " l (ring_module O) (e x) = SND " ^ mlcm_s_h1 "O" ^ " " ^
        mlxp_s_cl ^ " (e x)")));;

let MLXP_PART_EIGEN = mlxp_prove
 (mlxp_eigen_tm,
  mlcl_r_tac_1 mlcl_lab_rank THEN mlxp_tlc_tac THEN
  MLCM_CTX_TAC ["x IN group_carrier " ^ mlcm_s_mo; "l:num"] (fun us ->
    MAP_EVERY X_GEN_TAC [rand(rator(el 0 us)); el 1 us]) THEN
  DISCH_THEN(MLCM_LABELS ["xin"; "xk"; "lp"; "ls"]) THEN
  MLCM_USE ["tlc"; "lp"; "ls"] (fun ths ->
    LABEL_TAC "tlin" (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLCM_USE ["eTl"; "lp"; "ls"; "xin"] (fun ths ->
    SUBST1_TAC(SYM(MATCH_MP (el 0 ths)
      (CONJ (el 1 ths) (CONJ (el 2 ths) (el 3 ths)))))) THEN
  MLCM_USE ["seI"; "tlin"; "xin"] (fun ths ->
    SUBST1_TAC(SYM(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))) THEN
  MLCM_USE ["shom"; "tlin"] (fun ths -> LABEL_TAC "stin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_CTX_TAC
   ["Ti"; "O"; "piTi"; mlcl_s_hti; mlcm_s_mo; "eI";
    "sT (" ^ mlcm_s_pj ^ " " ^ mlcm_s_tl ^ ")"; "x"] (fun ts ->
    MP_TAC(BETA_RULE(ISPECL ts MLXP_KERNEL_PART_SCALAR))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN SUBST1_TAC] THEN
  MLCM_USE ["pthom"; "stin"] (fun ths -> LABEL_TAC "clin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_USE ["hthom"; "clin"] (fun ths -> LABEL_TAC "hcin"
    (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (end_itlist CONJ ths))) THEN
  MLCM_USE ["seI"; "hcin"; "xin"] (fun ths ->
    SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLCM_USE ["elin"; "clin"; "xin"] (fun ths ->
    ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))));;

(* For a field of fractions (Fr, jf) of O and x in the part of the point:    *)
(* the class of e x over Fr is parabolic, has the system of the point, and   *)
(* is killed by U_q, q in INs (MLHK_UQ_ZERO_AT_POINT at the ring O itself,   *)
(* with the newform of the point).                                           *)

let mlxp_partuq_tm =
  list_mk_forall(mlxp_vars @ [mlxp_fr; mlxp_jf],
    mk_imp(list_mk_conj(mlxp_hyps @ [mlxp_fof]),
      mlxp_parse
       ("!x. x IN group_carrier " ^ mlcm_s_mo ^ " /\\ " ^
        mlxp_s_kill "x" ^ " ==> " ^ mlxp_s_cast ^
        " (e x) IN period_parabolic_homs (cohcarrier_gamma_h N " ^
        mlcm_s_top ^ ") (ring_module Fr) /\\ " ^
        "(!l. prime l /\\ ~(l IN sp) ==> cohcarrier_hecke_t N " ^
        mlcm_s_top ^ " l (ring_module Fr) (" ^ mlxp_s_cast ^
        " (e x)) = SND " ^ mlcm_s_h1 "Fr" ^ " (jf " ^ mlxp_s_cl ^ ") (" ^
        mlxp_s_cast ^ " (e x))) /\\ " ^
        "(!q. q IN INs ==> cohcarrier_hecke_t N " ^ mlcm_s_top ^
        " q (ring_module Fr) (" ^ mlxp_s_cast ^
        " (e x)) = group_id (FST " ^ mlcm_s_h1 "Fr" ^ "))")));;

(* The setting with a field of fractions: jf, the change of coefficients     *)
(* ("cgh", "csm", "cop"; "cinj", "cpar2", "ctl", "cup"), a class e x of the  *)
(* part ("xin", "xk", "exc", "exh").                                         *)
let mlxp_frac_tac (labs:string list) : tactic =
  mlcl_r_tac_1 labs THEN mlxp_tlc_tac THEN
  USE_THEN "fof" (MLCM_LABELS ["fdom"; "ffld"; "jmono"; "jhom"] o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MLCM_CTX_TAC ["O"; "Fr"; "jf"; "N"; "sp"] (fun ts ->
    MP_TAC(ISPECL ts MLXP_CAST_FACTS)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(MLCM_LABELS ["cgh"; "csm"; "cop"])] THEN
  MLCM_CTX_TAC ["O"; "Fr"; "jf"; "N"] (fun ts ->
    MP_TAC(ISPECL ts MLXI_COEFF_MAP_FRACTIONS)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC;
    DISCH_THEN(MLCM_LABELS ["cinj"; "cpar2"; "ctl"; "cup"])] THEN
  MLCM_USE ["csub"] (fun ths -> LABEL_TAC "csubs"
    (REWRITE_RULE[SUBSET] (MATCH_MP MLRC_SUBMODULE_SUBSET (hd ths))));;

let mlxp_x_tac : tactic =
  MLCM_CTX_TAC ["x IN group_carrier " ^ mlcm_s_mo] (fun us ->
    X_GEN_TAC (rand(rator(hd us)))) THEN
  DISCH_THEN(MLCM_LABELS ["xin"; "xk"]) THEN
  MLCM_USE ["ein"; "xin"] (fun ths ->
    LABEL_TAC "exc" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["csubs"; "exc"] (fun ths ->
    LABEL_TAC "exh" (MATCH_MP (el 0 ths) (el 1 ths)));;

let MLXP_PART_UQ = mlxp_prove
 (mlxp_partuq_tm,
  mlxp_frac_tac (mlxp_labs @ ["fof"]) THEN mlxp_x_tac THEN
  CONJ_TAC THENL
   [MLCM_USE ["cpar2"; "exh"; "cpar"; "exc"] (fun ths ->
      let iff = MATCH_MP (el 0 ths) (el 1 ths) in
      let ino = MATCH_MP (REWRITE_RULE[SUBSET] (el 2 ths)) (el 3 ths) in
      ACCEPT_TAC(EQ_MP (SYM iff) ino));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["!l. prime l /\\ ~(l IN sp) ==> cohcarrier_hecke_t N " ^ mlcm_s_top ^
    " l (ring_module Fr) (" ^ mlxp_s_cast ^ " (e x)) = SND " ^
    mlcm_s_h1 "Fr" ^ " (jf " ^ mlxp_s_cl ^ ") (" ^ mlxp_s_cast ^ " (e x))"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "eig")) THENL
   [X_GEN_TAC `l:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ls")) THEN
    MLCM_USE ["ctl"; "lp"; "exh"] (fun ths ->
      SUBST1_TAC(SYM(MATCH_MP (el 0 ths)
        (CONJ (MATCH_MP PRIME_IMP_NZ (el 1 ths)) (el 2 ths))))) THEN
    MLCM_CTX_TAC ["LT"; "Ti"; "sT"; "eI"; "piTi"] (fun ts ->
      MP_TAC(SPECL (mlcm_v17 @ ts) MLXP_PART_EIGEN)) THEN
    ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MLCM_USE ["xin"; "xk"; "lp"; "ls"] (fun ths ->
      SUBST1_TAC(MATCH_MP th (end_itlist CONJ ths)))) THEN
    MLCM_USE ["csm"; "exh"; "pthom"; "shom"; "tlc"; "lp"; "ls"] (fun ths ->
      let tlin = MATCH_MP (el 4 ths) (CONJ (el 5 ths) (el 6 ths)) in
      let stin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 3 ths) tlin) in
      let clin = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 2 ths) stin) in
      ACCEPT_TAC(MATCH_MP (el 0 ths) (CONJ clin (el 1 ths))));
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "eig" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "newp" (fun th ->
    let vs = fst(strip_exists(concl th)) in
    EVERY_TCL (map X_CHOOSE_THEN vs)
     (MLCM_LABELS ["nm0"; "ncop"; "nnf"; "nq1"; "nne"; "nmono"; "nec"])
     th) THEN
  X_GEN_TAC `q:num` THEN DISCH_THEN(LABEL_TAC "qs") THEN
  MLCM_USE ["insp"; "qs"] (fun ths ->
    MLCM_LABELS ["qp"; "qsq"; "q1p"] (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["L1"; "qp"; "qsq"] (fun ths ->
    MLCM_LABELS ["qcu"; "qnp"; "qb0"]
     (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLCM_CTX_TAC
   ["ring_homomorphism (O,O) (\\c:R. c)";
    "finite_algebra (O,O) (\\c:R. c)"] (fun ts ->
    SUBGOAL_THEN (el 0 ts) ASSUME_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_ID]; ALL_TAC] THEN
    SUBGOAL_THEN (el 1 ts) ASSUME_TAC THENL
     [REWRITE_TAC[finite_algebra; RING_HOMOMORPHISM_ID; ALGEBRA_MODULE_ID;
                  FINITELY_GENERATED_RING_MODULE];
      ALL_TAC]) THEN
  MLCM_CTX_TAC
   ["N"; "sp"; "O"; "k"; "pl"; "thetabar"; "p"; "n"; "es"; "ms"; "i0";
    "pik"; "O"; "\\c:R. c"; "Fr"; "jf"; "\\l. " ^ mlxp_s_cl; "M0"; "f0";
    "e0"; "q"] (fun ts ->
    MP_TAC(BETA_RULE(ISPECL ts MLHK_UQ_ZERO_AT_POINT))) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[MLCM_CAST]) THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "eig" ACCEPT_TAC] THEN
  MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
    MLCM_USE ["cgh"; "csubs"] (fun ths ->
      MATCH_MP_TAC(CONJUNCT1(REWRITE_RULE
        [group_homomorphism; SUBSET; FORALL_IN_IMAGE] (el 0 ths))) THEN
      MATCH_MP_TAC(el 1 ths)) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "exc" ACCEPT_TAC]);;

(* The operator is the scalar on the part of the point: over the field of    *)
(* fractions by ML_XI_LEVEL_OLD, and back by the injectivity of the change   *)
(* of coefficients.                                                          *)

let mlxp_scalar_tm =
  list_mk_forall(mlxp_vars @ [mlxp_n0; mlxp_fr; mlxp_jf],
    mk_imp(list_mk_conj(mlxp_hyps @ [mlxp_lev; mlxp_fof]),
      mlxp_parse
       ("!x. x IN group_carrier " ^ mlcm_s_mo ^ " /\\ " ^
        mlxp_s_kill "x" ^ " ==> " ^ mlxp_s_xi "O" ^ " (e x) = SND " ^
        mlcm_s_h1 "O" ^ " (ring_of_num O " ^ mlxp_s_u ^ ") (e x)")));;

(* N0 and the primes of INs ("n00", "ipr").                                  *)
let mlxp_level_tac : tactic =
  MLCM_CTX_TAC ["N"; "N0"; "INs"] (fun ts ->
    MP_TAC(SPECL ts MLXP_INSERT_LEVEL)) THEN
  ANTS_TAC THENL
   [MLCM_USE ["n0"; "insf"; "lev"] (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `q:num` THEN DISCH_THEN(LABEL_TAC "qs") THEN
    MLCM_USE ["insp"; "qs"; "L1"] (fun ths ->
      let th = MATCH_MP (el 0 ths) (el 1 ths) in
      let l1 = MATCH_MP (el 2 ths)
                (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) in
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT1 l1]);
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "n00") (LABEL_TAC "ipr"))];;

(* The newform of the point ("nm0" to "nec"), its system over Fr ("sys"),    *)
(* M0 | N0 ("m0n0").                                                         *)
let mlxp_newform_tac : tactic =
  USE_THEN "newp" (fun th ->
    let vs = fst(strip_exists(concl th)) in
    EVERY_TCL (map X_CHOOSE_THEN vs)
     (MLCM_LABELS ["nm0"; "ncop"; "nnf"; "nq1"; "nne"; "nmono"; "nec"])
     th) THEN
  MLCM_USE ["jmono"; "ch0"] (fun ths -> LABEL_TAC "fch0"
    (TRANS (SYM(MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE (el 0 ths)))
           (el 1 ths))) THEN
  MLCM_CTX_TAC
   ["ml_xi_system Fr N sp (\\l. jf " ^ mlxp_s_cl ^ ") M0 f0 (jf o e0)"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "sys")) THENL
   [REWRITE_TAC[ml_xi_system; o_THM] THEN
    MLCM_USE ["n0"; "fS"; "prS"; "ffld"; "fch0"; "nm0"; "nnf"; "nq1"; "nne"]
     (fun ths -> REWRITE_TAC ths) THEN
    CONJ_TAC THENL
     [MLCM_USE ["nmono"; "jmono"] (fun ths -> ACCEPT_TAC
       (MATCH_MP RING_MONOMORPHISM_COMPOSE (end_itlist CONJ ths)));
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "nec" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(M0:num) divides N0` (LABEL_TAC "m0n0") THENL
   [MLCM_USE ["nm0"; "ncop"] (fun ths -> MP_TAC(end_itlist CONJ ths)) THEN
    USE_THEN "lev" (SUBST1_TAC o SYM) THEN REWRITE_TAC[EXP_2] THEN
    SPEC_TAC(`nproduct INs (\r:num. r)`,`mq:num`) THEN GEN_TAC THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC];;

let MLXP_SCALAR_ON_PART = mlxp_prove
 (mlxp_scalar_tm,
  mlxp_frac_tac (mlxp_labs @ ["lev"; "fof"]) THEN mlxp_x_tac THEN
  MLCM_CTX_TAC ["Fr"; "jf"] (fun ts ->
    MP_TAC(SPECL (mlxp_vars @ ts) MLXP_PART_UQ)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MLCM_USE ["xin"; "xk"] (fun ths ->
    MLCM_LABELS ["zpar"; "zeig"; "zuq"]
     (MATCH_MP th (end_itlist CONJ ths)))) THEN
  mlxp_level_tac THEN mlxp_newform_tac THEN
  MLCM_CTX_TAC
   ["Fr"; "p"; "N0"; "INs"; "N"; "sp"; "\\l. jf " ^ mlxp_s_cl; "M0"; "f0";
    "jf o e0"; mlxp_s_cast ^ " (e x)"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL_OLD)) THEN
  ANTS_TAC THENL
   [MLCM_USE ["lev"; "sys"; "m0n0"; "insf"; "ipr"; "zuq"] (fun ths ->
      REWRITE_TAC ths) THEN
    REWRITE_TAC[ml_xi_part; IN_ELIM_THM] THEN
    MLCM_USE ["zpar"; "zeig"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "old")] THEN
  MLCM_CTX_TAC ["O"; "Fr"; "jf"; "p"; "N0"; "INs"; "e x"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL_COEFF_MAP)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["jhom"; "n00"; "insf"; "ipr"; "exh"] (fun ths ->
      REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "bc")] THEN
  MLCM_CTX_TAC ["N0"; "INs"; "O"; "p"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["n00"; "insf"; "ipr"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "xiO" o CONJUNCT1 o CONJUNCT2)] THEN
  MLCM_CTX_TAC ["O"; mlxp_s_u] (fun ts ->
    LABEL_TAC "uin" (ISPECL ts RING_OF_NUM)) THEN
  MLCM_CTX_TAC
   ["O"; "N"; mlcm_s_top; "ring_module O"; "jf";
    mlxp_s_xi "O" ^ " (e x)";
    "SND " ^ mlcm_s_h1 "O" ^ " (ring_of_num O " ^ mlxp_s_u ^ ") (e x)"]
   (fun ts -> MP_TAC(ISPECL ts MLLIFT_COEFF_MAP_INJECTIVE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [USE_THEN "tsub" ACCEPT_TAC;
    REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
    USE_THEN "jmono" (fun th ->
      MESON_TAC[REWRITE_RULE[ring_monomorphism] th]);
    MLCM_USE ["xiO"; "exh"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths))
               (el 1 ths)));
    MLCM_USE ["h1mO"; "uin"; "exh"] (fun ths -> ACCEPT_TAC
     (MATCH_MP (MATCH_MP MODULE_SMUL_GEN (el 0 ths))
               (CONJ (el 1 ths) (el 2 ths))));
    USE_THEN "bc" SUBST1_TAC THEN USE_THEN "old" SUBST1_TAC THEN
    MLCM_USE ["csm"; "uin"; "exh"; "jhom"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (el 3 ths)])]);;

(* ========================================================================= *)
(* 7. THE OPERATOR IS ONTO. The algebra, for a module (M,eI) with a finite   *)
(* basis over a local ring Tr generated by a set s, a bijection e of M onto  *)
(* a part cn of a group W with inverse ei, and additive maps pq (into cn)    *)
(* and xo of W: if every generator a of s acts through e as a map t of W     *)
(* that commutes with xo and pq, then X = ei o pq o xo o e is linear over    *)
(* Tr; if moreover pq o xo o e = e o u for a unit u on the part of M killed  *)
(* by a set ks whose annihilator holds a nonzero a0, then X is onto.         *)
(* ========================================================================= *)

let MLXP_CORNER_ONTO_GEN = prove
 (`!(Tr:A ring) (M:B group) (eI:A->B->B) (W:C group) (cn:C->bool)
    (e:B->C) (ei:C->B) (pq:C->C) (xo:C->C) s bs u a0 ks.
        local_ring Tr /\ module Tr (M,eI) /\ FINITE bs /\
        module_basis Tr (M,eI) bs /\
        ring_carrier(subring_generated Tr s) = ring_carrier Tr /\
        group_homomorphism (M,W) e /\ group_homomorphism (W,W) pq /\
        group_homomorphism (W,W) xo /\
        (!x. x IN group_carrier M ==> e x IN cn) /\
        (!w. w IN group_carrier W ==> pq w IN cn) /\
        (!y. y IN cn ==> ei y IN group_carrier M /\ e (ei y) = y) /\
        (!x. x IN group_carrier M ==> ei (e x) = x) /\
        (!a. a IN ring_carrier Tr /\ a IN s
             ==> ?t. (!x. x IN group_carrier M ==> e (eI a x) = t (e x)) /\
                     (!w. w IN group_carrier W
                          ==> xo (t w) = t (xo w) /\ pq (t w) = t (pq w))) /\
        ring_unit Tr u /\ a0 IN ring_carrier Tr /\ ~(a0 = ring_0 Tr) /\
        ks SUBSET ring_carrier Tr /\
        (!c. c IN ks ==> ring_mul Tr a0 c = ring_0 Tr) /\
        (!z. z IN group_carrier M /\
             (!c. c IN ks ==> eI c z = group_id M)
             ==> pq (xo (e z)) = e (eI u z))
        ==> !y. y IN group_carrier M
                ==> ?x. x IN group_carrier M /\ pq (xo (e x)) = e y`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "loc md fb bas gen eh ph xh ec pc eic eie gens uu a0 a0nz kks \
             ann sc" THEN
  USE_THEN "eh" (CONJUNCTS_THEN2 (LABEL_TAC "ew") (LABEL_TAC "emul") o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  USE_THEN "ph" (CONJUNCTS_THEN2 (LABEL_TAC "pw") (LABEL_TAC "pmul") o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  USE_THEN "xh" (CONJUNCTS_THEN2 (LABEL_TAC "xw") (LABEL_TAC "xmul") o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  USE_THEN "uu" (LABEL_TAC "uin" o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier M
          ==> (e x:C) IN group_carrier W /\ xo (e x) IN group_carrier W /\
              (pq:C->C) (xo (e x)) IN cn /\
              (ei:C->B) (pq (xo (e x))) IN group_carrier M`
  (LABEL_TAC "xc") THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:B->C) x IN group_carrier W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(xo:C->C) (e (x:B)) IN group_carrier W` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (M,M) (\x:B. (ei:C->B) ((pq:C->C) (xo ((e:B->C) x))))`
  (LABEL_TAC "xgh") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xm") (LABEL_TAC "ym")) THEN
    USE_THEN "xc" (fun th -> USE_THEN "xm" (fun xm -> USE_THEN "ym" (fun ym ->
      STRIP_ASSUME_TAC(MATCH_MP th xm) THEN
      STRIP_ASSUME_TAC(MATCH_MP th ym)))) THEN
    ASM_SIMP_TAC[] THEN
    ABBREV_TAC `p:C = (pq:C->C) (xo ((e:B->C) x))` THEN
    ABBREV_TAC `q:C = (pq:C->C) (xo ((e:B->C) y))` THEN
    SUBGOAL_THEN
     `group_mul W (p:C) q = e (group_mul M ((ei:C->B) p) (ei q))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[];
      USE_THEN "eie" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (Tr:A ring) ((M,(eI:A->B->B)),(M,eI))
      (\x:B. (ei:C->B) ((pq:C->C) (xo ((e:B->C) x))))`
  (LABEL_TAC "xlin") THENL
   [MATCH_MP_TAC MLXP_HOMOMORPHISM_GENERATED THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ar") (CONJUNCTS_THEN2
     (LABEL_TAC "as") (LABEL_TAC "xm"))) THEN
    USE_THEN "gens" (fun th -> USE_THEN "ar" (fun ar -> USE_THEN "as"
     (fun sa -> MP_TAC(MATCH_MP th (CONJ ar sa))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:C->C`
     (CONJUNCTS_THEN2 (LABEL_TAC "te") (LABEL_TAC "tc"))) THEN
    USE_THEN "xc" (fun th -> USE_THEN "xm" (fun xm ->
      MLCM_LABELS ["w1"; "w2"; "yc"; "eym"] (MATCH_MP th xm))) THEN
    ABBREV_TAC `y:C = (pq:C->C) (xo ((e:B->C) x))` THEN
    POP_ASSUM(LABEL_TAC "ydef") THEN
    SUBGOAL_THEN
     `(e:B->C) (ei (y:C)) = y /\
      (eI:A->B->B) a (ei y) IN group_carrier M`
    (CONJUNCTS_THEN2 (LABEL_TAC "eey") (LABEL_TAC "aey")) THENL
     [CONJ_TAC THENL
       [USE_THEN "eic" (fun th -> USE_THEN "yc" (fun yc ->
          ACCEPT_TAC(CONJUNCT2(MATCH_MP th yc))));
        USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(ei:C->B) ((t:C->C) y)` THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN USE_THEN "ydef" (SUBST1_TAC o SYM) THEN
      USE_THEN "te" (fun th -> USE_THEN "xm" (fun xm ->
        SUBST1_TAC(MATCH_MP th xm))) THEN
      USE_THEN "tc" (fun th ->
        USE_THEN "w1" (fun w1 -> SUBST1_TAC(CONJUNCT1(MATCH_MP th w1))) THEN
        USE_THEN "w2" (fun w2 -> ACCEPT_TAC(CONJUNCT2(MATCH_MP th w2))));
      TRANS_TAC EQ_TRANS `(ei:C->B) (e ((eI:A->B->B) a (ei (y:C))))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "te" (fun th -> USE_THEN "eym" (fun ym ->
          SUBST1_TAC(MATCH_MP th ym))) THEN
        USE_THEN "eey" (fun th -> REWRITE_TAC[th]);
        USE_THEN "eie" MATCH_MP_TAC THEN USE_THEN "aey" ACCEPT_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Tr:A ring`; `M:B group`; `eI:A->B->B`; `bs:B->bool`;
    `\x:B. (ei:C->B) ((pq:C->C) (xo ((e:B->C) x)))`; `u:A`; `a0:A`]
   MLXP_UNIT_PART_SURJECTIVE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(LABEL_TAC "xm") THEN
    SUBGOAL_THEN
     `(eI:A->B->B) a0 x IN group_carrier M /\
      eI u (eI a0 x) IN group_carrier M`
    (CONJUNCTS_THEN2 (LABEL_TAC "zm") (LABEL_TAC "uzm")) THENL
     [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "sc" (MP_TAC o SPEC `(eI:A->B->B) a0 x`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "zm" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `c:A` THEN DISCH_THEN(LABEL_TAC "ck") THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier Tr` (LABEL_TAC "cr") THENL
       [USE_THEN "kks" MP_TAC THEN USE_THEN "ck" MP_TAC THEN SET_TAC[];
        ALL_TAC] THEN
      USE_THEN "md" (fun th -> USE_THEN "cr" (fun cr ->
        USE_THEN "a0" (fun ar -> USE_THEN "xm" (fun xm ->
          SUBST1_TAC(SYM(MATCH_MP (MATCH_MP MODULE_MUL_SMUL th)
            (CONJ cr (CONJ ar xm)))))))) THEN
      USE_THEN "cr" (fun cr -> USE_THEN "a0" (fun ar ->
        SUBST1_TAC(MATCH_MP RING_MUL_SYM (CONJ cr ar)))) THEN
      USE_THEN "ann" (fun th -> USE_THEN "ck" (fun ck ->
        SUBST1_TAC(MATCH_MP th ck))) THEN
      USE_THEN "md" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL th)) THEN
      USE_THEN "xm" ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN USE_THEN "eie" MATCH_MP_TAC THEN
      USE_THEN "uzm" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `y:B` THEN DISCH_THEN(LABEL_TAC "ym") THEN
    USE_THEN "ym" (MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 (LABEL_TAC "xm") (LABEL_TAC "xy"))) THEN
  EXISTS_TAC `x:B` THEN CONJ_TAC THENL [USE_THEN "xm" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "xc" (fun th -> USE_THEN "xm" (fun xm ->
    MLCM_LABELS ["w1"; "w2"; "yc"; "eym"] (MATCH_MP th xm))) THEN
  USE_THEN "xy" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  USE_THEN "eic" (fun th -> USE_THEN "yc" (fun yc ->
    ACCEPT_TAC(CONJUNCT2(MATCH_MP th yc)))));;

(* Two facts on the operator algebra of a commuting family: its elements     *)
(* commute with the operators of the generators, and an idempotent b of it   *)
(* fixes the elements b x. A point pt with a nonzero congruence ideal        *)
(* (the image under pt of the annihilator of its kernel) has a nonzero       *)
(* element in the annihilator of its kernel.                                 *)

let MLXP_OP_SUBALGEBRA_GEN_COMMUTES = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:I->bool) (op:I->B->B) b gn x.
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x)) /\
        b IN ring_carrier
              (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
        gn IN gens /\ x IN group_carrier W
        ==> b (op gn x) = op gn (b x)`,
  REPEAT GEN_TAC THEN INTRO_TAC "md oph opc bin gin xin" THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:I->bool`;
                 `op:I->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MLCM_LABELS
   ["a0"; "a1"; "aneg"; "aadd"; "asub"; "amul"; "ain"; "ahom"; "asc";
    "agen"]) THEN
  USE_THEN "agen" (fun th -> USE_THEN "gin" (fun g ->
    LABEL_TAC "gb" (MATCH_MP th g))) THEN
  USE_THEN "ain" (fun th -> USE_THEN "bin" (fun b -> USE_THEN "xin"
   (fun x -> LABEL_TAC "bx" (MATCH_MP th (CONJ b x))))) THEN
  USE_THEN "bin" (fun b -> USE_THEN "gb" (fun g ->
    MP_TAC(MATCH_MP RING_MUL_SYM (CONJ b g)))) THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:B`) THEN
  USE_THEN "amul" (fun th -> USE_THEN "xin" (fun x ->
    REWRITE_TAC[MATCH_MP th x])) THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let MLXP_OP_SUBALGEBRA_IDEMPOTENT = prove
 (`!(r:A ring) (W:B group) (e:A->B->B) (gens:I->bool) (op:I->B->B) b x.
        module r (W,e) /\
        (!gn. gn IN gens ==> module_homomorphism r ((W,e),(W,e)) (op gn)) /\
        (!gn gn' x. gn IN gens /\ gn' IN gens /\ x IN group_carrier W
                    ==> op gn (op gn' x) = op gn' (op gn x)) /\
        b IN ring_carrier
              (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) /\
        ring_mul (cohcarrier_heckedata_op_subalgebra r (W,e) gens op) b b =
        b /\
        x IN group_carrier W
        ==> b (b x) = b x`,
  REPEAT GEN_TAC THEN INTRO_TAC "md oph opc bin bid xin" THEN
  MP_TAC(ISPECL [`r:A ring`; `W:B group`; `e:A->B->B`; `gens:I->bool`;
                 `op:I->B->B`] MLRCOMB_OP_SUBALGEBRA_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MLCM_LABELS
   ["a0"; "a1"; "aneg"; "aadd"; "asub"; "amul"; "ain"; "ahom"; "asc";
    "agen"]) THEN
  USE_THEN "amul" (fun th -> USE_THEN "xin" (fun x ->
    MP_TAC(ISPECL [`b:B->B`; `b:B->B`] (MATCH_MP th x)))) THEN
  USE_THEN "bid" SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let MLXP_ANNIHILATOR_NONZERO = prove
 (`!(Tr:A ring) (O:B ring) pt.
        ring_homomorphism (Tr,O) pt /\
        ~(IMAGE pt {a | a IN ring_carrier Tr /\
                        !b. b IN ring_kernel (Tr,O) pt
                            ==> ring_mul Tr a b = ring_0 Tr} =
          {ring_0 O})
        ==> ?a. a IN ring_carrier Tr /\ ~(a = ring_0 Tr) /\
                !b. b IN ring_kernel (Tr,O) pt
                    ==> ring_mul Tr a b = ring_0 Tr`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ph") (LABEL_TAC "ne")) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no" o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  USE_THEN "ne" MP_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A`
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REMOVE_THEN "no" (MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ph" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `ring_0 Tr:A` THEN
    USE_THEN "ph" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th; RING_0]) THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN SIMP_TAC[RING_MUL_LZERO]]);;

(* The setting at the level N = N0 m^2: the corner context of the rank proof *)
(* of FLT/ml_aut_cornermult_ln.ml; the T_l in Th ("tlc"); N0 and the         *)
(* primes of INs ("n00", "ipr"); the operator over O is linear ("xiO") and   *)
(* commutes with T_l for l prime to m ("xitl"); the idempotent es i0 of the  *)
(* operator algebra ("esin", "esid") is linear ("eshom") and fixes the       *)
(* corner ("esfix"); the corner lies in H^1 ("csubs").                       *)
let mlxp_corner_tac (labs:string list) : tactic =
  mlcl_r_tac_1 labs THEN mlxp_tlc_tac THEN mlxp_level_tac THEN
  MLCM_CTX_TAC ["N0"; "INs"; "O"; "p"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["n00"; "insf"; "ipr"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(fun th ->
      LABEL_TAC "xiO" (CONJUNCT1(CONJUNCT2 th)) THEN
      LABEL_TAC "xitl" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))] THEN
  MLCM_USE ["n0"; "split"; "i0n"] (fun ths ->
    let cs = CONJUNCTS(MP (ISPECL [`N:num`; `sp:num->bool`; `O:R ring`]
                MLCM_TT_STRUCTURE) (el 0 ths)) in
    let es = MATCH_MP (CONJUNCT1(GEN_REWRITE_RULE I
               [ihara_idempotent_splitting] (el 1 ths))) (el 2 ths) in
    LABEL_TAC "esin" (CONJUNCT1 es) THEN LABEL_TAC "esid" (CONJUNCT2 es) THEN
    LABEL_TAC "eshom" (MATCH_MP (el 8 cs) (CONJUNCT1 es))) THEN
  MLCM_USE ["csub"] (fun ths -> LABEL_TAC "csubs"
    (REWRITE_RULE[SUBSET] (MATCH_MP MLRC_SUBMODULE_SUBSET (hd ths)))) THEN
  MLCM_CTX_TAC ["!y. y IN " ^ mlcm_s_cor ^ " ==> es i0 y = y"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "esfix")) THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `w:int^2^2->R` THEN
    DISCH_THEN(LABEL_TAC "wh") THEN
    MLCM_CTX_TAC
     ["O"; "FST " ^ mlcm_s_h1 "O"; "SND " ^ mlcm_s_h1 "O"; mlcm_s_gens;
      mlcm_s_opf "O"; "es i0"; "w:int^2^2->R"] (fun ts ->
      MP_TAC(REWRITE_RULE[PAIR]
        (ISPECL ts MLXP_OP_SUBALGEBRA_IDEMPOTENT))) THEN
    DISCH_THEN MATCH_MP_TAC THEN MLCM_HYPS_TAC;
    ALL_TAC];;

let mlxp_onto_tm =
  list_mk_forall(mlxp_vars @ [mlxp_n0],
    mk_imp(list_mk_conj(mlxp_hyps @ [mlxp_lev]),
      mlxp_parse
       ("!y. y IN group_carrier " ^ mlcm_s_mo ^
        " ==> ?x. x IN group_carrier " ^ mlcm_s_mo ^ " /\\ es i0 (" ^
        mlxp_s_xi "O" ^ " (e x)) = e y")));;

(* The facts for the algebra: the scalar on the part of the point ("sc0", at *)
(* the fraction ring of O), the basis ("bfin", "bbas"), a nonzero a0 in the  *)
(* annihilator of the kernel ("a0in", "a0nz", "a0k"), Ti is local ("iloc")   *)
(* and generated by O and the T_l ("igen"), the scalar is a unit of O        *)
(* ("uin", "uO") and of Ti ("uunit").                                        *)
let mlxp_onto_tac_1 : tactic =
  MLCM_CTX_TAC
   ["N0"; "fraction_ring O"; "ring_fractionate O {a | ring_regular O a}"]
   (fun ts -> MP_TAC(ISPECL (mlxp_vars @ ts) MLXP_SCALAR_ON_PART)) THEN
  ANTS_TAC THENL
   [MLCM_USE ["odom"] (fun ths -> ASSUME_TAC(EQ_MP
      (SYM(ISPEC (rand(concl(hd ths))) FIELD_OF_FRACTIONS_FRACTION_RING))
      (hd ths))) THEN
    MLCM_HYPS_TAC;
    DISCH_THEN(LABEL_TAC "sc0")] THEN
  USE_THEN "blk" (fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("bs",type_of v))
     (CONJUNCTS_THEN2 (LABEL_TAC "bfin") (LABEL_TAC "bbas")) th) THEN
  MLCM_USE ["pthom"; "ann"] (fun ths ->
    MP_TAC(MATCH_MP MLXP_ANNIHILATOR_NONZERO (end_itlist CONJ ths))) THEN
  DISCH_THEN(fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("a0",type_of v))
     (MLCM_LABELS ["a0in"; "a0nz"; "a0k"]) th);;

let mlxp_onto_tac_2 : tactic =
  MLCM_CTX_TAC ["local_ring Ti"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "iloc")) THENL
   [MLCM_CTX_TAC [mlcm_s_th; "Ti"; "sT"] (fun us ->
      MP_TAC(ISPECL us LOCAL_RING_EPIMORPHIC_IMAGE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MLCM_USE ["sepi"; "tres"] (fun ths -> REWRITE_TAC
     [el 0 ths; MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING (el 1 ths)]) THEN
    REWRITE_TAC[TRIVIAL_RING_10] THEN DISCH_THEN(LABEL_TAC "tr10") THEN
    MLCM_USE ["pthom"; "o10"] (fun ths ->
      MP_TAC(el 1 ths) THEN REWRITE_TAC[] THEN
      SUBST1_TAC(SYM(MATCH_MP RING_HOMOMORPHISM_1 (el 0 ths))) THEN
      USE_THEN "tr10" SUBST1_TAC THEN
      ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_0 (el 0 ths)));
    ALL_TAC] THEN
  MLCM_CTX_TAC ["LT"; "Ti"; "sT"; "eI"] (fun ts ->
    MP_TAC(SPECL (mlcm_v17 @ ts) MLCL_IMAGE_RING_FACTS)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "igen" o el 3 o CONJUNCTS)] THEN
  MLCM_CTX_TAC ["O"; mlxp_s_u] (fun ts ->
    LABEL_TAC "uin" (ISPECL ts RING_OF_NUM)) THEN
  MLCM_CTX_TAC ["ring_unit O (ring_of_num O " ^ mlxp_s_u ^ ")"] (fun ts ->
    SUBGOAL_THEN (hd ts) (LABEL_TAC "uO")) THENL
   [MLCM_CTX_TAC ["O"; mlxp_s_u; "p"] (fun ts ->
      MP_TAC(ISPECL ts LOCAL_RING_UNIT_OF_NUM_COPRIME)) THEN
    MLCM_USE ["oloc"; "pnu"] (fun ths -> REWRITE_TAC ths) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC MLXP_SCALAR_COPRIME THEN
    MLCM_USE ["pp"; "p2"; "insf"] (fun ths -> REWRITE_TAC ths) THEN
    X_GEN_TAC `q:num` THEN DISCH_THEN(LABEL_TAC "qs") THEN
    MLCM_USE ["insp"; "qs"] (fun ths ->
      let th = MATCH_MP (el 0 ths) (el 1 ths) in
      REWRITE_TAC[CONJUNCT1 th; CONJUNCT2(CONJUNCT2 th)]);
    ALL_TAC] THEN
  MLCM_USE ["hihom"; "uO"] (fun ths -> LABEL_TAC "uunit"
    (BETA_RULE(MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE (end_itlist CONJ ths))));;

(* The clause of the generators: a scalar of O acts through e as the scalar  *)
(* on H^1, the image of T_l as T_l; both commute with the operator and with  *)
(* es i0.                                                                    *)
let mlxp_gens_tac : tactic =
  MLCM_CTX_TAC ["a IN ring_carrier Ti"] (fun us ->
    X_GEN_TAC (rand(rator(hd us)))) THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ati") (DISJ_CASES_THEN2
   (X_CHOOSE_THEN `c:R` (CONJUNCTS_THEN2 SUBST_ALL_TAC (LABEL_TAC "cin")))
   (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 SUBST_ALL_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lp") (LABEL_TAC "ls")))))) THENL
   [MLCM_CTX_TAC ["SND " ^ mlcm_s_h1 "O" ^ " (c:R)"] (fun us ->
      EXISTS_TAC (hd us)) THEN
    CONJ_TAC THENL
     [MLCM_CTX_TAC ["x IN group_carrier " ^ mlcm_s_mo] (fun us ->
        X_GEN_TAC (rand(rator(hd us)))) THEN
      DISCH_THEN(LABEL_TAC "xin") THEN
      MLCM_USE ["seI"; "hthom"; "cin"; "xin"; "elin"] (fun ths ->
        let hc = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
                  (CONJ (el 1 ths) (el 2 ths)) in
        SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ hc (el 3 ths))) THEN
        ACCEPT_TAC(MATCH_MP (el 4 ths) (CONJ (el 2 ths) (el 3 ths))));
      X_GEN_TAC `w:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "wh") THEN
      MLCM_USE ["xiO"; "eshom"; "cin"; "wh"] (fun ths ->
        let lin th = MATCH_MP (CONJUNCT2(GEN_REWRITE_RULE I
                       [MODULE_HOMOMORPHISM_GEN] th))
                      (CONJ (el 2 ths) (el 3 ths)) in
        ACCEPT_TAC(CONJ (lin (el 0 ths)) (lin (el 1 ths))))];
    ALL_TAC] THEN
  MLCM_CTX_TAC ["cohcarrier_hecke_t N " ^ mlcm_s_top ^ " l (ring_module O)"]
   (fun us -> EXISTS_TAC (hd us)) THEN
  MLCM_USE ["tlc"; "lp"; "ls"] (fun ths ->
    LABEL_TAC "tlin" (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  CONJ_TAC THENL
   [MLCM_CTX_TAC ["x IN group_carrier " ^ mlcm_s_mo] (fun us ->
      X_GEN_TAC (rand(rator(hd us)))) THEN
    DISCH_THEN(LABEL_TAC "xin") THEN
    MLCM_USE ["seI"; "tlin"; "xin"; "eTl"; "lp"; "ls"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))) THEN
      ACCEPT_TAC(MATCH_MP (el 3 ths)
        (CONJ (el 4 ths) (CONJ (el 5 ths) (el 2 ths)))));
    ALL_TAC] THEN
  X_GEN_TAC `w:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "wh") THEN
  SUBGOAL_THEN `~((l:num) divides N)` (LABEL_TAC "lnd") THENL
   [DISCH_TAC THEN USE_THEN "ls" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "prS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "xitl" MATCH_MP_TAC THEN
    MLCM_USE ["lp"; "wh"] (fun ths ->
      REWRITE_TAC[MATCH_MP PRIME_IMP_NZ (el 0 ths); el 1 ths]) THEN
    MLCM_USE ["insf"] (fun ths ->
      REWRITE_TAC[MATCH_MP (CONJUNCT1 COPRIME_NPRODUCT_EQ) (hd ths)]) THEN
    X_GEN_TAC `r:num` THEN DISCH_THEN(LABEL_TAC "rs") THEN
    MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    MLCM_USE ["lp"; "insp"; "rs"] (fun ths ->
      REWRITE_TAC[el 0 ths; CONJUNCT1(MATCH_MP (el 1 ths) (el 2 ths))]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MLCM_USE ["ls"; "prS"; "insp"; "rs"] (fun ths ->
      let th = MATCH_MP (el 2 ths) (el 3 ths) in
      MP_TAC(el 0 ths) THEN REWRITE_TAC[] THEN MATCH_MP_TAC(el 1 ths) THEN
      REWRITE_TAC[CONJUNCT1 th] THEN MATCH_MP_TAC MLHK_SQ_DIVIDES THEN
      ACCEPT_TAC(CONJUNCT1(CONJUNCT2 th)));
    ALL_TAC] THEN
  MLCM_CTX_TAC
   ["O"; "FST " ^ mlcm_s_h1 "O"; "SND " ^ mlcm_s_h1 "O"; mlcm_s_gens;
    mlcm_s_opf "O"; "es i0"; "(INL l):num+int"; "w:int^2^2->R"] (fun ts ->
    MP_TAC(REWRITE_RULE[PAIR; COHCARRIER_OP_FAMILY]
      (ISPECL ts MLXP_OP_SUBALGEBRA_GEN_COMMUTES))) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MLCM_USE ["lp"; "ls"; "lnd"] (fun ths -> ASSUME_TAC
   (MATCH_MP (CONJUNCT1(ISPECL [`N:num`; `sp:num->bool`] MLLIFT_GENS))
     (end_itlist CONJ ths))) THEN
  MLCM_HYPS_TAC;;

(* The clause of the scalar: on the part of the point, es i0 o operator o e  *)
(* is e o (the scalar as an element of Ti).                                  *)
let mlxp_scalar_clause_tac : tactic =
  MLCM_CTX_TAC ["z IN group_carrier " ^ mlcm_s_mo] (fun us ->
    X_GEN_TAC (rand(rator(hd us)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zin") (LABEL_TAC "zk")) THEN
  MLCM_USE ["sc0"; "zin"; "zk"] (fun ths ->
    SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths)))) THEN
  MLCM_USE ["ein"; "zin"] (fun ths ->
    LABEL_TAC "ezc" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["csubs"; "ezc"] (fun ths ->
    LABEL_TAC "ezh" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["eshom"; "uin"; "ezh"] (fun ths ->
    SUBST1_TAC(MATCH_MP (CONJUNCT2(GEN_REWRITE_RULE I
      [MODULE_HOMOMORPHISM_GEN] (el 0 ths))) (CONJ (el 1 ths) (el 2 ths))))
  THEN
  MLCM_USE ["esfix"; "ezc"] (fun ths ->
    SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["seI"; "hthom"; "uin"; "zin"; "elin"] (fun ths ->
    let hu = MATCH_MP RING_HOMOMORPHISM_IN_CARRIER
              (CONJ (el 1 ths) (el 2 ths)) in
    SUBST1_TAC(MATCH_MP (el 0 ths) (CONJ hu (el 3 ths))) THEN
    ACCEPT_TAC(SYM(MATCH_MP (el 4 ths) (CONJ (el 2 ths) (el 3 ths)))));;

let MLXP_CORNER_ONTO = mlxp_prove
 (mlxp_onto_tm,
  mlxp_corner_tac (mlxp_labs @ ["lev"]) THEN mlxp_onto_tac_1 THEN
  mlxp_onto_tac_2 THEN
  MLCM_CTX_TAC
   ["Ti"; mlcm_s_mo; "eI"; "FST " ^ mlcm_s_h1 "O"; mlcm_s_cor; "e"; "ei";
    "es i0"; mlxp_s_xi "O"; "bs";
    "sT (" ^ mlcm_s_ht ^ " (ring_of_num O " ^ mlxp_s_u ^ "))"; "a0";
    "ring_kernel (Ti,O) piTi"] (fun ts ->
    MLCM_USE ["igen"] (fun ths ->
      let s_tm = rand(rand(lhand(concl(hd ths)))) in
      let l1,l2 = chop_list 9 ts in
      let inst = BETA_RULE(ISPECL (l1 @ [s_tm] @ l2)
                   MLXP_CORNER_ONTO_GEN) in
      let cs = conjuncts(lhand(concl inst)) in
      SUBGOAL_THEN (el 5 cs) ASSUME_TAC THENL
       [MLCM_USE ["eiso"] (fun es -> MP_TAC(CONJUNCT1
          (REWRITE_RULE[module_isomorphism] (hd es)))) THEN
        REWRITE_TAC[module_homomorphism;
                    GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN (el 6 cs) ASSUME_TAC THENL
       [MLCM_USE ["eshom"] (fun es -> ACCEPT_TAC
         (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN (hd es)));
        ALL_TAC] THEN
      SUBGOAL_THEN (el 7 cs) ASSUME_TAC THENL
       [MLCM_USE ["xiO"] (fun es -> ACCEPT_TAC
         (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN (hd es)));
        ALL_TAC] THEN
      SUBGOAL_THEN (el 9 cs) ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN (el 10 cs) ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        MLCM_USE ["eiin"; "eei"] (fun es -> FIRST_ASSUM(fun yc ->
          ACCEPT_TAC(CONJ (MATCH_MP (el 0 es) yc) (MATCH_MP (el 1 es) yc))));
        ALL_TAC] THEN
      SUBGOAL_THEN (el 12 cs) ASSUME_TAC THENL
       [mlxp_gens_tac; ALL_TAC] THEN
      SUBGOAL_THEN (el 16 cs) ASSUME_TAC THENL
       [REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN (el 18 cs) ASSUME_TAC THENL
       [mlxp_scalar_clause_tac; ALL_TAC] THEN
      MP_TAC inst THEN ANTS_TAC THENL
       [MLCM_HYPS_TAC; DISCH_THEN ACCEPT_TAC])));;

(* ========================================================================= *)
(* 8. OVER A FIELD. For a ring homomorphism jf of O into a field Fr: the     *)
(* idempotent es i0 has a partner ee over Fr (MLXP_OP_SUBALGEBRA_REPRESENT), *)
(* and ee o (the operator over Fr) is injective on the span over Fr of the   *)
(* changes of coefficients of the classes of the corner: it maps the span    *)
(* onto itself because the operator over O is onto the corner. So the        *)
(* operator over Fr is injective on the span, and a class e x of the corner  *)
(* with es i0 (operator (e x)) = 0 is 0 over Fr (MLXP_SPAN_CORE).            *)
(* ========================================================================= *)

let mlxp_s_span =
  "(module_span Fr " ^ mlcm_s_h1 "Fr" ^ " (IMAGE " ^ mlxp_s_cast ^ " " ^
  mlcm_s_cor ^ "))";;
let mlxp_s_idf = "(group_id (FST " ^ mlcm_s_h1 "Fr" ^ "))";;
let mlxp_fld = mlxp_parse "field Fr";;
let mlxp_jhom = mlxp_parse "ring_homomorphism (O,Fr) jf";;

let mlxp_core_tm =
  list_mk_forall(mlxp_vars @ [mlxp_n0; mlxp_fr; mlxp_jf],
    mk_imp(list_mk_conj(mlxp_hyps @ [mlxp_lev; mlxp_fld; mlxp_jhom]),
      mlxp_parse
       ("(!z. z IN " ^ mlxp_s_span ^ " /\\ " ^ mlxp_s_xi "Fr" ^ " z = " ^
        mlxp_s_idf ^ " ==> z = " ^ mlxp_s_idf ^ ") /\\ " ^
        "(!x. x IN group_carrier " ^ mlcm_s_mo ^ " /\\ es i0 (" ^
        mlxp_s_xi "O" ^ " (e x)) = group_id (FST " ^ mlcm_s_h1 "O" ^
        ") ==> " ^ mlxp_s_cast ^ " (e x) = " ^ mlxp_s_idf ^ ")")));;

(* The setting over the field: the change of coefficients ("cgh", "csm",     *)
(* "cop"), H^1 over Fr ("h1mF", "ophF", "h1fgF"), the operator over Fr       *)
(* ("xiF"), the operator over O is onto ("onto").                            *)
let mlxp_core_tac_1 : tactic =
  mlxp_corner_tac (mlxp_labs @ ["lev"; "ffld"; "jhom"]) THEN
  MLCM_CTX_TAC ["O"; "Fr"; "jf"; "N"; "sp"] (fun ts ->
    MP_TAC(ISPECL ts MLXP_CAST_FACTS)) THEN
  ANTS_TAC THENL
   [MLCM_HYPS_TAC; DISCH_THEN(MLCM_LABELS ["cgh"; "csm"; "cop"])] THEN
  MLCM_CTX_TAC ["N"; "sp"; "Fr"] (fun ts -> MLCM_USE ["n0"] (fun ths ->
    let cs = CONJUNCTS(MP (ISPECL ts MLCM_TT_STRUCTURE) (hd ths)) in
    LABEL_TAC "h1mF" (el 0 cs) THEN LABEL_TAC "ophF" (el 1 cs))) THEN
  MLCM_CTX_TAC
   ["Fr"; "N"; mlcm_s_top; "ring_additive_group Fr"; "ring_mul Fr"]
   (fun ts -> MP_TAC(REWRITE_RULE[GSYM ring_module]
      (ISPECL ts COHCARRIER_H1_FINITELY_GENERATED))) THEN
  REWRITE_TAC[MODULE_RING_MODULE; FINITELY_GENERATED_RING_MODULE] THEN
  MLCM_USE ["ffld"; "n0"; "tsub"] (fun ths -> REWRITE_TAC
   [MATCH_MP FIELD_IMP_NOETHERIAN_RING (el 0 ths); el 1 ths; el 2 ths]) THEN
  DISCH_THEN(LABEL_TAC "h1fgF") THEN
  MLCM_CTX_TAC ["N0"; "INs"; "Fr"; "p"] (fun ts ->
    MP_TAC(ISPECL ts ML_XI_LEVEL)) THEN
  USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [MLCM_USE ["n00"; "insf"; "ipr"] (fun ths -> REWRITE_TAC ths);
    DISCH_THEN(LABEL_TAC "xiF" o CONJUNCT1 o CONJUNCT2)] THEN
  MLCM_CTX_TAC ["N0"] (fun ts ->
    MP_TAC(SPECL (mlxp_vars @ ts) MLXP_CORNER_ONTO)) THEN
  ANTS_TAC THENL [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "onto")];;

(* The partner ee of es i0 ("eeh", "eec"); ee o (the operator over Fr) on a  *)
(* cast ("gk"); the casts of classes lie in H^1 over Fr ("castin") and the   *)
(* casts of the corner in their span ("spn").                                *)
let mlxp_core_tac_2 : tactic =
  MLCM_CTX_TAC
   ["O"; "FST " ^ mlcm_s_h1 "O"; "SND " ^ mlcm_s_h1 "O"; mlcm_s_gens;
    mlcm_s_opf "O"; "Fr"; "FST " ^ mlcm_s_h1 "Fr"; "SND " ^ mlcm_s_h1 "Fr";
    mlcm_s_opf "Fr"; mlxp_s_cast; "jf"] (fun ts ->
    let inst = REWRITE_RULE[PAIR]
                (ISPECL ts MLXP_OP_SUBALGEBRA_REPRESENT) in
    let cs = conjuncts(lhand(concl inst)) in
    SUBGOAL_THEN (el 5 cs) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MLCM_USE ["jhom"] (fun ths -> FIRST_ASSUM(fun c -> ACCEPT_TAC
        (MATCH_MP RING_HOMOMORPHISM_IN_CARRIER (CONJ (hd ths) c))));
      ALL_TAC] THEN
    SUBGOAL_THEN (el 7 cs) ASSUME_TAC THENL
     [X_GEN_TAC `gn:num+int` THEN DISCH_THEN(LABEL_TAC "gg") THEN
      CONJ_TAC THENL
       [MLCM_USE ["ophF"; "gg"] (fun ths ->
          ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
        X_GEN_TAC `x:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "xh") THEN
        MLCM_USE ["cop"; "gg"; "xh"] (fun ths -> ACCEPT_TAC
          (MATCH_MP (el 0 ths) (CONJ (el 1 ths) (el 2 ths))))];
      ALL_TAC] THEN
    MP_TAC inst THEN ANTS_TAC THENL [MLCM_HYPS_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> MLCM_USE ["esin"] (fun es ->
      MP_TAC(MATCH_MP th (hd es))))) THEN
  DISCH_THEN(fun th ->
    let v = fst(dest_exists(concl th)) in
    X_CHOOSE_THEN (mk_var("ee",type_of v))
     (CONJUNCTS_THEN2 (LABEL_TAC "eeh") (LABEL_TAC "eec")) th) THEN
  MLCM_CTX_TAC
   ["!w. w IN group_carrier (FST " ^ mlcm_s_h1 "O" ^ ") ==> ee (" ^
    mlxp_s_xi "Fr" ^ " (" ^ mlxp_s_cast ^ " w)) = " ^ mlxp_s_cast ^
    " (es i0 (" ^ mlxp_s_xi "O" ^ " w))"]
   (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "gk")) THENL
   [X_GEN_TAC `w:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "wh") THEN
    MLCM_CTX_TAC ["O"; "Fr"; "jf"; "p"; "N0"; "INs"; "w:int^2^2->R"]
     (fun ts -> MP_TAC(ISPECL ts ML_XI_LEVEL_COEFF_MAP)) THEN
    USE_THEN "lev" (fun th -> REWRITE_TAC[th]) THEN
    ANTS_TAC THENL
     [MLCM_USE ["jhom"; "n00"; "insf"; "ipr"; "wh"] (fun ths ->
        REWRITE_TAC ths);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MLCM_USE ["eec"; "xiO"; "wh"] (fun ths -> ACCEPT_TAC(MATCH_MP (el 0 ths)
      (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 1 ths))
                (el 2 ths))));
    ALL_TAC] THEN
  MLCM_USE ["cgh"] (fun ths -> LABEL_TAC "castin"
    (CONJUNCT1(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]
      (hd ths)))) THEN
  MLCM_CTX_TAC
   ["!c. c IN " ^ mlcm_s_cor ^ " ==> " ^ mlxp_s_cast ^ " c IN " ^
    mlxp_s_span] (fun ts -> SUBGOAL_THEN (hd ts) (LABEL_TAC "spn")) THENL
   [X_GEN_TAC `c:int^2^2->R` THEN DISCH_THEN(LABEL_TAC "cc") THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET_GEN THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:int^2^2->R` THEN DISCH_TAC THEN
      USE_THEN "castin" MATCH_MP_TAC THEN USE_THEN "csubs" MATCH_MP_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC FUN_IN_IMAGE THEN USE_THEN "cc" ACCEPT_TAC];
    ALL_TAC];;

let MLXP_SPAN_CORE = mlxp_prove
 (mlxp_core_tm,
  mlxp_core_tac_1 THEN mlxp_core_tac_2 THEN
  MLCM_CTX_TAC
   ["Fr"; "FST " ^ mlcm_s_h1 "Fr"; "SND " ^ mlcm_s_h1 "Fr";
    "\\z. ee (" ^ mlxp_s_xi "Fr" ^ " z)";
    "IMAGE " ^ mlxp_s_cast ^ " " ^ mlcm_s_cor] (fun ts ->
    let inst = BETA_RULE(REWRITE_RULE[PAIR]
                 (ISPECL ts MLXP_SPAN_ONTO_INJECTIVE)) in
    let cs = conjuncts(lhand(concl inst)) in
    SUBGOAL_THEN (el 3 cs) ASSUME_TAC THENL
     [MLCM_USE ["xiF"; "eeh"] (fun ths -> ACCEPT_TAC
       (MATCH_MP MODULE_HOMOMORPHISM_COMPOSE_ALT (end_itlist CONJ ths)));
      ALL_TAC] THEN
    SUBGOAL_THEN (el 4 cs) ASSUME_TAC THENL
     [X_GEN_TAC `y:int^2^2->F` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:int^2^2->R`
       (CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "cc"))) THEN
      MLCM_USE ["csubs"; "cc"] (fun ths ->
        LABEL_TAC "ch" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
      CONJ_TAC THENL
       [MLCM_USE ["gk"; "ch"] (fun ths ->
          SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
        USE_THEN "spn" MATCH_MP_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        MLCM_USE ["xiO"; "ch"] (fun ths -> ACCEPT_TAC
         (MATCH_MP (MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER (el 0 ths))
                   (el 1 ths)));
        ALL_TAC] THEN
      MLCM_USE ["esur"; "cc"] (fun ths ->
        MP_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
      DISCH_THEN(fun th ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var("y0",type_of v))
         (CONJUNCTS_THEN2 (LABEL_TAC "y0m") (SUBST_ALL_TAC o SYM)) th) THEN
      MLCM_USE ["onto"; "y0m"] (fun ths ->
        MP_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
      DISCH_THEN(fun th ->
        let v = fst(dest_exists(concl th)) in
        X_CHOOSE_THEN (mk_var("x0",type_of v))
         (CONJUNCTS_THEN2 (LABEL_TAC "x0m") (LABEL_TAC "x0e")) th) THEN
      MLCM_USE ["ein"; "x0m"] (fun ths ->
        LABEL_TAC "exc" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
      MLCM_USE ["csubs"; "exc"] (fun ths ->
        LABEL_TAC "exh" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
      MLCM_CTX_TAC [mlxp_s_cast ^ " (e x0)"] (fun us ->
        EXISTS_TAC (hd us)) THEN
      CONJ_TAC THENL
       [MLCM_USE ["spn"; "exc"] (fun ths ->
          ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
        MLCM_USE ["gk"; "exh"] (fun ths ->
          SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
        USE_THEN "x0e" SUBST1_TAC THEN REFL_TAC];
      ALL_TAC] THEN
    MP_TAC inst THEN ANTS_TAC THENL
     [MLCM_HYPS_TAC; DISCH_THEN(LABEL_TAC "inj")]) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:int^2^2->F` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "zs") (LABEL_TAC "zx")) THEN
    USE_THEN "inj" MATCH_MP_TAC THEN
    CONJ_TAC THENL [USE_THEN "zs" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "zx" SUBST1_TAC THEN
    MLCM_USE ["eeh"] (fun ths -> ACCEPT_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID
      (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN (hd ths))));
    ALL_TAC] THEN
  MLCM_CTX_TAC ["x IN group_carrier " ^ mlcm_s_mo] (fun us ->
    X_GEN_TAC (rand(rator(hd us)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "xin") (LABEL_TAC "xz")) THEN
  MLCM_USE ["ein"; "xin"] (fun ths ->
    LABEL_TAC "exc" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  MLCM_USE ["csubs"; "exc"] (fun ths ->
    LABEL_TAC "exh" (MATCH_MP (el 0 ths) (el 1 ths))) THEN
  USE_THEN "inj" MATCH_MP_TAC THEN CONJ_TAC THENL
   [MLCM_USE ["spn"; "exc"] (fun ths ->
      ACCEPT_TAC(MATCH_MP (el 0 ths) (el 1 ths)));
    MLCM_USE ["gk"; "exh"] (fun ths ->
      SUBST1_TAC(MATCH_MP (el 0 ths) (el 1 ths))) THEN
    USE_THEN "xz" SUBST1_TAC THEN
    MLCM_USE ["cgh"] (fun ths ->
      ACCEPT_TAC(MATCH_MP GROUP_HOMOMORPHISM_OF_ID (hd ths)))]);;

(* ========================================================================= *)
(* 10. THE OPERATOR OVER A FIELD IS INJECTIVE ON THE SPAN OF THE CORNER      *)
(* (ML_XI_LEVEL_SPAN_INJECTIVE); the same for a ring Ap over O (hAp) and a   *)
(* field Fr over Ap (jf), with the span written as in the theorems on the    *)
(* multiplicity at a point of the corner: the span over Fr of the classes x  *)
(* |-> jf (hAp (y x)), y in the corner (ML_XI_LEVEL_POINT_INJECTIVE).        *)
(* ========================================================================= *)

let ML_XI_LEVEL_SPAN_INJECTIVE =
  let vs,bod = strip_forall(concl MLXP_SPAN_CORE) in
  GENL vs (DISCH (lhand bod)
    (CONJUNCT1(UNDISCH(SPECL vs MLXP_SPAN_CORE))));;

let MLXP_COEFF_MAP_COMPOSE = prove
 (`!M (H:int->bool) (h:A->B) (j:B->C).
        cohcarrier_coeff_map M H (\v. j (h v)) =
        \y. RESTRICTION (cohcarrier_gamma_h M H) (\x. j (h (y x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; cohcarrier_coeff_map; o_DEF]);;

let mlxp_ap = `Ap:P ring`;;
let mlxp_hap = mk_var("hAp",mk_fun_ty mlcl_tyo `:P`);;
let mlxp_jfp = `jf:P->F`;;
let mlxp_pvars =
  mlxp_vars @ [mlxp_n0; mlxp_ap; mlxp_hap; mlxp_fr; mlxp_jfp];;

let mlxp_point_tm =
  let parse = mlcm_parse_ctx mlxp_pvars in
  list_mk_forall(mlxp_pvars,
    mk_imp(list_mk_conj(mlxp_hyps @
       [mlxp_lev; parse "ring_homomorphism (O,Ap) hAp"; mlxp_fld;
        parse "ring_homomorphism (Ap,Fr) jf"]),
      parse
       ("!z. z IN module_span Fr " ^ mlcm_s_h1 "Fr" ^
        " (IMAGE (\\y. RESTRICTION (cohcarrier_gamma_h N " ^ mlcm_s_top ^
        ") (\\x. jf (hAp (y x)))) " ^ mlcm_s_cor ^ ") /\\ " ^
        mlxp_s_xi "Fr" ^ " z = " ^ mlxp_s_idf ^ " ==> z = " ^
        mlxp_s_idf)));;

let ML_XI_LEVEL_POINT_INJECTIVE = mlxp_prove
 (mlxp_point_tm,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let hF,hO = match rev cs with
        a::_::b::_ -> a,b
      | _ -> failwith "ML_XI_LEVEL_POINT_INJECTIVE" in
    let hc = REWRITE_RULE[o_DEF]
              (MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ hO hF)) in
    MP_TAC(ISPECL (mlxp_vars @ [mlxp_n0; mlxp_fr; rand(concl hc)])
             ML_XI_LEVEL_SPAN_INJECTIVE) THEN
    ANTS_TAC THENL
     [W(fun (_,w) -> ACCEPT_TAC(mlcm_prove_conj (hc::cs) w)); ALL_TAC]) THEN
  REWRITE_TAC[MLXP_COEFF_MAP_COMPOSE]);;

the_interface := ml_aut_xi_positive_saved_interface;;
type_invention_error := ml_aut_xi_positive_saved_tie;;
