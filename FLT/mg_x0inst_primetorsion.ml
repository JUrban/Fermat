(* ========================================================================= *)
(* THE PRIME TORSION AT A MAXIMAL IDEAL OF THE HECKE ALGEBRA ON J_0(M).      *)
(*                                                                           *)
(*  - EXISTS_PRIME_TORSION_OF_IS_MAXIMAL: for a level M other than 0, an     *)
(*    algebraically closed field k algebraic over the rationals, a maximal   *)
(*    ideal m of hecke_alg and a number q that is a unit modulo m, every     *)
(*    class of jzero k h M killed by m (for hecke_module_bar k h M) is       *)
(*    killed by a prime other than q.                                        *)
(*                                                                           *)
(* The proof. hecke_module_bar k h M is the homomorphism                     *)
(* cohcarrier_heckedata_op_alg_hom of a commuting family of endomorphisms of *)
(* jzero k h M: the Hecke operators when they commute, the zero family       *)
(* otherwise. It is a ring epimorphism from hecke_alg onto the operator      *)
(* subalgebra of the family, and its kernel kills jzero k h M                *)
(* (COHCARRIER_HECKEDATA_OP_ALG_HOM_EPIMORPHISM, _EQ_0). The operator        *)
(* subalgebra is a finitely generated module over the integers: for the      *)
(* Hecke operators this is the theorem HECKE_SUBALGEBRA_BAR_FG of            *)
(* FLT/mg_jzero_heckefg.ml; for the zero                                     *)
(* family the subalgebra consists of integer multiples of the identity       *)
(* (COHCARRIER_HECKEDATA_OP_SUBALGEBRA_TRIVIAL_FAMILY). The rest is algebra  *)
(* (MODULE_MAXIMAL_IDEAL_TORSION_PRIME_POW of FLT/mg_fg_maximal.ml): if      *)
(* m contains the kernel, hecke_alg / m is a field that is a finitely        *)
(* generated module over the integers, so its characteristic p is a prime;   *)
(* p is not q since q is a unit modulo m, and p lies in m and acts as the    *)
(* p-th power. If m does not contain the kernel, the class is the identity.  *)
(*                                                                           *)
(* The lemmas on Hecke data and the lemma                                    *)
(* GROUP_HOMOMORPHISM_HECKE_OPERATOR_ALONG (the argument of                  *)
(* HECKE_PIC0_BAR_HOMOMORPHISM of FLT/jzerohecke_opcomm.ml, for the          *)
(* operator that is the zero map when its inputs fail) stand in the first    *)
(* sections.                                                                 *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines (num on top,   *)
(* then real, then int) and restores the interface and the type invention    *)
(* flag at its end.                                                          *)
(* ========================================================================= *)

let mg_x0inst_primetorsion_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_int();; prioritize_num();;
prioritize_complex();; prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_jzero_heckefg.ml";;
type_invention_error := false;;
needs "FLT/mg_fg_maximal.ml";;
type_invention_error := true;;

let mg_x0inst_primetorsion_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The zero of the bicommutant of a commuting family.                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_BICOMMUTANT_FAMILY_RING_0 = prove
 (`!r G (e:A->B->B) hs.
        module r (G,e) /\
        (!h. h IN hs ==> module_homomorphism r ((G,e),(G,e)) h) /\
        (!h h' x. h IN hs /\ h' IN hs /\ x IN group_carrier G
                  ==> h(h' x) = h'(h x))
        ==> ring_0 (module_bicommutant_family r (G,e) hs) =
            RESTRICTION (group_carrier G) (\x. group_id G)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
    MATCH_MP MODULE_BICOMMUTANT_FAMILY));;

(* ------------------------------------------------------------------------- *)
(* The homomorphism of Hecke data is a ring epimorphism onto the             *)
(* operator subalgebra, and an element of its kernel kills the module        *)
(* (the zero of the bicommutant is the zero map).                            *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_OP_ALG_HOM_EPIMORPHISM = prove
 (`!r (U:B group) (e:A->B->B) (gens:G->bool) op.
        module r (U,e) /\
        (!i. i IN gens ==> module_homomorphism r ((U,e),(U,e)) (op i)) /\
        (!i j y. i IN gens /\ j IN gens /\ y IN group_carrier U
                 ==> op i (op j y) = op j (op i y))
        ==> ring_epimorphism
             (poly_ring r gens,
              cohcarrier_heckedata_op_subalgebra r (U,e) gens op)
             (cohcarrier_heckedata_op_alg_hom r (U,e) gens op)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    MATCH_MP COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  FIRST_ASSUM(ASSUME_TAC o
    REWRITE_RULE[cohcarrier_heckedata_op_subalgebra] o
    MATCH_MP COHCARRIER_HECKEDATA_OP_SUBALGEBRA) THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra; ring_epimorphism;
              RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

let COHCARRIER_HECKEDATA_OP_ALG_HOM_EQ_0 = prove
 (`!r (U:B group) (e:A->B->B) (gens:G->bool) op t y.
        module r (U,e) /\
        (!i. i IN gens ==> module_homomorphism r ((U,e),(U,e)) (op i)) /\
        (!i j z. i IN gens /\ j IN gens /\ z IN group_carrier U
                 ==> op i (op j z) = op j (op i z)) /\
        cohcarrier_heckedata_op_alg_hom r (U,e) gens op t =
        ring_0 (cohcarrier_heckedata_op_subalgebra r (U,e) gens op) /\
        y IN group_carrier U
        ==> cohcarrier_heckedata_op_alg_hom r (U,e) gens op t y =
            group_id U`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra;
              CONJUNCT2 SUBRING_GENERATED] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `U:B group`; `e:A->B->B`; `IMAGE (op:G->B->B) gens`]
   MODULE_BICOMMUTANT_FAMILY_RING_0) THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Over the integers the operator subalgebra of the zero family consists of  *)
(* integer multiples of the identity, so it is a finitely generated module   *)
(* over the integers.                                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_OP_SUBALGEBRA_TRIVIAL_FAMILY = prove
 (`!(U:B group) (gens:G->bool).
        abelian_group U
        ==> finitely_generated_module integer_ring
             (algebra_module
               (integer_ring,
                cohcarrier_heckedata_op_subalgebra integer_ring
                  (U,(\a c. group_zpow U c a)) gens (\l c. group_id U))
               (ring_of_int
                 (cohcarrier_heckedata_op_subalgebra integer_ring
                   (U,(\a c. group_zpow U c a)) gens (\l c. group_id U))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module integer_ring (U:B group,(\a c. group_zpow U c a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h. h IN IMAGE (\(l:G) (c:B). group_id (U:B group)) gens
         ==> module_homomorphism integer_ring
              ((U,(\a c. group_zpow U c a)),(U,(\a c. group_zpow U c a)))
              h) /\
    (!h h' x. h IN IMAGE (\(l:G) (c:B). group_id (U:B group)) gens /\
              h' IN IMAGE (\(l:G) (c:B). group_id U) gens /\
              x IN group_carrier U
              ==> h (h' x) = h' (h x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[FST; GROUP_HOMOMORPHISM_TRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `U:B group`; `\a c. group_zpow (U:B group) c a`;
    `IMAGE (\(l:G) (c:B). group_id (U:B group)) gens`]
   MODULE_BICOMMUTANT_FAMILY_SCALAR) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `U:B group`; `\a c. group_zpow (U:B group) c a`;
    `IMAGE (\(l:G) (c:B). group_id (U:B group)) gens`]
   MODULE_BICOMMUTANT_FAMILY_RING_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  MATCH_MP_TAC
   FINITELY_GENERATED_INTEGER_MODULE_SUBRING_GENERATED_RING_OF_INT THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `f:B->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN MP_TAC)) THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:G` (SUBST1_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `&0:int` THEN ASM_REWRITE_TAC[RING_OF_INT_0];
    DISCH_THEN(X_CHOOSE_THEN `a:int` (SUBST1_TAC o CONJUNCT1)) THEN
    EXISTS_TAC `a:int` THEN
    FIRST_ASSUM(MP_TAC o SPEC `a:int` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
    REWRITE_TAC[INTEGER_RING_OF_INT; I_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The prime torsion at a maximal ideal for Hecke data. If the operator      *)
(* subalgebra is a finitely generated module over the integers, m is a       *)
(* maximal ideal of the polynomial ring and q is a unit modulo m, then every *)
(* element killed by m is killed by a prime other than q.                    *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_HECKEDATA_MAXIMAL_IDEAL_TORSION_PRIME_POW = prove
 (`!r (U:B group) (e:A->B->B) (gens:G->bool) op q m.
        module r (U,e) /\
        (!i. i IN gens ==> module_homomorphism r ((U,e),(U,e)) (op i)) /\
        (!i j y. i IN gens /\ j IN gens /\ y IN group_carrier U
                 ==> op i (op j y) = op j (op i y)) /\
        finitely_generated_module integer_ring
          (algebra_module
            (integer_ring,cohcarrier_heckedata_op_subalgebra r (U,e) gens op)
            (ring_of_int
              (cohcarrier_heckedata_op_subalgebra r (U,e) gens op))) /\
        maximal_ideal (poly_ring r gens) m /\
        ring_unit (quotient_ring (poly_ring r gens) m)
                  (ring_of_num (quotient_ring (poly_ring r gens) m) q)
        ==> !x. x IN group_carrier U /\
                (!t. t IN m
                     ==> cohcarrier_heckedata_op_alg_hom r (U,e) gens op t x =
                         group_id U)
                ==> ?p. prime p /\ ~(p = q) /\
                        group_pow U x p = group_id U`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`poly_ring (r:A ring) (gens:G->bool)`;
    `cohcarrier_heckedata_op_subalgebra (r:A ring) (U:B group,e:A->B->B)
       (gens:G->bool) op`;
    `cohcarrier_heckedata_op_alg_hom (r:A ring) (U:B group,e:A->B->B)
       (gens:G->bool) op`;
    `U:B group`;
    `cohcarrier_heckedata_op_alg_hom (r:A ring) (U:B group,e:A->B->B)
       (gens:G->bool) op`;
    `q:num`; `m:((G->num)->A)->bool`; `x:B`]
   MODULE_MAXIMAL_IDEAL_TORSION_PRIME_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `U:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`]
     MODULE_COHCARRIER_HECKEDATA_MODULE) THEN
    ASM_REWRITE_TAC[cohcarrier_heckedata_module];
    MATCH_MP_TAC COHCARRIER_HECKEDATA_OP_ALG_HOM_EPIMORPHISM THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:(G->num)->A`; `z:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COHCARRIER_HECKEDATA_OP_ALG_HOM_EQ_0 THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke operator along l is a group endomorphism of jzero k h n: the    *)
(* Hecke correspondence when its inputs hold (CURVE_PIC0_CORRESPONDENCE),    *)
(* the zero map otherwise.                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_HECKE_OPERATOR_ALONG = prove
 (`!(k:B ring) (h:real->B) (n:num) (l:num).
        group_homomorphism (jzero k h n,jzero k h n)
                           (hecke_operator_along k h n l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_operator_along] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[hecke_inputs_along] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `modular_function_field_bar (k:B ring) (h:real->B) n`;
    `modular_function_field_bar (k:B ring) (h:real->B) ((n:num) * l)`;
    `laurent_const (k:B ring)`; `hecke_beta_bar (k:B ring) n l`;
    `hecke_alpha_bar (k:B ring) n l`] CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[hecke_alpha_bar; hecke_beta_bar] THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[jzero] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_pic0_bar; hecke_div_bar;
              modular_function_field_bar]);;

(* ------------------------------------------------------------------------- *)
(* The prime torsion at a maximal ideal of the Hecke algebra: a class of     *)
(* jzero k h M killed by a maximal ideal m of hecke_alg, with q a unit       *)
(* modulo m, is killed by a prime other than q. hecke_module_bar k h M is    *)
(* the homomorphism of the Hecke operators when they commute and that of the *)
(* zero family otherwise; in both cases the theorem on Hecke data applies.   *)
(* ------------------------------------------------------------------------- *)

let EXISTS_PRIME_TORSION_OF_IS_MAXIMAL = prove
 (`!(k:B ring) (h:real->B) M q m x.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
    maximal_ideal hecke_alg m /\
    ring_unit (quotient_ring hecke_alg m)
      (ring_of_num (quotient_ring hecke_alg m) q) /\
    x IN hecke_torsion (jzero k h M,hecke_module_bar k h M) m
    ==> ?p. prime p /\ ~(p = q) /\
            group_pow (jzero k h M) x p = group_id (jzero k h M)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_torsion; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `abelian_group (jzero (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      MODULE_HECKE_MODULE_BAR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jzero (k:B ring) (h:real->B) M,(\a c. group_zpow (jzero k h M) c a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_bar] THEN COND_CASES_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM]
    COHCARRIER_HECKEDATA_MAXIMAL_IDEAL_TORSION_PRIME_POW) THEN
  ASM_REWRITE_TAC[GSYM hecke_alg] THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_REWRITE_TAC[FST; GROUP_HOMOMORPHISM_HECKE_OPERATOR_ALONG];
      FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [hecke_operators_commute_bar]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC HECKE_SUBALGEBRA_BAR_FG THEN ASM_REWRITE_TAC[]];
    CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
      ASM_REWRITE_TAC[FST; GROUP_HOMOMORPHISM_TRIVIAL];
      MATCH_MP_TAC COHCARRIER_HECKEDATA_OP_SUBALGEBRA_TRIVIAL_FAMILY THEN
      ASM_REWRITE_TAC[]]]);;

the_interface := mg_x0inst_primetorsion_saved_interface;;
type_invention_error := mg_x0inst_primetorsion_saved_tie;;
