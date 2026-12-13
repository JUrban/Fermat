(* ========================================================================= *)
(* The determinant on the inertia group at a prime q that divides the level  *)
(* once, at a point of the rational Hecke algebra of J_1(M)                  *)
(* (MG_DET_INERTIA_PT).                                                      *)
(*                                                                           *)
(* Second of three files. The first, FLT/mg_det_inertia.ml,                  *)
(* has the general statement                                                 *)
(* (GALOIS_REP_ADIC_DET_OF_FROBENIUS_CLASS); the third,                      *)
(* FLT/mg_det_inertia_tate.ml, the form in the algebra itself.               *)
(*                                                                           *)
(* The rational Hecke algebra hk of a Hecke module (G,e) is defined in       *)
(* FLT/jonetatecomm.ml as the subring that the Hecke operators and the       *)
(* scalars of Q_p generate in the bicommutant of the operators on the        *)
(* rational Tate module V. The second section makes its structure usable:    *)
(* RATIONAL_HECKE_ALGEBRA_ONE (the elements are extensional Q_p-linear       *)
(* endomorphisms of V that commute with everything that commutes with the    *)
(* operators; the ring operations; V is a module over hk by evaluation) and  *)
(* RATIONAL_HECKE_ALGEBRA_ONE_APPLY (the same in applied form).              *)
(*                                                                           *)
(* The third section is about J_1(M): jone k h M is a Hecke module           *)
(* (MODULE_HECKE_MODULE_ONE_BAR, the statement of a local lemma of           *)
(* FLT/jonetatecomm.ml), and the diamond operators <d> of hk satisfy         *)
(* <1> = 1, <d> = <d'> for d = d' modulo M, <d d'> = <d> <d'> and <d>^n =    *)
(* <d^n> for d, d' prime to M (RATIONAL_DIAMOND_ONE_JONE_ONE, _CONG, _MUL,   *)
(* _POW; from DIAMOND_ONE_BAR_MUL_OF_COPRIME of FLT/jonediamondcomm.ml       *)
(* and EXISTS_IS_DIAMOND_AUT of FLT/jonediamondaut.ml).                      *)
(*                                                                           *)
(* The last section: for a ring homomorphism lam of hk into the fraction     *)
(* field fK of an integrally closed domain ro, lam<c> is a root of unity, so *)
(* its inverse lies in ro, and the inverses are multiplicative               *)
(* (MG_DIAMOND_POINT, MG_DIAMOND_POINT_INVERSE); MG_DET_INERTIA_PT is then   *)
(* GALOIS_REP_ADIC_DET_OF_FROBENIUS_CLASS with ev(l) the inverse of lam<l>.  *)
(*                                                                           *)
(* Loading. FLT/jzeroopenstab.ml and FLT/modcurve_x1bar.ml are               *)
(* used by the third file only; they are loaded here so that the three files *)
(* have one chain of needs lines. The prioritize calls between the needs     *)
(* lines are such that in a fresh load every file of the closure is read     *)
(* under the numeral priorities of a fresh load of the needs line that       *)
(* brings it. The file reads its own text under prioritize_int, _real,       *)
(* _complex, _num with type_invention_error on, and restores the interface   *)
(* and the flag at the end. No new definitions.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 25 theorems of this file are kept.  *)

let mg_det_inertia_hecke_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_det_inertia.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jonediamondaut.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/jonehecke_diamondcomm.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzeroopenstab.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_x1bar.ml";;
type_invention_error := mg_det_inertia_hecke_saved_tie;;

let mg_det_inertia_hecke_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Finitely many properties that hold from some point on hold together from  *)
(* some point on.                                                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_IMP_UNIFORM_EVENTUALLY = prove
 (`!(P:A->num->bool) s.
        FINITE s /\ (!x. x IN s ==> ?n. !m. n <= m ==> P x m)
        ==> ?n. !x m. x IN s /\ n <= m ==> P x m`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `f:A->num`) THEN
  MP_TAC(ISPEC `IMAGE (f:A->num) s` num_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC[LE_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* A module over a ring is a module over every subring generated in it: the  *)
(* statement and the proof of MODULE_SUBRING_GENERATED of                    *)
(* FLT/dsreseigen.ml, which is outside the closure of this file.             *)
(* ------------------------------------------------------------------------- *)

let MG_MODULE_SUBRING_GENERATED = prove
 (`!(r:A ring) s (G:B group) (e:A->B->B).
        module r (G,e) ==> module (subring_generated r s) (G,e)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`]
    RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
  REWRITE_TAC[module_def; SUBSET; CONJUNCT2 SUBRING_GENERATED] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bicommutant of an indexed family op w, w in gens, of pairwise         *)
(* commuting endomorphisms of a module M (any pair): MODULE_BICOMMUTANT_     *)
(* FAMILY, _SCALAR and _MODULE of Library/linear_algebra.ml in one           *)
(* statement, with the hypotheses in the form of FLT/heckedata.ml. Its       *)
(* elements are the extensional endomorphisms that commute with every        *)
(* endomorphism commuting with the op w; the operations are pointwise and    *)
(* composition; the scalars and the op w are in it; M is a module over it by *)
(* evaluation.                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULE_BICOMMUTANT_FAMILY_INDEXED = prove
 (`!r (M:B group#(A->B->B)) (gens:G->bool) (op:G->B->B).
        module r M /\
        (!w. w IN gens ==> module_homomorphism r (M,M) (op w)) /\
        (!w w' x. w IN gens /\ w' IN gens /\ x IN group_carrier(FST M)
                  ==> op w (op w' x) = op w' (op w x))
        ==> (!f. f IN ring_carrier
                       (module_bicommutant_family r M (IMAGE op gens))
                 ==> EXTENSIONAL (group_carrier(FST M)) f /\
                     module_homomorphism r (M,M) f /\
                     !f'. module_homomorphism r (M,M) f' /\
                          (!w x. w IN gens /\ x IN group_carrier(FST M)
                                 ==> f'(op w x) = op w (f' x))
                          ==> !x. x IN group_carrier(FST M)
                                  ==> f(f' x) = f'(f x)) /\
            ring_0(module_bicommutant_family r M (IMAGE op gens)) =
              RESTRICTION (group_carrier(FST M)) (\x. group_id(FST M)) /\
            ring_1(module_bicommutant_family r M (IMAGE op gens)) =
              RESTRICTION (group_carrier(FST M)) (\x. x) /\
            ring_neg(module_bicommutant_family r M (IMAGE op gens)) =
              (\f. RESTRICTION (group_carrier(FST M))
                     (\x. group_inv (FST M) (f x))) /\
            ring_add(module_bicommutant_family r M (IMAGE op gens)) =
              (\f f'. RESTRICTION (group_carrier(FST M))
                        (\x. group_mul (FST M) (f x) (f' x))) /\
            ring_mul(module_bicommutant_family r M (IMAGE op gens)) =
              (\f f'. RESTRICTION (group_carrier(FST M)) (\x. f(f' x))) /\
            (!a. a IN ring_carrier r
                 ==> RESTRICTION (group_carrier(FST M)) (SND M a) IN
                     ring_carrier
                      (module_bicommutant_family r M (IMAGE op gens))) /\
            (!w. w IN gens
                 ==> RESTRICTION (group_carrier(FST M)) (op w) IN
                     ring_carrier
                      (module_bicommutant_family r M (IMAGE op gens))) /\
            module (module_bicommutant_family r M (IMAGE op gens))
                   (FST M,(\t y. t y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `gens:G->bool`; `op:G->B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module (r:A ring) (G:B group,e:A->B->B) /\
    (!h. h IN IMAGE (op:G->B->B) gens
         ==> module_homomorphism r ((G,e),(G,e)) h) /\
    (!h h' x. h IN IMAGE op gens /\ h' IN IMAGE op gens /\
              x IN group_carrier G
              ==> h(h' x) = h'(h x))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP MODULE_BICOMMUTANT_FAMILY th) THEN
    STRIP_ASSUME_TAC(MATCH_MP MODULE_BICOMMUTANT_FAMILY_SCALAR th) THEN
    ASSUME_TAC(REWRITE_RULE[I_DEF]
     (MATCH_MP MODULE_BICOMMUTANT_FAMILY_MODULE th))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    GEN_TAC THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM]
       RING_HOMOMORPHISM_IN_CARRIER)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:G` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
    ASM_REWRITE_TAC[ETA_AX]]);;

(* ========================================================================= *)
(* The rational Hecke algebra of a Hecke module (G,e): the subring of the    *)
(* bicommutant of the operators rational_hecke_rep_one e t on the rational   *)
(* Tate module of G that the operators and the scalars of Q_p generate       *)
(* (rational_hecke_algebra_one of FLT/jonetatecomm.ml, through               *)
(* cohcarrier_heckedata_op_subalgebra of FLT/heckedata.ml).                  *)
(* ========================================================================= *)

let RATIONAL_HECKE_ALGEBRA_ONE_EXPAND = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
        rational_hecke_algebra_one G p e =
        subring_generated
         (module_bicommutant_family (padic_number_field p)
           (rational_tate_module G p)
           (IMAGE (rational_hecke_rep_one e) (ring_carrier hecke_alg_one)))
         (IMAGE (\t. RESTRICTION
                      (group_carrier(FST(rational_tate_module G p)))
                      (rational_hecke_rep_one e t))
                (ring_carrier hecke_alg_one) UNION
          IMAGE (\a. RESTRICTION
                      (group_carrier(FST(rational_tate_module G p)))
                      (SND(rational_tate_module G p) a))
                (ring_carrier(padic_number_field p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rational_hecke_algebra_one] THEN
  GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RATOR_CONV o RAND_CONV)
   [GSYM PAIR] THEN
  PURE_REWRITE_TAC[cohcarrier_heckedata_op_subalgebra] THEN
  REWRITE_TAC[PAIR]);;

(* ------------------------------------------------------------------------- *)
(* The operators of a Hecke module on the rational Tate module are Q_p-      *)
(* linear and commute.                                                       *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_REP_ONE_FAMILY = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
        prime p /\ module hecke_alg_one (G,e)
        ==> module (padic_number_field p) (rational_tate_module G p) /\
            (!t. t IN ring_carrier hecke_alg_one
                 ==> module_homomorphism (padic_number_field p)
                      (rational_tate_module G p,rational_tate_module G p)
                      (rational_hecke_rep_one e t)) /\
            (!t t' y. t IN ring_carrier hecke_alg_one /\
                      t' IN ring_carrier hecke_alg_one /\
                      y IN group_carrier(FST(rational_tate_module G p))
                      ==> rational_hecke_rep_one e t
                           (rational_hecke_rep_one e t' y) =
                          rational_hecke_rep_one e t'
                           (rational_hecke_rep_one e t y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[MODULE_RATIONAL_TATE_MODULE] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:((num+num)->num)->int` THEN DISCH_TAC THEN
    REWRITE_TAC[rational_hecke_rep_one] THEN
    MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_SMUL th; MATCH_MP MODULE_SMUL_MUL th]);
    MAP_EVERY X_GEN_TAC
     [`t:((num+num)->num)->int`; `t':((num+num)->num)->int`;
      `y:num->A`] THEN
    STRIP_TAC THEN REWRITE_TAC[rational_hecke_rep_one; FUN_EQ_THM] THEN
    X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `(y:num->A) n IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th)]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The structure of the rational Hecke algebra hk of a Hecke module (G,e).   *)
(* Its elements are extensional Q_p-linear endomorphisms of the rational     *)
(* Tate module V that commute with every Q_p-linear endomorphism commuting   *)
(* with the Hecke operators; 0 and 1 are the constant and the identity map,  *)
(* the sum is pointwise, the product is composition (all restricted to V);   *)
(* the scalars of Q_p and the Hecke operators are in hk; V is a module over  *)
(* hk by evaluation.                                                         *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_ONE = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
        prime p /\ module hecke_alg_one (G,e)
        ==> (!x. x IN ring_carrier(rational_hecke_algebra_one G p e)
                 ==> EXTENSIONAL
                      (group_carrier(FST(rational_tate_module G p))) x /\
                     module_homomorphism (padic_number_field p)
                      (rational_tate_module G p,rational_tate_module G p) x /\
                     !f. module_homomorphism (padic_number_field p)
                          (rational_tate_module G p,
                           rational_tate_module G p) f /\
                         (!t y. t IN ring_carrier hecke_alg_one /\
                                y IN group_carrier
                                      (FST(rational_tate_module G p))
                                ==> f(rational_hecke_rep_one e t y) =
                                    rational_hecke_rep_one e t (f y))
                         ==> !y. y IN group_carrier
                                       (FST(rational_tate_module G p))
                                 ==> x(f y) = f(x y)) /\
            ring_0(rational_hecke_algebra_one G p e) =
              RESTRICTION (group_carrier(FST(rational_tate_module G p)))
                (\y. group_id(FST(rational_tate_module G p))) /\
            ring_1(rational_hecke_algebra_one G p e) =
              RESTRICTION (group_carrier(FST(rational_tate_module G p)))
                (\y. y) /\
            ring_neg(rational_hecke_algebra_one G p e) =
              (\x. RESTRICTION (group_carrier(FST(rational_tate_module G p)))
                     (\y. group_inv (FST(rational_tate_module G p)) (x y))) /\
            ring_add(rational_hecke_algebra_one G p e) =
              (\x x'. RESTRICTION
                        (group_carrier(FST(rational_tate_module G p)))
                        (\y. group_mul (FST(rational_tate_module G p))
                               (x y) (x' y))) /\
            ring_mul(rational_hecke_algebra_one G p e) =
              (\x x'. RESTRICTION
                        (group_carrier(FST(rational_tate_module G p)))
                        (\y. x(x' y))) /\
            (!c. c IN ring_carrier(padic_number_field p)
                 ==> RESTRICTION
                      (group_carrier(FST(rational_tate_module G p)))
                      (SND(rational_tate_module G p) c) IN
                     ring_carrier(rational_hecke_algebra_one G p e)) /\
            (!t. t IN ring_carrier hecke_alg_one
                 ==> RESTRICTION
                      (group_carrier(FST(rational_tate_module G p)))
                      (rational_hecke_rep_one e t) IN
                     ring_carrier(rational_hecke_algebra_one G p e)) /\
            module (rational_hecke_algebra_one G p e)
                   (FST(rational_tate_module G p),(\t y. t y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `rational_tate_module (G:A group) p`;
    `ring_carrier hecke_alg_one`;
    `rational_hecke_rep_one (e:(((num+num)->num)->int)->A->A)`]
   MODULE_BICOMMUTANT_FAMILY_INDEXED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RATIONAL_HECKE_REP_ONE_FAMILY THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RATIONAL_HECKE_ALGEBRA_ONE_EXPAND] THEN
  ABBREV_TAC
   `bc = module_bicommutant_family (padic_number_field p)
          (rational_tate_module (G:A group) p)
          (IMAGE (rational_hecke_rep_one
                   (e:(((num+num)->num)->int)->A->A))
                 (ring_carrier hecke_alg_one))` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET; SUBSET];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ2_TAC THEN ASM_SMT_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN DISJ1_TAC THEN ASM_SMT_TAC[];
    MATCH_MP_TAC MG_MODULE_SUBRING_GENERATED THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same in applied form: the elements of hk map V into V and are         *)
(* additive; sums, products, 1, 0, negatives and the natural numbers of hk   *)
(* evaluated at an element of V; powers; extensionality.                     *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_ALGEBRA_ONE_APPLY = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
        prime p /\ module hecke_alg_one (G,e)
        ==> (!x y. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                   y IN group_carrier(FST(rational_tate_module G p))
                   ==> x y IN group_carrier(FST(rational_tate_module G p))) /\
            (!x y y'. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                      y IN group_carrier(FST(rational_tate_module G p)) /\
                      y' IN group_carrier(FST(rational_tate_module G p))
                      ==> x (group_mul (FST(rational_tate_module G p)) y y') =
                          group_mul (FST(rational_tate_module G p))
                            (x y) (x y')) /\
            (!x x' y. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                      x' IN ring_carrier(rational_hecke_algebra_one G p e) /\
                      y IN group_carrier(FST(rational_tate_module G p))
                      ==> ring_add (rational_hecke_algebra_one G p e) x x' y =
                          group_mul (FST(rational_tate_module G p))
                            (x y) (x' y)) /\
            (!x x' y. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                      x' IN ring_carrier(rational_hecke_algebra_one G p e) /\
                      y IN group_carrier(FST(rational_tate_module G p))
                      ==> ring_mul (rational_hecke_algebra_one G p e) x x' y =
                          x (x' y)) /\
            (!y. y IN group_carrier(FST(rational_tate_module G p))
                 ==> ring_1 (rational_hecke_algebra_one G p e) y = y) /\
            (!y. y IN group_carrier(FST(rational_tate_module G p))
                 ==> ring_0 (rational_hecke_algebra_one G p e) y =
                     group_id(FST(rational_tate_module G p))) /\
            (!x y. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                   y IN group_carrier(FST(rational_tate_module G p))
                   ==> ring_neg (rational_hecke_algebra_one G p e) x y =
                       group_inv (FST(rational_tate_module G p)) (x y)) /\
            (!n y. y IN group_carrier(FST(rational_tate_module G p))
                   ==> ring_of_num (rational_hecke_algebra_one G p e) n y =
                       group_pow (FST(rational_tate_module G p)) y n) /\
            (!x y n. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                     y IN group_carrier(FST(rational_tate_module G p))
                     ==> x (group_pow (FST(rational_tate_module G p)) y n) =
                         group_pow (FST(rational_tate_module G p)) (x y) n) /\
            (!x x'. x IN ring_carrier(rational_hecke_algebra_one G p e) /\
                    x' IN ring_carrier(rational_hecke_algebra_one G p e) /\
                    (!y. y IN group_carrier(FST(rational_tate_module G p))
                         ==> x y = x' y)
                    ==> x = x')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_HECKE_ALGEBRA_ONE) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    MAP_EVERY (fun l ->
      ASSUME_TAC(REWRITE_RULE[] (MATCH_MP l (last(CONJUNCTS th)))))
     [MODULE_SMUL; MODULE_SMUL_MUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL;
      MODULE_1_SMUL; MODULE_0_SMUL; MODULE_NEG_SMUL; MODULE_OF_NUM_SMUL;
      MODULE_SMUL_POW] THEN
    ASSUME_TAC(CONJUNCT1 th)) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(rational_tate_module (G:A group) p))` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* The Hecke module of J_1(M) and its diamond operators.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* jone k h M is a module over hecke_alg_one by hecke_module_one_bar k h M:  *)
(* top-level copies, with their proofs, of the local lemmas                  *)
(* hecke_operator_one_along_group_homomorphism,                              *)
(* hecke_diamond_gen_bar_group_homomorphism and module_hecke_module_one_bar  *)
(* of JONE_GALOIS_SMUL_HECKE_ALG_ONE_SMUL (FLT/jonetatecomm.ml).             *)
(* ------------------------------------------------------------------------- *)

let HECKE_OPERATOR_ONE_ALONG_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M l.
        group_homomorphism (jone k h M,jone k h M)
                           (hecke_operator_one_along k h M l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_operator_one_along] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[hecke_inputs_one_along; x1_function_field_bar]) THEN
  SUBGOAL_THEN `field (k:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`;
    `laurent_base_change (rational_field,k) (h:real->B) (x1_function_field M)`;
    `laurent_base_change (rational_field,k) (h:real->B)
      (x1x0_function_field_c rational_field M (M * l))`;
    `laurent_const (k:B ring)`;
    `hecke_beta_one_bar (k:B ring) M l`;
    `hecke_alpha_one_bar (k:B ring) M l`] CURVE_PIC0_CORRESPONDENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[hecke_alpha_one_bar; hecke_beta_one_bar;
                hecke_beta_one_bar_of; hecke_beta_one_bar_ring_hom_of] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_CONST];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[jone; x1_function_field_bar] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_pic0_one_bar; hecke_div_one_bar]);;

let HECKE_DIAMOND_GEN_BAR_GROUP_HOMOMORPHISM = prove
 (`!(k:B ring) (h:real->B) M i.
        field k
        ==> group_homomorphism (jone k h M,jone k h M)
                               (hecke_diamond_gen_bar k h M i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[hecke_diamond_gen_bar; hecke_operator_one_bar] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[HECKE_OPERATOR_ONE_ALONG_GROUP_HOMOMORPHISM;
               DIAMOND_ONE_BAR_GROUP_HOMOMORPHISM;
               X1_FUNCTION_FIELD_BAR_FIELD_EXTENSION]);;

let MODULE_HECKE_MODULE_ONE_BAR = prove
 (`!(k:B ring) (h:real->B) M.
        field k
        ==> module hecke_alg_one (jone k h M,hecke_module_one_bar k h M)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(x1_function_field_bar (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jone (k:B ring) (h:real->B) M,\a c. group_zpow (jone k h M) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jone; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. group_homomorphism (jone (k:B ring) (h:real->B) M,jone k h M) f
        ==> module_homomorphism integer_ring
             ((jone k h M,\a c. group_zpow (jone k h M) c a),
              (jone k h M,\a c. group_zpow (jone k h M) c a)) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_one_bar; hecke_eval_one_bar;
              hecke_eval_one_bar_aux; hecke_alg_one] THEN
  COND_CASES_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[cohcarrier_heckedata_module]
   (ISPECL [`integer_ring`; `jone (k:B ring) (h:real->B) M`;
            `\a c. group_zpow (jone (k:B ring) (h:real->B) M) c a`;
            `{INL l | prime l} UNION IMAGE INR (:num)`]
           MODULE_COHCARRIER_HECKEDATA_MODULE)) THEN
  ASM_SIMP_TAC[HECKE_DIAMOND_GEN_BAR_GROUP_HOMOMORPHISM] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[hecke_diamond_commute_bar]) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_TRIVIAL;
               HECKE_DIAMOND_GEN_BAR_GROUP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke module at a diamond generator is the diamond operator (the      *)
(* generators commute: HECKE_DIAMOND_COMMUTE_BAR; after the local lemma      *)
(* hecke_module_one_bar_gen of FLT/jonetatecomm.ml).                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_MODULE_ONE_BAR_DIAMOND_GEN = prove
 (`!(k:B ring) (h:real->B) M d x.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        x IN group_carrier(jone k h M)
        ==> hecke_module_one_bar k h M (diamond_gen d) x =
            diamond_one_bar k h M d x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `hecke_diamond_commute_bar (k:B ring) (h:real->B) M`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_COMMUTE_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(x1_function_field_bar (k:B ring) (h:real->B) M)`
  ASSUME_TAC THENL
   [REWRITE_TAC[x1_function_field_bar; laurent_base_change] THEN
    MATCH_MP_TAC FIELD_SUBFIELD_GENERATED THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module integer_ring
     (jone (k:B ring) (h:real->B) M,\a c. group_zpow (jone k h M) c a)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INTEGER_RING_ZPOW THEN
    ASM_SIMP_TAC[jone; ABELIAN_CURVE_PIC0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. group_homomorphism (jone (k:B ring) (h:real->B) M,jone k h M) f
        ==> module_homomorphism integer_ring
             ((jone k h M,\a c. group_zpow (jone k h M) c a),
              (jone k h M,\a c. group_zpow (jone k h M) c a)) f`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_INTEGER_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_module_one_bar; hecke_eval_one_bar;
              hecke_eval_one_bar_aux; diamond_gen] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `jone (k:B ring) (h:real->B) M`;
    `\a c. group_zpow (jone (k:B ring) (h:real->B) M) c a`;
    `{INL l | prime l} UNION IMAGE INR (:num)`;
    `hecke_diamond_gen_bar (k:B ring) (h:real->B) M`]
   COHCARRIER_HECKEDATA_OP_ALG_HOM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HECKE_DIAMOND_GEN_BAR_GROUP_HOMOMORPHISM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[hecke_diamond_commute_bar]) THEN
    ASM_SMT_TAC[HECKE_DIAMOND_GEN_BAR_GROUP_HOMOMORPHISM];
    DISCH_THEN(MP_TAC o SPEC `INR d:num+num` o CONJUNCT1 o CONJUNCT2)] THEN
  REWRITE_TAC[IN_UNION; IN_IMAGE; IN_UNIV] THEN
  ANTS_TAC THENL [DISJ2_TAC THEN MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION; HECKE_DIAMOND_GEN_BAR_INR]);;

(* ------------------------------------------------------------------------- *)
(* The diamond automorphism of 1 is the identity (it is idempotent by        *)
(* IS_DIAMOND_AUT_TRANS and IS_DIAMOND_AUT_UNIQUE, and a permutation), so    *)
(* the diamond operator of 1 on jone is the identity; the diamond operator   *)
(* of d depends on d modulo M only; and it is multiplicative on the numbers  *)
(* prime to M (DIAMOND_ONE_BAR_MUL_OF_COPRIME, whose hypotheses are          *)
(* EXISTS_IS_DIAMOND_AUT and BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C of        *)
(* FLT/jonediamondaut.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_AUT_ONE = prove
 (`!M. ~(M = 0) ==> diamond_aut M 1 = I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `diamond_aut M 1 IN
    group_carrier(galois_group (rational_field,x1_function_field M)
                               (laurent_const rational_field)) /\
    is_diamond_aut M 1 (diamond_aut M 1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`M:num`; `1`] EXISTS_IS_DIAMOND_AUT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[diamond_aut; th] THEN MP_TAC(SELECT_RULE th)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `1`; `1`; `diamond_aut M 1`; `diamond_aut M 1`]
    IS_DIAMOND_AUT_TRANS) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`M:num`; `1`; `diamond_aut M 1 o diamond_aut M 1`; `diamond_aut M 1`]
   IS_DIAMOND_AUT_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC BINOP_CONV [FUN_EQ_THM] THEN REWRITE_TAC[o_THM; I_THM] THEN
  SUBGOAL_THEN `!x y. diamond_aut M 1 x = diamond_aut M 1 y <=> x = y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PERMUTES_INJECTIVE THEN
    EXISTS_TAC `ring_carrier(x1_function_field M)` THEN
    REWRITE_TAC[ETA_AX] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_PERMUTES);
    ASM_REWRITE_TAC[]]);;

let DIAMOND_ONE_BAR_ONE = prove
 (`!(k:B ring) (h:real->B) M c.
        field k /\ ~(M = 0) ==> diamond_one_bar k h M 1 c = c`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[diamond_one_bar; diamond_aut_bar; DIAMOND_AUT_ONE;
               BASE_CHANGE_AUT_I] THEN
  MATCH_MP_TAC(SET_RULE `(!x:A. f x = x) ==> IMAGE f c = c`) THEN
  REWRITE_TAC[o_DEF; IMAGE_I; ETA_AX; GSYM FRAG_EXPANSION]);;

let DIAMOND_ONE_BAR_CONG = prove
 (`!(k:B ring) (h:real->B) M d d'.
        (d == d') (mod M)
        ==> diamond_one_bar k h M d = diamond_one_bar k h M d'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[diamond_one_bar; diamond_aut_bar] THEN
  SUBGOAL_THEN `diamond_aut M d = diamond_aut M d'`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[diamond_aut] THEN
  SUBGOAL_THEN `!s. is_diamond_aut M d s <=> is_diamond_aut M d' s`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[is_diamond_aut] THEN
  SUBGOAL_THEN
   `(coprime(d,M) <=> coprime(d',M)) /\
    (!a:int. (a == &d) (mod &M) <=> (a == &d') (mod &M))`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(d == d') (mod M)` THEN CONV_TAC NUMBER_RULE;
    UNDISCH_TAC `(d == d') (mod M)` THEN REWRITE_TAC[num_congruent] THEN
    SPEC_TAC(`&M:int`,`z:int`) THEN SPEC_TAC(`&d':int`,`y:int`) THEN
    SPEC_TAC(`&d:int`,`x:int`) THEN CONV_TAC INTEGER_RULE]);;

let DIAMOND_ONE_BAR_MUL = prove
 (`!(k:B ring) (h:real->B) M d d'.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        coprime(d,M) /\ coprime(d',M)
        ==> diamond_one_bar k h M (d * d') =
            diamond_one_bar k h M d o diamond_one_bar k h M d'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIAMOND_ONE_BAR_MUL_OF_COPRIME THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXISTS_IS_DIAMOND_AUT THEN ASM_REWRITE_TAC[];
    EXISTS_TAC
     `base_change_aut (k:B ring) (h:real->B) (x1_function_field M)
        (diamond_aut M c)` THEN
    MP_TAC(ISPECL
           [`k:B ring`; `h:real->B`; `congruence_subgroup_1 M`; `diamond_aut M
            c`]
      BASE_CHANGE_AUT_QEXP_FUNCTION_FIELD_C) THEN
    MP_TAC(SPECL [`M:num`; `c:num`] DIAMOND_AUT_IN_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[x1_function_field_bar; x1_function_field;
                    x1_function_field_c] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The diamond operators in the rational Hecke algebra of J_1(M): they are   *)
(* elements of it; on an element of the rational Tate module they act        *)
(* componentwise by diamond_one_bar; the diamond of 1 is 1; they are         *)
(* multiplicative on the numbers prime to M and depend on d modulo M only.   *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_JONE = prove
 (`!(k:B ring) (h:real->B) M. field k ==> abelian_group(jone k h M)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`hecke_alg_one`; `jone (k:B ring) (h:real->B) M`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`]
   MODULE_IMP_ABELIAN_GROUP) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR]);;

let RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A) d.
        prime p /\ module hecke_alg_one (G,e)
        ==> rational_diamond_one G p e d IN
            ring_carrier(rational_hecke_algebra_one G p e)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP RATIONAL_HECKE_ALGEBRA_ONE) THEN
  REWRITE_TAC[rational_diamond_one] THEN
  DISCH_THEN(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN
  REWRITE_TAC[diamond_gen; hecke_alg_one; POLY_VAR; IN_UNION; IN_IMAGE;
              IN_UNIV] THEN
  MESON_TAC[]);;

let RATIONAL_DIAMOND_ONE_JONE_APPLY = prove
 (`!(k:B ring) (h:real->B) M p d y.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        y IN group_carrier(FST(rational_tate_module (jone k h M) p))
        ==> rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) d y =
            (\n. diamond_one_bar k h M d (y n))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[rational_diamond_one; RESTRICTION;
                  rational_hecke_rep_one] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  MATCH_MP_TAC HECKE_MODULE_ONE_BAR_DIAMOND_GEN THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[IN_RATIONAL_TATE_MODULE; ABELIAN_GROUP_JONE]);;

let RATIONAL_DIAMOND_ONE_JONE_ONE = prove
 (`!(k:B ring) (h:real->B) M p.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p
        ==> rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) 1 =
            ring_1(rational_hecke_algebra_one (jone k h M) p
                    (hecke_module_one_bar k h M))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `p:num`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`]
   RATIONAL_HECKE_ALGEBRA_ONE_APPLY) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA; RING_1;
               MODULE_HECKE_MODULE_ONE_BAR; RATIONAL_DIAMOND_ONE_JONE_APPLY;
               DIAMOND_ONE_BAR_ONE; ETA_AX]);;

let RATIONAL_DIAMOND_ONE_JONE_CONG = prove
 (`!(k:B ring) (h:real->B) M p d d'.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ (d == d') (mod M)
        ==> rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) d =
            rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) d'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `p:num`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`]
   RATIONAL_HECKE_ALGEBRA_ONE_APPLY) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR] THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  ASM_SIMP_TAC[RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA;
               MODULE_HECKE_MODULE_ONE_BAR;
               RATIONAL_DIAMOND_ONE_JONE_APPLY] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIAMOND_ONE_BAR_CONG th]));;

let RATIONAL_DIAMOND_ONE_JONE_MUL = prove
 (`!(k:B ring) (h:real->B) M p d d'.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ coprime(d,M) /\ coprime(d',M)
        ==> ring_mul (rational_hecke_algebra_one (jone k h M) p
                       (hecke_module_one_bar k h M))
              (rational_diamond_one (jone k h M) p
                (hecke_module_one_bar k h M) d)
              (rational_diamond_one (jone k h M) p
                (hecke_module_one_bar k h M) d') =
            rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) (d * d')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) (h:real->B) M`; `p:num`;
    `hecke_module_one_bar (k:B ring) (h:real->B) M`]
   RATIONAL_HECKE_ALGEBRA_ONE_APPLY) THEN
  ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. rational_diamond_one (jone (k:B ring) (h:real->B) M) p
          (hecke_module_one_bar k h M) c IN
        ring_carrier(rational_hecke_algebra_one (jone k h M) p
                      (hecke_module_one_bar k h M))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA;
                 MODULE_HECKE_MODULE_ONE_BAR];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
  X_GEN_TAC
   `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `rational_diamond_one (jone (k:B ring) (h:real->B) M) p
      (hecke_module_one_bar k h M) d' y IN
    group_carrier(FST(rational_tate_module (jone k h M) p))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `d:num`;
    `rational_diamond_one (jone (k:B ring) (h:real->B) M) p
       (hecke_module_one_bar k h M) d' y`]
   RATIONAL_DIAMOND_ONE_JONE_APPLY) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `d':num`;
    `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   RATIONAL_DIAMOND_ONE_JONE_APPLY) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `d * d':num`;
    `y:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`]
   RATIONAL_DIAMOND_ONE_JONE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[DIAMOND_ONE_BAR_MUL; o_THM]);;

let RATIONAL_DIAMOND_ONE_JONE_POW = prove
 (`!(k:B ring) (h:real->B) M p d n.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\ coprime(d,M)
        ==> ring_pow (rational_hecke_algebra_one (jone k h M) p
                       (hecke_module_one_bar k h M))
              (rational_diamond_one (jone k h M) p
                (hecke_module_one_bar k h M) d) n =
            rational_diamond_one (jone k h M) p
              (hecke_module_one_bar k h M) (d EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_pow; EXP; RATIONAL_DIAMOND_ONE_JONE_ONE] THEN
  MATCH_MP_TAC RATIONAL_DIAMOND_ONE_JONE_MUL THEN
  ASM_REWRITE_TAC[COPRIME_LEXP]);;

(* ========================================================================= *)
(* (D) at a point of the rational Hecke algebra.                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The values of a ring homomorphism lam of the rational Hecke algebra at    *)
(* the diamonds: lam<1> = 1, lam<c> depends on c modulo M only and is        *)
(* multiplicative on the numbers prime to M.                                 *)
(* ------------------------------------------------------------------------- *)

let MG_DIAMOND_POINT = prove
 (`!(k:B ring) (h:real->B) M p (fK:C ring) lam.
        field k /\ ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\
        prime p /\
        ring_homomorphism
         (rational_hecke_algebra_one (jone k h M) p
           (hecke_module_one_bar k h M),fK) lam
        ==> (!c. lam (rational_diamond_one (jone k h M) p
                       (hecke_module_one_bar k h M) c) IN ring_carrier fK) /\
            lam (rational_diamond_one (jone k h M) p
                  (hecke_module_one_bar k h M) 1) = ring_1 fK /\
            (!c c'. (c == c') (mod M)
                    ==> lam (rational_diamond_one (jone k h M) p
                              (hecke_module_one_bar k h M) c) =
                        lam (rational_diamond_one (jone k h M) p
                              (hecke_module_one_bar k h M) c')) /\
            (!c c'. coprime(c,M) /\ coprime(c',M)
                    ==> ring_mul fK
                         (lam (rational_diamond_one (jone k h M) p
                                (hecke_module_one_bar k h M) c))
                         (lam (rational_diamond_one (jone k h M) p
                                (hecke_module_one_bar k h M) c')) =
                        lam (rational_diamond_one (jone k h M) p
                              (hecke_module_one_bar k h M) (c * c'))) /\
            (!c n. coprime(c,M)
                   ==> ring_pow fK
                        (lam (rational_diamond_one (jone k h M) p
                               (hecke_module_one_bar k h M) c)) n =
                       lam (rational_diamond_one (jone k h M) p
                             (hecke_module_one_bar k h M) (c EXP n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. rational_diamond_one (jone (k:B ring) (h:real->B) M) p
          (hecke_module_one_bar k h M) c IN
        ring_carrier(rational_hecke_algebra_one (jone k h M) p
                      (hecke_module_one_bar k h M))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA;
                 MODULE_HECKE_MODULE_ONE_BAR];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[RATIONAL_DIAMOND_ONE_JONE_ONE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RATIONAL_DIAMOND_ONE_JONE_CONG THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th)]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RATIONAL_DIAMOND_ONE_JONE_MUL THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RATIONAL_DIAMOND_ONE_JONE_POW THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In the setting of jone_t3_galois_rep_hyp (FLT/jonehyp.ml) with a          *)
(* point lam of the rational Hecke algebra, for every adic r over ro with    *)
(* det r = d l at the Frobenius elements at the primes l outside M p (d the  *)
(* inverse of lam<l> in ro): an element sg of the inertia group at a place   *)
(* over q that raises the q-th roots of unity to the power u, u = 1 modulo M *)
(* DIV q, has det r(sg) = d2, the inverse of lam<u>.                         *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_det_inertia_hecke_saved_interface;;
type_invention_error := mg_det_inertia_hecke_saved_tie;;
