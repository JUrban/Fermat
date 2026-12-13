(* ========================================================================= *)
(* Functions with values in a finite free extension: the span of the casts.  *)
(*                                                                           *)
(* Let O be a ring, h : O -> P a ring homomorphism with a free basis w 0,    *)
(* ..., w (n - 1) of P over O, and jf : P -> K a field of fractions of P.    *)
(* For a set gm the functions gm -> O form the module product_module gm      *)
(* (\i. ring_module O), and likewise over P and K. A function y : gm -> O    *)
(* has the cast RESTRICTION gm (\x. jf (h (y x))) : gm -> K, a function v :  *)
(* gm -> P the cast RESTRICTION gm (\x. jf (v x)) and the components         *)
(* RESTRICTION gm (\x. basis_coordinates (O,P) h n w (v x) k) : gm -> O.     *)
(* For a submodule sm of the functions gm -> O the file relates the K-span   *)
(* of the casts of sm to the functions gm -> P all of whose components lie   *)
(* in sm (helper lemmas, prefix MLCS_), and proves:                          *)
(*                                                                           *)
(*   MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_QUADRATIC: let O be local and       *)
(*   Noetherian with maximal ideal mo, am a finitely generated submodule of  *)
(*   the functions gm -> O that contains sm, uo an O-linear map of am to     *)
(*   itself that maps sm to sm and is topologically nilpotent at every y of  *)
(*   sm (for every j some iterate of uo maps y into mo^j am), and uf a       *)
(*   K-linear map of the span to itself with uf (cast y) = cast (uo y). If   *)
(*   z in the span satisfies uf (uf z) + jf b * z = jf a * uf z with a in P  *)
(*   and b a unit of P, then z = 0.                                          *)
(*                                                                           *)
(*   MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_CUBIC: the relation uf (uf (uf z))  *)
(*   + jf b * uf z = jf a * uf (uf z) gives uf z = 0.                        *)
(*                                                                           *)
(*   MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_UNIT: uf z = jf b * z with b a      *)
(*   unit of P gives z = 0.                                                  *)
(*                                                                           *)
(* The proof. An element z of the span, multiplied by a nonzero element of   *)
(* P, is the cast of a function v : gm -> P all of whose components y k lie  *)
(* in sm (MLCS_SPAN_COMPONENTS: clearing denominators); the relation for z   *)
(* becomes y k = sum_j A1 k j * uo (y j) + sum_j A2 k j * uo (uo (y j)) with *)
(* matrices A1, A2 over O (the matrices of multiplication by a / b and by    *)
(* - 1 / b in the basis); the same holds for the iterates of uo at the y k;  *)
(* these lie in mo^j am from some index on, hence, going down, the y k do,   *)
(* for every j; Krull's intersection theorem gives y k = 0                   *)
(* (MLCS_NILPOTENT_CORE).                                                    *)
(*                                                                           *)
(* Use: gm a congruence subgroup, the functions its homomorphisms to O (the  *)
(* module H^1), sm the part of a system of Hecke eigenvalues cut out by an   *)
(* idempotent, uo a Hecke operator U_q in the maximal ideal of the           *)
(* idempotent: an eigenclass over K in the span of sm on which U_q           *)
(* satisfies a monic relation with unit constant term is killed by U_q.      *)
(*                                                                           *)
(* The needs lines: Library/iter.ml (ITER), Library/ring_det.ml (free_basis, *)
(* basis_coordinates, mul_matrix and their lemmas),                          *)
(* Algebra/completion.ml (module_ideal_pow, KRULL_INTERSECTION_LOCAL,        *)
(* MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET).                             *)
(* ========================================================================= *)
(* Pruned for this repository: 23 of the 28 theorems of this file are kept.  *)

let ml_p_castspan_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/iter.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Algebra/completion.ml";;

let ml_p_castspan_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The module of the functions gm -> r: carrier and operations.              *)
(* ------------------------------------------------------------------------- *)

let MLCS_FUNCTIONS = prove
 (`!(r:A ring) (gm:G->bool).
        module r (product_module gm (\i:G. ring_module r)) /\
        (!x. x IN group_carrier
                   (FST(product_module gm (\i:G. ring_module r))) <=>
             x IN EXTENSIONAL gm /\ !i. i IN gm ==> x i IN ring_carrier r) /\
        group_id(FST(product_module gm (\i:G. ring_module r))) =
        RESTRICTION gm (\i. ring_0 r) /\
        group_mul(FST(product_module gm (\i:G. ring_module r))) =
        (\x y. RESTRICTION gm (\i. ring_add r (x i) (y i))) /\
        group_inv(FST(product_module gm (\i:G. ring_module r))) =
        (\x. RESTRICTION gm (\i. ring_neg r (x i))) /\
        SND(product_module gm (\i:G. ring_module r)) =
        (\a x. RESTRICTION gm (\i. ring_mul r a (x i)))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE];
    REWRITE_TAC[product_module; PRODUCT_GROUP; FST; SND;
                RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
                IN_CARTESIAN_PRODUCT] THEN
    REWRITE_TAC[IN]]);;

(* The elements of a submodule are functions with values in the ring. *)
let MLCS_SUBMODULE_VALUES = prove
 (`!(r:A ring) (gm:G->bool) t y.
        submodule r (product_module gm (\i:G. ring_module r)) t /\ y IN t
        ==> y IN group_carrier(FST(product_module gm (\i:G. ring_module r))) /\
            y IN EXTENSIONAL gm /\ (!i. i IN gm ==> y i IN ring_carrier r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_GEN] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:G->A`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[MLCS_FUNCTIONS]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums of scalar multiples, taken pointwise: they stay in a          *)
(* submodule of functions, and a linear map of a submodule to itself         *)
(* commutes with them.                                                       *)
(* ------------------------------------------------------------------------- *)

let MLCS_RING_SUM_0 = prove
 (`!(r:A ring) (gm:G->bool) (c:num->A) (y:num->G->A).
        RESTRICTION gm
          (\x. ring_sum r {k | k < 0} (\k. ring_mul r (c k) (y k x))) =
        group_id(FST(product_module gm (\i:G. ring_module r)))`,
  REWRITE_TAC[MLCS_FUNCTIONS; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT]);;

let MLCS_RING_SUM_SUC = prove
 (`!(r:A ring) (gm:G->bool) (c:num->A) (y:num->G->A) n.
        c n IN ring_carrier r /\ (!x. x IN gm ==> y n x IN ring_carrier r)
        ==> RESTRICTION gm
              (\x. ring_sum r {k | k < SUC n}
                     (\k. ring_mul r (c k) (y k x))) =
            group_mul (FST(product_module gm (\i:G. ring_module r)))
              (RESTRICTION gm
                (\x. ring_sum r {k | k < n} (\k. ring_mul r (c k) (y k x))))
              (SND(product_module gm (\i:G. ring_module r)) (c n) (y n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:G` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; RING_SUM_CLAUSES_NUMSEG_LT; RING_MUL]);;

let SUBMODULE_FUNCTIONS_RING_SUM = prove
 (`!(r:A ring) (gm:G->bool) t (c:num->A) (y:num->G->A) n.
        submodule r (product_module gm (\i:G. ring_module r)) t /\
        (!k. k < n ==> c k IN ring_carrier r /\ y k IN t)
        ==> RESTRICTION gm
              (\x. ring_sum r {k | k < n}
                     (\k. ring_mul r (c k) (y k x))) IN t`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[MLCS_RING_SUM_0] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(c:num->A) n IN ring_carrier r /\ (y:num->G->A) n IN t /\
    (!x. x IN gm ==> y n x IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[LT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `t:(G->A)->bool`;
                   `(y:num->G->A) n`] MLCS_SUBMODULE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `c:num->A`; `y:num->G->A`;
                 `n:num`] MLCS_RING_SUM_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* What a linear map of a submodule t of functions to itself does. *)
let MLCS_ENDOMORPHISM_FACTS = prove
 (`!(r:A ring) (gm:G->bool) t f.
        submodule r (product_module gm (\i:G. ring_module r)) t /\
        module_homomorphism r
         ((subgroup_generated
            (FST(product_module gm (\i:G. ring_module r))) t,
           SND(product_module gm (\i:G. ring_module r))),
          (subgroup_generated
            (FST(product_module gm (\i:G. ring_module r))) t,
           SND(product_module gm (\i:G. ring_module r)))) f
        ==> (!x. x IN t ==> f x IN t) /\
            f (group_id(FST(product_module gm (\i:G. ring_module r)))) =
            group_id(FST(product_module gm (\i:G. ring_module r))) /\
            (!x y. x IN t /\ y IN t
                   ==> f (group_mul
                           (FST(product_module gm (\i:G. ring_module r)))
                           x y) =
                       group_mul
                        (FST(product_module gm (\i:G. ring_module r)))
                        (f x) (f y)) /\
            (!a x. a IN ring_carrier r /\ x IN t
                   ==> f (SND(product_module gm (\i:G. ring_module r)) a x) =
                       SND(product_module gm (\i:G. ring_module r)) a (f x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated
      (FST(product_module gm (\i:G. ring_module (r:A ring)))) t) = t`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [MODULE_HOMOMORPHISM_GEN] THEN
  ASM_REWRITE_TAC[FST; SND; group_homomorphism; CONJUNCT2 SUBGROUP_GENERATED;
                  SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_FUNCTIONS_RING_SUM = prove
 (`!(r:A ring) (gm:G->bool) t f (c:num->A) (y:num->G->A) n.
        submodule r (product_module gm (\i:G. ring_module r)) t /\
        module_homomorphism r
         ((subgroup_generated
            (FST(product_module gm (\i:G. ring_module r))) t,
           SND(product_module gm (\i:G. ring_module r))),
          (subgroup_generated
            (FST(product_module gm (\i:G. ring_module r))) t,
           SND(product_module gm (\i:G. ring_module r)))) f /\
        (!k. k < n ==> c k IN ring_carrier r /\ y k IN t)
        ==> f (RESTRICTION gm
                (\x. ring_sum r {k | k < n}
                       (\k. ring_mul r (c k) (y k x)))) =
            RESTRICTION gm
              (\x. ring_sum r {k | k < n}
                     (\k. ring_mul r (c k) (f (y k) x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `t:(G->A)->bool`;
                 `f:(G->A)->(G->A)`] MLCS_ENDOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[MLCS_RING_SUM_0];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(c:num->A) n IN ring_carrier r /\ (y:num->G->A) n IN t /\
    (!k. k < n ==> c k IN ring_carrier r /\ y k IN t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LT] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LT] THEN
      SIMP_TAC[];
      GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN gm ==> (y:num->G->A) n x IN ring_carrier r) /\
    (!x. x IN gm ==> (f:(G->A)->(G->A)) (y n) x IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `t:(G->A)->bool`;
                     `(y:num->G->A) n`] MLCS_SUBMODULE_VALUES);
      MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `t:(G->A)->bool`;
                     `(f:(G->A)->(G->A)) ((y:num->G->A) n)`]
        MLCS_SUBMODULE_VALUES)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `c:num->A`; `y:num->G->A`;
                 `n:num`] MLCS_RING_SUM_SUC) THEN
  MP_TAC(ISPECL [`r:A ring`; `gm:G->bool`; `c:num->A`;
                 `\k:num. (f:(G->A)->(G->A)) ((y:num->G->A) k)`;
                 `n:num`] MLCS_RING_SUM_SUC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION gm
      (\x:G. ring_sum r {k | k < n}
               (\k. ring_mul r ((c:num->A) k) (y k x))) IN t /\
    SND(product_module gm (\i:G. ring_module (r:A ring))) (c n)
       ((y:num->G->A) n) IN t`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_FUNCTIONS_RING_SUM THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Components: the coordinates of the values of a function gm -> Ap in a     *)
(* free basis w of Ap over O. The components of a multiple p * v are         *)
(* combinations of those of v (the matrix of multiplication by p); a         *)
(* function is determined by its components; any family of n functions       *)
(* gm -> O is the family of components of a function.                        *)
(* ------------------------------------------------------------------------- *)

let MLCS_COMPONENTS_SMUL = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (gm:G->bool) t p v k.
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        submodule O (product_module gm (\i:G. ring_module O)) t /\
        p IN ring_carrier Ap /\
        (!x. x IN gm ==> v x IN ring_carrier Ap) /\
        (!j. j < n
             ==> RESTRICTION gm
                   (\x. basis_coordinates (O,Ap) h n w (v x) j) IN t)
        ==> RESTRICTION gm
              (\x. basis_coordinates (O,Ap) h n w (ring_mul Ap p (v x)) k)
            IN t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION gm
      (\x:G. basis_coordinates (O,Ap) (h:B->C) n w
               (ring_mul Ap p (v x)) k) =
    RESTRICTION gm
     (\x. ring_sum O {j | j < n}
            (\j. ring_mul O (mul_matrix (O:B ring,Ap:C ring) h n w p k j)
                   (RESTRICTION gm
                     (\x. basis_coordinates (O,Ap) h n w (v x) j) x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:G` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; BASIS_COORDINATES_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `gm:G->bool`; `t:(G->B)->bool`;
    `\j:num. mul_matrix (O:B ring,Ap:C ring) (h:B->C) n w p k j`;
    `\j:num. RESTRICTION gm
       (\x:G. basis_coordinates (O:B ring,Ap:C ring) (h:B->C) n w
                (v x) j)`;
    `n:num`] SUBMODULE_FUNCTIONS_RING_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MUL_MATRIX_IN_CARRIER]);;

let MLCS_COMPONENTS_BUILD = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (gm:G->bool)
    (y:num->G->B).
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        (!k x. k < n /\ x IN gm ==> y k x IN ring_carrier O)
        ==> !k x. k < n /\ x IN gm
                  ==> basis_coordinates (O,Ap) h n w
                       (ring_sum Ap {j | j < n}
                          (\j. ring_mul Ap (h (y j x)) (w j))) k =
                      y k x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:B->C`; `O:B ring`; `Ap:C ring`; `n:num`; `w:num->C`;
                 `\j:num. (y:num->G->B) j x`; `k:num`]
    BASIS_COORDINATES_LINCOMB) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Casts. The cast of a function gm -> Ap is the sum over k of jf (w k)      *)
(* times the cast of its k-th component; so it lies in the span of the       *)
(* casts of sm when all components lie in sm.                                *)
(* ------------------------------------------------------------------------- *)

let MLCS_VALUES = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q).
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        ring_homomorphism (Ap,Fr) jf
        ==> (!a k. a IN ring_carrier Ap
                   ==> basis_coordinates (O,Ap) h n w a k IN ring_carrier O /\
                       h (basis_coordinates (O,Ap) h n w a k) IN
                       ring_carrier Ap /\
                       jf (h (basis_coordinates (O,Ap) h n w a k)) IN
                       ring_carrier Fr) /\
            (!k. k < n ==> w k IN ring_carrier Ap /\
                           jf (w k) IN ring_carrier Fr) /\
            (!a. a IN ring_carrier Ap ==> jf a IN ring_carrier Fr) /\
            (!c. c IN ring_carrier O
                 ==> h c IN ring_carrier Ap /\ jf (h c) IN ring_carrier Fr)`,
  SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; BASIS_COORDINATES_IN_CARRIER;
            FREE_BASIS_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The functions gm -> Ap with all components in a submodule sm: the zero    *)
(* function, multiples by elements of Ap, sums, and the functions h o y for  *)
(* y in sm are of this kind.                                                 *)
(* ------------------------------------------------------------------------- *)

let MLCS_LATTICE = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (gm:G->bool) sm.
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        submodule O (product_module gm (\i:G. ring_module O)) sm
        ==> (!k. RESTRICTION gm
                   (\x. basis_coordinates (O,Ap) h n w (ring_0 Ap) k) IN sm) /\
            (!p v k. p IN ring_carrier Ap /\
                     (!x. x IN gm ==> v x IN ring_carrier Ap) /\
                     (!j. j < n
                          ==> RESTRICTION gm
                                (\x. basis_coordinates (O,Ap) h n w (v x) j)
                              IN sm)
                     ==> RESTRICTION gm
                           (\x. basis_coordinates (O,Ap) h n w
                                  (ring_mul Ap p (v x)) k) IN sm) /\
            (!u v k. (!x. x IN gm ==> u x IN ring_carrier Ap /\
                                      v x IN ring_carrier Ap) /\
                     RESTRICTION gm
                       (\x. basis_coordinates (O,Ap) h n w (u x) k) IN sm /\
                     RESTRICTION gm
                       (\x. basis_coordinates (O,Ap) h n w (v x) k) IN sm
                     ==> RESTRICTION gm
                           (\x. basis_coordinates (O,Ap) h n w
                                  (ring_add Ap (u x) (v x)) k) IN sm) /\
            (!y k. y IN sm
                   ==> RESTRICTION gm
                         (\x. basis_coordinates (O,Ap) h n w (h (y x)) k)
                       IN sm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[BASIS_COORDINATES_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[MLCS_FUNCTIONS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCS_COMPONENTS_SMUL THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION gm
        (\x:G. basis_coordinates (O,Ap) (h:B->C) n w
                 (ring_add Ap (u x) (v x)) k) =
      group_mul (FST(product_module gm (\i:G. ring_module (O:B ring))))
       (RESTRICTION gm (\x. basis_coordinates (O,Ap) h n w (u x) k))
       (RESTRICTION gm (\x. basis_coordinates (O,Ap) h n w (v x) k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; BASIS_COORDINATES_ADD];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`; `y:G->B`]
      MLCS_SUBMODULE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION gm
        (\x:G. basis_coordinates (O,Ap) (h:B->C) n w (h ((y:G->B) x)) k) =
      SND(product_module gm (\i:G. ring_module (O:B ring)))
        (basis_coordinates (O,Ap) h n w (ring_1 Ap) k) y`
    SUBST1_TAC THENL
     [REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:B->C) ((y:G->B) x) IN ring_carrier Ap` ASSUME_TAC
      THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:B->C`; `O:B ring`; `Ap:C ring`; `n:num`;
                     `w:num->C`; `(y:G->B) x`; `ring_1 Ap:C`; `k:num`]
        BASIS_COORDINATES_LMUL) THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; RING_1];
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* Clearing denominators: an element z of the span of the casts of sm,       *)
(* multiplied by a nonzero element d of Ap, is the cast of a function v :    *)
(* gm -> Ap all of whose components lie in sm. (The set of the z with this   *)
(* property is a submodule that contains the casts.)                         *)
(* ------------------------------------------------------------------------- *)

let MLCS_RING_NEG_NEG = RING_RULE
 `!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_mul r (ring_neg r a) (ring_neg r b) = ring_mul r a b`;;

let MLCS_RING_ADD_ID = RING_RULE
 `!(r:A ring) a1 a2 z1 z2.
        a1 IN ring_carrier r /\ a2 IN ring_carrier r /\
        z1 IN ring_carrier r /\ z2 IN ring_carrier r
        ==> ring_add r (ring_mul r a2 (ring_mul r a1 z1))
                       (ring_mul r a1 (ring_mul r a2 z2)) =
            ring_mul r (ring_mul r a1 a2) (ring_add r z1 z2)`;;

let MLCS_RING_SMUL_ID = RING_RULE
 `!(r:A ring) d q a p z.
        d IN ring_carrier r /\ q IN ring_carrier r /\ a IN ring_carrier r /\
        p IN ring_carrier r /\ z IN ring_carrier r /\ ring_mul r q a = p
        ==> ring_mul r p (ring_mul r d z) =
            ring_mul r (ring_mul r d q) (ring_mul r a z)`;;

let MLCS_SPAN_COMPONENTS = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
    (gm:G->bool) sm z.
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        field_of_fractions (Ap,Fr) jf /\
        submodule O (product_module gm (\i:G. ring_module O)) sm /\
        z IN module_span Fr (product_module gm (\i:G. ring_module Fr))
               (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)
        ==> z IN group_carrier
                  (FST(product_module gm (\i:G. ring_module Fr))) /\
            ?d v. d IN ring_carrier Ap /\ ~(d = ring_0 Ap) /\
                  (!x. x IN gm ==> v x IN ring_carrier Ap) /\
                  (!k. k < n
                       ==> RESTRICTION gm
                             (\x. basis_coordinates (O,Ap) h n w (v x) k)
                           IN sm) /\
                  (!x. x IN gm ==> jf (v x) = ring_mul Fr (jf d) (z x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "frac" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`] MLCS_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `gm:G->bool`; `sm:(G->B)->bool`] MLCS_LATTICE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l0") (CONJUNCTS_THEN2
   (LABEL_TAC "l1") (CONJUNCTS_THEN2 (LABEL_TAC "l2") (LABEL_TAC "l3")))) THEN
  SUBGOAL_THEN `~(ring_1 Ap:C = ring_0 Ap)` ASSUME_TAC THENL
   [ASM_SMT_TAC[integral_domain]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jf:C->Q) (ring_0 Ap) = ring_0 Fr /\ jf (ring_1 Ap) = ring_1 Fr /\
    (!a. a IN ring_carrier Ap ==> jf (ring_neg Ap a) = ring_neg Fr (jf a)) /\
    (!a b. a IN ring_carrier Ap /\ b IN ring_carrier Ap
           ==> jf (ring_add Ap a b) = ring_add Fr (jf a) (jf b)) /\
    (!a b. a IN ring_carrier Ap /\ b IN ring_carrier Ap
           ==> jf (ring_mul Ap a b) = ring_mul Fr (jf a) (jf b))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (Ap:C ring,Fr:Q ring) jf` THEN
    REWRITE_TAC[ring_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ts = {z:G->Q |
          z IN group_carrier
                (FST(product_module gm (\i:G. ring_module (Fr:Q ring)))) /\
          ?d v. d IN ring_carrier Ap /\ ~(d = ring_0 Ap) /\
                (!x. x IN gm ==> v x IN ring_carrier Ap) /\
                (!k. k < n
                     ==> RESTRICTION gm
                           (\x. basis_coordinates (O:B ring,Ap:C ring)
                                  (h:B->C) n w (v x) k) IN sm) /\
                (!x. x IN gm
                     ==> (jf:C->Q) (v x) = ring_mul Fr (jf d) (z x))}` THEN
  SUBGOAL_THEN
   `module_span Fr (product_module gm (\i:G. ring_module (Fr:Q ring)))
      (IMAGE (\y:G->B. RESTRICTION gm (\x. (jf:C->Q) ((h:B->C) (y x)))) sm)
    SUBSET ts`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM]] THEN
  MP_TAC(ISPECL
   [`Fr:Q ring`; `FST(product_module gm (\i:G. ring_module (Fr:Q ring)))`;
    `SND(product_module gm (\i:G. ring_module (Fr:Q ring)))`;
    `IMAGE (\y:G->B. RESTRICTION gm (\x. (jf:C->Q) ((h:B->C) (y x)))) sm`;
    `ts:(G->Q)->bool`] MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN X_GEN_TAC `z0:G->Q` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:G->B`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`; `y:G->B`]
      MLCS_SUBMODULE_VALUES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 Ap:C`; `\x:G. (h:B->C) ((y:G->B) x)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_1];
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "l3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_LID]]] THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; SUBSET] THEN REPEAT CONJ_TAC THENL
   [EXPAND_TAC "ts" THEN SIMP_TAC[IN_ELIM_THM];
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM; GROUP_ID] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 Ap:C`; `\x:G. ring_0 Ap:C`] THEN
    ASM_SIMP_TAC[RING_1; RING_0; MLCS_FUNCTIONS; RESTRICTION;
                 RING_MUL_RZERO];
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z1:G->Q` THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                STRIP_ASSUME_TAC(REWRITE_RULE[MLCS_FUNCTIONS] th))
     (X_CHOOSE_THEN `d:C` (X_CHOOSE_THEN `v:G->C` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_neg Ap d:C`; `v:G->C`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[MLCS_FUNCTIONS; RESTRICTION; MLCS_RING_NEG_NEG];
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`z1:G->Q`; `z2:G->Q`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2
       (fun th -> ASSUME_TAC th THEN
                  STRIP_ASSUME_TAC(REWRITE_RULE[MLCS_FUNCTIONS] th))
       (X_CHOOSE_THEN `d1:C` (X_CHOOSE_THEN `v1:G->C` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2
       (fun th -> ASSUME_TAC th THEN
                  STRIP_ASSUME_TAC(REWRITE_RULE[MLCS_FUNCTIONS] th))
       (X_CHOOSE_THEN `d2:C` (X_CHOOSE_THEN `v2:G->C` STRIP_ASSUME_TAC))))
    THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul Ap d1 d2:C`;
      `\x:G. ring_add Ap (ring_mul Ap d2 ((v1:G->C) x))
                         (ring_mul Ap d1 ((v2:G->C) x))`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "l2" (MP_TAC o SPECL
       [`\x:G. ring_mul Ap d2 ((v1:G->C) x)`;
        `\x:G. ring_mul Ap d1 ((v2:G->C) x)`; `k:num`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL];
        USE_THEN "l1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "l1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MLCS_FUNCTIONS; RESTRICTION; RING_MUL] THEN
      MATCH_MP_TAC MLCS_RING_ADD_ID THEN ASM_SIMP_TAC[]];
    EXPAND_TAC "ts" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:Q`; `z1:G->Q`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN
                STRIP_ASSUME_TAC(REWRITE_RULE[MLCS_FUNCTIONS] th))
     (X_CHOOSE_THEN `d:C` (X_CHOOSE_THEN `v:G->C` STRIP_ASSUME_TAC)))) THEN
    USE_THEN "frac" (MP_TAC o C MATCH_MP
      (ASSUME `(a:Q) IN ring_carrier Fr`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `pa:C` (X_CHOOSE_THEN `qa:C`
      STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; RING_MUL];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul Ap d qa:C`; `\x:G. ring_mul Ap pa ((v:G->C) x)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "l1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MLCS_FUNCTIONS; RESTRICTION; RING_MUL] THEN
      MATCH_MP_TAC MLCS_RING_SMUL_ID THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The core. Let am be a finitely generated module of functions gm -> O      *)
(* over a local Noetherian ring O with maximal ideal mo, uo a linear map of  *)
(* am to itself, and y 0, ..., y (n - 1) elements of am with                 *)
(*   y k = sum_j m1 k j * uo (y j) + sum_j m2 k j * uo (uo (y j))            *)
(* for matrices m1, m2 over O. If uo is topologically nilpotent at every     *)
(* y k (for every e some iterate of uo maps y k into mo^e am), then every    *)
(* y k is zero: the iterates satisfy the same relation, they lie in mo^e am  *)
(* from some index on, hence, going down, all of them do; Krull.             *)
(* ------------------------------------------------------------------------- *)

let MLCS_NILPOTENT_CORE = prove
 (`!(O:B ring) mo (gm:G->bool) (am:(G->B)->bool) uo n
    (m1:num->num->B) (m2:num->num->B) (y:num->G->B).
        local_ring O /\ noetherian_ring O /\ maximal_ideal O mo /\
        submodule O (product_module gm (\i:G. ring_module O)) am /\
        finitely_generated_module O
         (subgroup_generated
           (FST(product_module gm (\i:G. ring_module O))) am,
          SND(product_module gm (\i:G. ring_module O))) /\
        module_homomorphism O
         ((subgroup_generated
            (FST(product_module gm (\i:G. ring_module O))) am,
           SND(product_module gm (\i:G. ring_module O))),
          (subgroup_generated
            (FST(product_module gm (\i:G. ring_module O))) am,
           SND(product_module gm (\i:G. ring_module O)))) uo /\
        (!k j. k < n /\ j < n
               ==> m1 k j IN ring_carrier O /\ m2 k j IN ring_carrier O) /\
        (!k. k < n ==> y k IN am) /\
        (!k. k < n
             ==> y k =
                 group_mul (FST(product_module gm (\i:G. ring_module O)))
                  (RESTRICTION gm
                    (\x. ring_sum O {j | j < n}
                           (\j. ring_mul O (m1 k j) (uo (y j) x))))
                  (RESTRICTION gm
                    (\x. ring_sum O {j | j < n}
                           (\j. ring_mul O (m2 k j) (uo (uo (y j)) x))))) /\
        (!k e. k < n
               ==> ?d. ITER d uo (y k) IN
                       module_ideal_pow O
                        (subgroup_generated
                          (FST(product_module gm (\i:G. ring_module O))) am,
                         SND(product_module gm (\i:G. ring_module O)))
                        mo e)
        ==> !k. k < n
                ==> y k =
                    group_id(FST(product_module gm (\i:G. ring_module O)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "fg") (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (LABEL_TAC "mat") (CONJUNCTS_THEN2 (LABEL_TAC "yam")
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "nil")))))))))) THEN
  MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `am:(G->B)->bool`;
                 `uo:(G->B)->(G->B)`] MLCS_ENDOMORPHISM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1") (CONJUNCTS_THEN2
   (LABEL_TAC "u2") (CONJUNCTS_THEN2 (LABEL_TAC "u3") (LABEL_TAC "u4")))) THEN
  SUBGOAL_THEN
   `!i k. k < n ==> ITER i (uo:(G->B)->(G->B)) ((y:num->G->B) k) IN am`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THENL
     [USE_THEN "yam" ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN USE_THEN "u1" MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i k. k < n
          ==> ITER i (uo:(G->B)->(G->B)) ((y:num->G->B) k) =
              group_mul
               (FST(product_module gm (\i:G. ring_module (O:B ring))))
               (RESTRICTION gm
                 (\x. ring_sum O {j | j < n}
                        (\j. ring_mul O (m1 k j)
                               (ITER (SUC i) uo (y j) x))))
               (RESTRICTION gm
                 (\x. ring_sum O {j | j < n}
                        (\j. ring_mul O (m2 k j)
                               (ITER (SUC (SUC i)) uo (y j) x))))`
  (LABEL_TAC "itrel") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ITER] THEN USE_THEN "rel" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN REMOVE_THEN "rel" (K ALL_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [MATCH_MP th (ASSUME `k:num < n`)]) THEN
    MAP_EVERY (fun (mm,it) ->
      MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `am:(G->B)->bool`; mm; it;
                     `n:num`] SUBMODULE_FUNCTIONS_RING_SUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_TAC] THEN
      MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `am:(G->B)->bool`;
                     `uo:(G->B)->(G->B)`; mm; it; `n:num`]
        MODULE_HOMOMORPHISM_FUNCTIONS_RING_SUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_TAC])
     [`\j:num. (m1:num->num->B) k j`,
      `\j:num. ITER (SUC i) (uo:(G->B)->(G->B)) ((y:num->G->B) j)`;
      `\j:num. (m2:num->num->B) k j`,
      `\j:num. ITER (SUC (SUC i)) (uo:(G->B)->(G->B)) ((y:num->G->B) j)`]
    THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ITER];
    ALL_TAC] THEN
  REMOVE_THEN "rel" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `module O
     (subgroup_generated
       (FST(product_module gm (\i:G. ring_module (O:B ring)))) am,
      SND(product_module gm (\i:G. ring_module O)))`
  (LABEL_TAC "amm") THENL
   [MP_TAC(ISPECL
     [`O:B ring`; `FST(product_module gm (\i:G. ring_module (O:B ring)))`;
      `SND(product_module gm (\i:G. ring_module (O:B ring)))`;
      `am:(G->B)->bool`] MODULE_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR; MLCS_FUNCTIONS];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`O:B ring`;
    `(subgroup_generated
       (FST(product_module gm (\i:G. ring_module (O:B ring)))) am,
      SND(product_module gm (\i:G. ring_module O)))`;
    `mo:B->bool`; `(y:num->G->B) k`] KRULL_INTERSECTION_LOCAL) THEN
  REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_PROPER_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN
  ABBREV_TAC
   `ne = module_ideal_pow O
          (subgroup_generated
            (FST(product_module gm (\i:G. ring_module (O:B ring)))) am,
           SND(product_module gm (\i:G. ring_module O))) mo e` THEN
  SUBGOAL_THEN
   `submodule O (product_module gm (\i:G. ring_module (O:B ring)))
              (ne:(G->B)->bool)`
  (LABEL_TAC "nesub") THENL
   [MP_TAC(ISPECL
     [`O:B ring`;
      `(subgroup_generated
         (FST(product_module gm (\i:G. ring_module (O:B ring)))) am,
        SND(product_module gm (\i:G. ring_module O)))`;
      `mo:B->bool`; `e:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
    MP_TAC(ISPECL
     [`O:B ring`; `FST(product_module gm (\i:G. ring_module (O:B ring)))`;
      `SND(product_module gm (\i:G. ring_module (O:B ring)))`;
      `am:(G->B)->bool`; `ne:(G->B)->bool`]
     SUBMODULE_OF_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ne ==> (uo:(G->B)->(G->B)) x IN ne`
  (LABEL_TAC "pres") THENL
   [MP_TAC(ISPECL
     [`O:B ring`;
      `(subgroup_generated
         (FST(product_module gm (\i:G. ring_module (O:B ring)))) am,
        SND(product_module gm (\i:G. ring_module O)))`;
      `(subgroup_generated
         (FST(product_module gm (\i:G. ring_module (O:B ring)))) am,
        SND(product_module gm (\i:G. ring_module O)))`;
      `mo:B->bool`; `uo:(G->B)->(G->B)`; `e:num`]
     MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t x. x IN ne ==> ITER t (uo:(G->B)->(G->B)) x IN ne`
  (LABEL_TAC "pers") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> ?i0. !i j. i0 <= i /\ j < m
                       ==> ITER i (uo:(G->B)->(G->B)) ((y:num->G->B) j) IN ne`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[LT]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i0:num` (LABEL_TAC "i0")) THEN
    USE_THEN "nil" (MP_TAC o SPECL [`m:num`; `e:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:num`) THEN
    EXISTS_TAC `i0 + d:num` THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REWRITE_TAC[LT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `i = (i - d) + d` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM ITER_ADD] THEN
      USE_THEN "pers" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "i0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` (LABEL_TAC "i0")) THEN
  SUBGOAL_THEN
   `!t i j. i0 <= i + t /\ j < n
            ==> ITER i (uo:(G->B)->(G->B)) ((y:num->G->B) j) IN ne`
  (MP_TAC o SPECL [`i0:num`; `0`; `k:num`]) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[ADD_CLAUSES; LE_REFL; ITER]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN USE_THEN "i0" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. l < n
        ==> ITER (SUC i) (uo:(G->B)->(G->B)) ((y:num->G->B) l) IN ne /\
            ITER (SUC (SUC i)) uo (y l) IN ne`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "itrel" (fun th ->
    SUBST1_TAC(MATCH_MP (SPEC `i:num` th) (ASSUME `j:num < n`))) THEN
  REMOVE_THEN "itrel" (K ALL_TAC) THEN
  USE_THEN "nesub" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN])
  THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`O:B ring`; `gm:G->bool`; `ne:(G->B)->bool`;
      `\l:num. (m1:num->num->B) j l`;
      `\l:num. ITER (SUC i) (uo:(G->B)->(G->B)) ((y:num->G->B) l)`;
      `n:num`] SUBMODULE_FUNCTIONS_RING_SUM);
    MP_TAC(ISPECL
     [`O:B ring`; `gm:G->bool`; `ne:(G->B)->bool`;
      `\l:num. (m2:num->num->B) j l`;
      `\l:num. ITER (SUC (SUC i)) (uo:(G->B)->(G->B)) ((y:num->G->B) l)`;
      `n:num`] SUBMODULE_FUNCTIONS_RING_SUM)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The function gm -> Ap with given components f k (k < n) is x |-> sum_k    *)
(* h (f k x) * w k. Its cast is the sum of the jf (w k) times the casts of   *)
(* the f k; so a linear map uf of the span that is uo on the casts sends it  *)
(* to the cast of the function with the components uo (f k).                 *)
(* ------------------------------------------------------------------------- *)

let MLCS_BUILD_CAST = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
    (c:num->B).
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        ring_homomorphism (Ap,Fr) jf /\
        (!k. k < n ==> c k IN ring_carrier O)
        ==> jf (ring_sum Ap {k | k < n} (\k. ring_mul Ap (h (c k)) (w k))) =
            ring_sum Fr {k | k < n}
              (\k. ring_mul Fr (jf (w k)) (jf (h (c k))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`] MLCS_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Ap:C ring`; `Fr:Q ring`; `jf:C->Q`; `{k:num | k < n}`;
    `\k:num. (h:B->C) ((c:num->B) k)`; `w:num->C`]
   RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let MLCS_BUILD_CAST_FUNCTION = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
    (gm:G->bool) (f:num->G->B).
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        ring_homomorphism (Ap,Fr) jf /\
        (!k x. k < n /\ x IN gm ==> f k x IN ring_carrier O)
        ==> RESTRICTION gm
              (\x. jf (ring_sum Ap {k | k < n}
                        (\k. ring_mul Ap (h (f k x)) (w k)))) =
            RESTRICTION gm
              (\x. ring_sum Fr {k | k < n}
                     (\k. ring_mul Fr (jf (w k))
                            (RESTRICTION gm (\x. jf (h (f k x))) x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`; `\k:num. (f:num->G->B) k x`]
    MLCS_BUILD_CAST) THEN
  ASM_SIMP_TAC[]);;

let MLCS_UF_BUILD = prove
 (`!(O:B ring) (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
    (gm:G->bool) sm uo uf (f:num->G->B).
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        ring_homomorphism (Ap,Fr) jf /\
        submodule O (product_module gm (\i:G. ring_module O)) sm /\
        (!y. y IN sm ==> uo y IN sm) /\
        module_homomorphism Fr
         ((subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
            (module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)),
           SND(product_module gm (\i:G. ring_module Fr))),
          (subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
            (module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)),
           SND(product_module gm (\i:G. ring_module Fr)))) uf /\
        (!y. y IN sm
             ==> uf (RESTRICTION gm (\x. jf (h (y x)))) =
                 RESTRICTION gm (\x. jf (h (uo y x)))) /\
        (!k. k < n ==> f k IN sm)
        ==> uf (RESTRICTION gm
                 (\x. jf (ring_sum Ap {k | k < n}
                           (\k. ring_mul Ap (h (f k x)) (w k))))) =
            RESTRICTION gm
              (\x. jf (ring_sum Ap {k | k < n}
                        (\k. ring_mul Ap (h (uo (f k) x)) (w k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`] MLCS_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!k x. k < n /\ x IN gm ==> (f:num->G->B) k x IN ring_carrier O) /\
    (!k x. k < n /\ x IN gm
           ==> (uo:(G->B)->(G->B)) (f k) x IN ring_carrier O)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`;
                     `(f:num->G->B) k`] MLCS_SUBMODULE_VALUES);
      MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`;
                     `(uo:(G->B)->(G->B)) ((f:num->G->B) k)`]
        MLCS_SUBMODULE_VALUES)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`; `gm:G->bool`; `f:num->G->B`]
    MLCS_BUILD_CAST_FUNCTION) THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`; `gm:G->bool`;
                 `\k:num. (uo:(G->B)->(G->B)) ((f:num->G->B) k)`]
    MLCS_BUILD_CAST_FUNCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `sw = module_span Fr (product_module gm (\i:G. ring_module (Fr:Q ring)))
          (IMAGE (\y:G->B. RESTRICTION gm (\x. (jf:C->Q) ((h:B->C) (y x))))
                 sm)` THEN
  SUBGOAL_THEN
   `submodule Fr (product_module gm (\i:G. ring_module (Fr:Q ring)))
              (sw:(G->Q)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "sw" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    REWRITE_TAC[MLCS_FUNCTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < n
        ==> RESTRICTION gm
             (\x:G. (jf:C->Q) ((h:B->C) ((f:num->G->B) k x))) IN sw`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN EXPAND_TAC "sw" THEN
    MP_TAC(ISPECL
     [`Fr:Q ring`; `FST(product_module gm (\i:G. ring_module (Fr:Q ring)))`;
      `SND(product_module gm (\i:G. ring_module (Fr:Q ring)))`;
      `IMAGE (\y:G->B. RESTRICTION gm (\x. (jf:C->Q) ((h:B->C) (y x)))) sm`]
     MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[PAIR; SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(f:num->G->B) k` THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Fr:Q ring`; `gm:G->bool`; `sw:(G->Q)->bool`; `uf:(G->Q)->(G->Q)`;
    `\k:num. (jf:C->Q) ((w:num->C) k)`;
    `\k:num. RESTRICTION gm
       (\x:G. (jf:C->Q) ((h:B->C) ((f:num->G->B) k x)))`;
    `n:num`] MODULE_HOMOMORPHISM_FUNCTIONS_RING_SUM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:G` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(f:num->G->B) k` o
    check (is_eq o snd o dest_imp o snd o dest_forall o concl)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The general lemma.                                                        *)
(* ------------------------------------------------------------------------- *)

let MLCS_RING_REL_ID = RING_RULE
 `!(r:A ring) e u2 b z a u1.
        e IN ring_carrier r /\ u2 IN ring_carrier r /\ b IN ring_carrier r /\
        z IN ring_carrier r /\ a IN ring_carrier r /\ u1 IN ring_carrier r /\
        ring_add r u2 (ring_mul r b z) = ring_mul r a u1
        ==> ring_add r (ring_mul r e u2) (ring_mul r b (ring_mul r e z)) =
            ring_mul r a (ring_mul r e u1)`;;

let MLCS_RING_SOLVE = RING_RULE
 `!(r:A ring) b c a u1 u2 v.
        b IN ring_carrier r /\ c IN ring_carrier r /\ a IN ring_carrier r /\
        u1 IN ring_carrier r /\ u2 IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r b c = ring_1 r /\
        ring_add r u2 (ring_mul r b v) = ring_mul r a u1
        ==> v = ring_add r (ring_mul r (ring_mul r c a) u1)
                           (ring_mul r (ring_neg r c) u2)`;;

let MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_QUADRATIC = prove
 (`!(O:B ring) mo (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
    (gm:G->bool) (am:(G->B)->bool) sm uo uf a b z.
        local_ring O /\ noetherian_ring O /\ maximal_ideal O mo /\
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        field_of_fractions (Ap,Fr) jf /\
        submodule O (product_module gm (\i:G. ring_module O)) am /\
        finitely_generated_module O
         (subgroup_generated
           (FST(product_module gm (\i:G. ring_module O))) am,
          SND(product_module gm (\i:G. ring_module O))) /\
        submodule O (product_module gm (\i:G. ring_module O)) sm /\
        sm SUBSET am /\
        module_homomorphism O
         ((subgroup_generated
            (FST(product_module gm (\i:G. ring_module O))) am,
           SND(product_module gm (\i:G. ring_module O))),
          (subgroup_generated
            (FST(product_module gm (\i:G. ring_module O))) am,
           SND(product_module gm (\i:G. ring_module O)))) uo /\
        (!y. y IN sm ==> uo y IN sm) /\
        (!y j. y IN sm
               ==> ?d. ITER d uo y IN
                       module_ideal_pow O
                        (subgroup_generated
                          (FST(product_module gm (\i:G. ring_module O))) am,
                         SND(product_module gm (\i:G. ring_module O)))
                        mo j) /\
        module_homomorphism Fr
         ((subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
            (module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)),
           SND(product_module gm (\i:G. ring_module Fr))),
          (subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
            (module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)),
           SND(product_module gm (\i:G. ring_module Fr)))) uf /\
        (!y. y IN sm
             ==> uf (RESTRICTION gm (\x. jf (h (y x)))) =
                 RESTRICTION gm (\x. jf (h (uo y x)))) /\
        a IN ring_carrier Ap /\ ring_unit Ap b /\
        z IN module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm) /\
        group_mul (FST(product_module gm (\i:G. ring_module Fr)))
          (uf (uf z))
          (SND(product_module gm (\i:G. ring_module Fr)) (jf b) z) =
        SND(product_module gm (\i:G. ring_module Fr)) (jf a) (uf z)
        ==> z = group_id (FST(product_module gm (\i:G. ring_module Fr)))`,
  INTRO_TAC "!O mo Ap h n w Fr jf gm am sm uo uf a b z; loc noe max hh fb \
             ff sam fg ssm incl homo stab nil homf comp ain bun zin rel" THEN
  USE_THEN "ff" (STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`] MLCS_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(jf:C->Q) (ring_0 Ap) = ring_0 Fr /\
    (!c e. c IN ring_carrier Ap /\ e IN ring_carrier Ap
           ==> jf (ring_add Ap c e) = ring_add Fr (jf c) (jf e)) /\
    (!c e. c IN ring_carrier Ap /\ e IN ring_carrier Ap
           ==> jf (ring_mul Ap c e) = ring_mul Fr (jf c) (jf e))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (Ap:C ring,Fr:Q ring) jf` THEN
    REWRITE_TAC[ring_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c e. c IN ring_carrier Ap /\ e IN ring_carrier Ap /\
          (jf:C->Q) c = jf e ==> c = e`
  (LABEL_TAC "jinj") THENL
   [UNDISCH_TAC `ring_monomorphism (Ap:C ring,Fr:Q ring) jf` THEN
    REWRITE_TAC[ring_monomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rel" (fun th ->
    SUBGOAL_THEN
     `!x:G. x IN gm
            ==> ring_add Fr ((uf:(G->Q)->(G->Q)) (uf z) x)
                            (ring_mul Fr ((jf:C->Q) b) (z x)) =
                ring_mul Fr (jf a) (uf z x)`
    (LABEL_TAC "relp") THENL
     [X_GEN_TAC `x:G` THEN DISCH_TAC THEN MP_TAC(AP_THM th `x:G`) THEN
      REWRITE_TAC[MLCS_FUNCTIONS] THEN ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
                 `Fr:Q ring`; `jf:C->Q`; `gm:G->bool`; `sm:(G->B)->bool`;
                 `z:G->Q`] MLCS_SPAN_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              STRIP_ASSUME_TAC(REWRITE_RULE[MLCS_FUNCTIONS] th))
   (X_CHOOSE_THEN `d:C` (X_CHOOSE_THEN `v:G->C`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "vin") (CONJUNCTS_THEN2
         (LABEL_TAC "vco") (LABEL_TAC "veq")))))))) THEN
  SUBGOAL_THEN
   `?y:num->G->B.
        (!k. k < n ==> y k IN sm) /\
        (!k x. x IN gm
               ==> y k x = basis_coordinates (O:B ring,Ap:C ring)
                             (h:B->C) n w ((v:G->C) x) k)`
  (X_CHOOSE_THEN `y:num->G->B`
    (CONJUNCTS_THEN2 (LABEL_TAC "ysm") (LABEL_TAC "yval"))) THENL
   [EXISTS_TAC
     `\k:num. RESTRICTION gm
        (\x:G. basis_coordinates (O:B ring,Ap:C ring) (h:B->C) n w
                 ((v:G->C) x) k)` THEN
    ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k. k < n ==> (uo:(G->B)->(G->B)) ((y:num->G->B) k) IN sm) /\
    (!k. k < n ==> uo (uo (y k)) IN sm) /\
    (!k. k < n ==> y k IN am)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THENL
     [USE_THEN "stab" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "stab" MATCH_MP_TAC THEN USE_THEN "stab" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[];
      USE_THEN "incl" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`; `Fr:Q ring`;
    `jf:C->Q`; `gm:G->bool`; `sm:(G->B)->bool`; `uo:(G->B)->(G->B)`;
    `uf:(G->Q)->(G->Q)`; `y:num->G->B`] MLCS_UF_BUILD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ub1")] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`; `Fr:Q ring`;
    `jf:C->Q`; `gm:G->bool`; `sm:(G->B)->bool`; `uo:(G->B)->(G->B)`;
    `uf:(G->Q)->(G->Q)`;
    `\k:num. (uo:(G->B)->(G->B)) ((y:num->G->B) k)`] MLCS_UF_BUILD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ub2")] THEN
  SUBGOAL_THEN
   `RESTRICTION gm
     (\x:G. (jf:C->Q)
        (ring_sum Ap {k | k < n}
           (\k. ring_mul Ap ((h:B->C) ((y:num->G->B) k x)) (w k)))) =
    SND(product_module gm (\i:G. ring_module (Fr:Q ring))) (jf (d:C)) z`
  (LABEL_TAC "vc") THENL
   [REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    USE_THEN "veq" (fun th ->
      SUBST1_TAC(SYM(MATCH_MP th (ASSUME `(x:G) IN gm`)))) THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BASIS_COORDINATES_EXPAND THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `sw = module_span Fr (product_module gm (\i:G. ring_module (Fr:Q ring)))
          (IMAGE (\y:G->B. RESTRICTION gm (\x. (jf:C->Q) ((h:B->C) (y x))))
                 sm)` THEN
  SUBGOAL_THEN
   `submodule Fr (product_module gm (\i:G. ring_module (Fr:Q ring)))
              (sw:(G->Q)->bool)`
  (LABEL_TAC "ssw") THENL
   [EXPAND_TAC "sw" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    REWRITE_TAC[MLCS_FUNCTIONS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fr:Q ring`; `gm:G->bool`; `sw:(G->Q)->bool`;
                 `uf:(G->Q)->(G->Q)`] MLCS_ENDOMORPHISM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f1") (CONJUNCTS_THEN2
   (LABEL_TAC "f2") (CONJUNCTS_THEN2 (LABEL_TAC "f3") (LABEL_TAC "f4")))) THEN
  SUBGOAL_THEN
   `(uf:(G->Q)->(G->Q)) z IN sw /\ uf (uf z) IN sw /\
    (!x. x IN gm ==> uf z x IN ring_carrier Fr) /\
    (!x. x IN gm ==> uf (uf z) x IN ring_carrier Fr)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(uf:(G->Q)->(G->Q)) z IN sw /\ uf (uf z) IN sw`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "f1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "f1" MATCH_MP_TAC THEN USE_THEN "f1" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`Fr:Q ring`; `gm:G->bool`; `sw:(G->Q)->bool`;
                     `(uf:(G->Q)->(G->Q)) z`] MLCS_SUBMODULE_VALUES);
      MP_TAC(ISPECL [`Fr:Q ring`; `gm:G->bool`; `sw:(G->Q)->bool`;
                     `(uf:(G->Q)->(G->Q)) (uf z)`] MLCS_SUBMODULE_VALUES)]
    THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION gm
     (\x:G. (jf:C->Q)
        (ring_sum Ap {k | k < n}
           (\k. ring_mul Ap ((h:B->C) ((uo:(G->B)->(G->B)) (y k) x))
                            (w k)))) =
    SND(product_module gm (\i:G. ring_module (Fr:Q ring))) (jf (d:C))
       ((uf:(G->Q)->(G->Q)) z)`
  (LABEL_TAC "e1") THENL
   [USE_THEN "ub1" (SUBST1_TAC o SYM) THEN USE_THEN "vc" SUBST1_TAC THEN
    USE_THEN "f4" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION gm
     (\x:G. (jf:C->Q)
        (ring_sum Ap {k | k < n}
           (\k. ring_mul Ap ((h:B->C) ((uo:(G->B)->(G->B)) (uo (y k)) x))
                            (w k)))) =
    SND(product_module gm (\i:G. ring_module (Fr:Q ring))) (jf (d:C))
       ((uf:(G->Q)->(G->Q)) (uf z))`
  (LABEL_TAC "e2") THENL
   [USE_THEN "ub2" (SUBST1_TAC o SYM) THEN USE_THEN "e1" SUBST1_TAC THEN
    USE_THEN "f4" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:G. x IN gm
           ==> (jf:C->Q)
                (ring_sum Ap {k | k < n}
                   (\k. ring_mul Ap ((h:B->C) ((uo:(G->B)->(G->B)) (y k) x))
                                    (w k))) =
               ring_mul Fr (jf (d:C)) ((uf:(G->Q)->(G->Q)) z x)) /\
    (!x:G. x IN gm
           ==> jf (ring_sum Ap {k | k < n}
                     (\k. ring_mul Ap (h (uo (uo (y k)) x)) (w k))) =
               ring_mul Fr (jf d) (uf (uf z) x))`
  (CONJUNCTS_THEN2 (LABEL_TAC "j1") (LABEL_TAC "j2")) THENL
   [CONJ_TAC THEN X_GEN_TAC `x:G` THEN DISCH_TAC THENL
     [REMOVE_THEN "e1" (MP_TAC o C AP_THM `x:G`);
      REMOVE_THEN "e2" (MP_TAC o C AP_THM `x:G`)] THEN
    REWRITE_TAC[MLCS_FUNCTIONS] THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
    ["e1"; "e2"; "ub1"; "ub2"; "vc"] THEN
  USE_THEN "bun" (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bi:C` STRIP_ASSUME_TAC) o REWRITE_RULE[ring_unit]) THEN
  SUBGOAL_THEN
   `!x:G. x IN gm
          ==> ring_add Ap
               (ring_sum Ap {k | k < n}
                  (\k. ring_mul Ap ((h:B->C) ((uo:(G->B)->(G->B))
                                      (uo ((y:num->G->B) k)) x)) (w k)))
               (ring_mul Ap b ((v:G->C) x)) =
              ring_mul Ap a
               (ring_sum Ap {k | k < n}
                  (\k. ring_mul Ap (h (uo (y k) x)) (w k)))`
  (LABEL_TAC "rap") THENL
   [X_GEN_TAC `x:G` THEN DISCH_TAC THEN USE_THEN "jinj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUM] THEN
    MATCH_MP_TAC MLCS_RING_REL_ID THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k x. k < n /\ x IN gm
           ==> (uo:(G->B)->(G->B)) ((y:num->G->B) k) x IN ring_carrier O) /\
    (!k x. k < n /\ x IN gm ==> uo (uo (y k)) x IN ring_carrier O)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`;
                     `(uo:(G->B)->(G->B)) ((y:num->G->B) k)`]
        MLCS_SUBMODULE_VALUES);
      MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`;
                     `(uo:(G->B)->(G->B)) (uo ((y:num->G->B) k))`]
        MLCS_SUBMODULE_VALUES)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`; `gm:G->bool`;
    `\k:num. (uo:(G->B)->(G->B)) ((y:num->G->B) k)`]
   MLCS_COMPONENTS_BUILD) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cb1")] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`; `gm:G->bool`;
    `\k:num. (uo:(G->B)->(G->B)) (uo ((y:num->G->B) k))`]
   MLCS_COMPONENTS_BUILD) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cb2")] THEN
  SUBGOAL_THEN
   `!k j. k < n /\ j < n
          ==> mul_matrix (O:B ring,Ap:C ring) (h:B->C) n w
                (ring_mul Ap bi a) k j IN ring_carrier O /\
              mul_matrix (O,Ap) h n w (ring_neg Ap bi) k j IN
              ring_carrier O`
  (LABEL_TAC "mats") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MUL_MATRIX_IN_CARRIER THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k e. k < n
          ==> ?t. ITER t (uo:(G->B)->(G->B)) ((y:num->G->B) k) IN
                  module_ideal_pow O
                   (subgroup_generated
                     (FST(product_module gm (\i:G. ring_module (O:B ring))))
                     am,
                    SND(product_module gm (\i:G. ring_module O))) mo e`
  (LABEL_TAC "ynil") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "nil" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < n
        ==> (y:num->G->B) k =
            group_mul (FST(product_module gm (\i:G. ring_module (O:B ring))))
             (RESTRICTION gm
               (\x. ring_sum O {j | j < n}
                      (\j. ring_mul O
                             (mul_matrix (O,Ap:C ring) (h:B->C) n w
                                (ring_mul Ap bi a) k j)
                             ((uo:(G->B)->(G->B)) (y j) x))))
             (RESTRICTION gm
               (\x. ring_sum O {j | j < n}
                      (\j. ring_mul O
                             (mul_matrix (O,Ap) h n w (ring_neg Ap bi) k j)
                             (uo (uo (y j)) x))))`
  (LABEL_TAC "yrel") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `gm:G->bool` THEN
    REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`O:B ring`; `gm:G->bool`; `sm:(G->B)->bool`;
                     `(y:num->G->B) k`] MLCS_SUBMODULE_VALUES) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:G` THEN DISCH_TAC THEN
    USE_THEN "yval" (fun th ->
      GEN_REWRITE_TAC LAND_CONV [MATCH_MP th (ASSUME `(x:G) IN gm`)]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`Ap:C ring`; `b:C`; `bi:C`; `a:C`;
      `ring_sum Ap {j | j < n}
         (\j. ring_mul Ap ((h:B->C) ((uo:(G->B)->(G->B))
                             ((y:num->G->B) j) x)) (w j))`;
      `ring_sum Ap {j | j < n}
         (\j. ring_mul Ap ((h:B->C) ((uo:(G->B)->(G->B))
                             (uo ((y:num->G->B) j)) x)) (w j))`;
      `(v:G->C) x`] MLCS_RING_SOLVE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
    ASM_SIMP_TAC[BASIS_COORDINATES_ADD; BASIS_COORDINATES_MUL; RING_MUL;
                 RING_NEG; RING_SUM] THEN
    BINOP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`O:B ring`; `mo:B->bool`; `gm:G->bool`; `am:(G->B)->bool`;
    `uo:(G->B)->(G->B)`; `n:num`;
    `mul_matrix (O:B ring,Ap:C ring) (h:B->C) n w (ring_mul Ap bi a)`;
    `mul_matrix (O:B ring,Ap:C ring) (h:B->C) n w (ring_neg Ap bi)`;
    `y:num->G->B`] MLCS_NILPOTENT_CORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "yzero")] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `gm:G->bool` THEN
  ASM_REWRITE_TAC[MLCS_FUNCTIONS; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `x:G` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(v:G->C) x = ring_0 Ap` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:B->C`; `O:B ring`; `Ap:C ring`; `n:num`; `w:num->C`;
                   `(v:G->C) x`] BASIS_COORDINATES_EXPAND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "yval" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(x:G) IN gm`))]) THEN
    USE_THEN "yzero" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `k:num < n`)]) THEN
    REWRITE_TAC[MLCS_FUNCTIONS] THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "hh" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul Fr ((jf:C->Q) d) ((z:G->Q) x) = ring_0 Fr` MP_TAC THENL
   [USE_THEN "veq" (fun th ->
      SUBST1_TAC(SYM(MATCH_MP th (ASSUME `(x:G) IN gm`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_domain (Fr:Q ring) /\ (jf:C->Q) d IN ring_carrier Fr /\
    (z:G->Q) x IN ring_carrier Fr /\ ~(jf d = ring_0 Fr)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(d:C = ring_0 Ap)` THEN REWRITE_TAC[] THEN
    USE_THEN "jinj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Two corollaries: the cubic relation (apply the lemma to uf z), and an     *)
(* eigenvector of uf with a unit eigenvalue (the relation with a = 0 and     *)
(* the unit - b^2).                                                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_CUBIC = prove
 (`!(O:B ring) mo (Ap:C ring) (h:B->C) n (w:num->C) (Fr:Q ring) (jf:C->Q)
    (gm:G->bool) (am:(G->B)->bool) sm uo uf a b z.
        local_ring O /\ noetherian_ring O /\ maximal_ideal O mo /\
        ring_homomorphism (O,Ap) h /\ free_basis (O,Ap) h n w /\
        field_of_fractions (Ap,Fr) jf /\
        submodule O (product_module gm (\i:G. ring_module O)) am /\
        finitely_generated_module O
         (subgroup_generated
           (FST(product_module gm (\i:G. ring_module O))) am,
          SND(product_module gm (\i:G. ring_module O))) /\
        submodule O (product_module gm (\i:G. ring_module O)) sm /\
        sm SUBSET am /\
        module_homomorphism O
         ((subgroup_generated
            (FST(product_module gm (\i:G. ring_module O))) am,
           SND(product_module gm (\i:G. ring_module O))),
          (subgroup_generated
            (FST(product_module gm (\i:G. ring_module O))) am,
           SND(product_module gm (\i:G. ring_module O)))) uo /\
        (!y. y IN sm ==> uo y IN sm) /\
        (!y j. y IN sm
               ==> ?d. ITER d uo y IN
                       module_ideal_pow O
                        (subgroup_generated
                          (FST(product_module gm (\i:G. ring_module O))) am,
                         SND(product_module gm (\i:G. ring_module O)))
                        mo j) /\
        module_homomorphism Fr
         ((subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
            (module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)),
           SND(product_module gm (\i:G. ring_module Fr))),
          (subgroup_generated (FST(product_module gm (\i:G. ring_module Fr)))
            (module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm)),
           SND(product_module gm (\i:G. ring_module Fr)))) uf /\
        (!y. y IN sm
             ==> uf (RESTRICTION gm (\x. jf (h (y x)))) =
                 RESTRICTION gm (\x. jf (h (uo y x)))) /\
        a IN ring_carrier Ap /\ ring_unit Ap b /\
        z IN module_span Fr (product_module gm (\i:G. ring_module Fr))
              (IMAGE (\y. RESTRICTION gm (\x. jf (h (y x)))) sm) /\
        group_mul (FST(product_module gm (\i:G. ring_module Fr)))
          (uf (uf (uf z)))
          (SND(product_module gm (\i:G. ring_module Fr)) (jf b) (uf z)) =
        SND(product_module gm (\i:G. ring_module Fr)) (jf a) (uf (uf z))
        ==> uf z = group_id (FST(product_module gm (\i:G. ring_module Fr)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`O:B ring`; `mo:B->bool`; `Ap:C ring`; `h:B->C`; `n:num`; `w:num->C`;
    `Fr:Q ring`; `jf:C->Q`; `gm:G->bool`; `am:(G->B)->bool`;
    `sm:(G->B)->bool`; `uo:(G->B)->(G->B)`; `uf:(G->Q)->(G->Q)`;
    `a:C`; `b:C`; `(uf:(G->Q)->(G->Q)) z`]
   MODULE_SPAN_TOPOLOGICALLY_NILPOTENT_QUADRATIC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`Fr:Q ring`; `gm:G->bool`;
    `module_span Fr (product_module gm (\i:G. ring_module (Fr:Q ring)))
       (IMAGE (\y:G->B. RESTRICTION gm (\x. (jf:C->Q) ((h:B->C) (y x))))
              sm)`;
    `uf:(G->Q)->(G->Q)`] MLCS_ENDOMORPHISM_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    REWRITE_TAC[MLCS_FUNCTIONS];
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the parser's switch as they were.                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_castspan_saved_interface;;
type_invention_error := ml_p_castspan_saved_tie;;
