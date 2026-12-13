(* ========================================================================= *)
(* Exterior powers of modules (for the determinants of modules). For an      *)
(* r-module M = (G,e), exterior_power r n M is /\^n M: the free module on    *)
(* the n-tuples, i.e. on the functions in cartesian_product {i | i < n} (\i. *)
(* group_carrier G), modulo exterior_relations r n M, the span of the        *)
(* multilinearity relations and of the tuples with two equal entries (as     *)
(* tensor_relations and tensor_module in Library/tensor.ml). module_wedge r  *)
(* n M x is the class of the tuple RESTRICTION {i | i < n} x, so only x 0,   *)
(* ..., x (n - 1) matter (MODULE_WEDGE_EQ). A tuple with an entry outside    *)
(* the carrier has wedge 0 (MODULE_WEDGE_OUTSIDE_CARRIER), and               *)
(* MODULE_WEDGE_IN_CARRIER holds for every x. module_alternating r n (M,P) b *)
(* says that b is an alternating multilinear map from the n-tuples of M to P *)
(* that depends only on the first n entries; exterior_lift r n M P b is the  *)
(* induced homomorphism                                                      *)
(* /\^n M -> P (EXTERIOR_LIFT); exterior_power_map (r,r') h n (M,M') f is    *)
(* /\^n f for a ring homomorphism h : r -> r' and an h-semilinear            *)
(* f : M -> M' (EXTERIOR_POWER_MAP, EXTERIOR_POWER_MAP_ID,                   *)
(* EXTERIOR_POWER_MAP_COMPOSE).                                              *)
(*                                                                           *)
(* Section 1: the construction, the universal property, functoriality,       *)
(* /\^0 M = r, /\^1 M = M and the sign of a transposition. Section 2: the    *)
(* sign of a permutation (MODULE_WEDGE_PERMUTE); wedges of a spanning set    *)
(* span /\^n M, so /\^n M = 0 when M is spanned by fewer than n elements     *)
(* (EXTERIOR_POWER_TRIVIAL_ABOVE_RANK); for M free on v 0, ..., v (k - 1)    *)
(* over a nontrivial ring, /\^n M is free on the wedges of the strictly      *)
(* increasing n-tuples of basis vectors (EXTERIOR_POWER_FREE_BASIS); the     *)
(* wedge of k linear combinations of k vectors is the determinant of the     *)
(* coefficients times their wedge (MODULE_WEDGE_LINEAR_COMBINATION), and     *)
(* /\^k f maps the wedge of the basis to module_det f times it               *)
(* (EXTERIOR_POWER_MAP_DET). For s free over r on v 0, ..., v (d - 1)        *)
(* through h, the determinant of multiplication by b is algebra_norm         *)
(* (MODULE_DET_ALGEBRA_NORM), so /\^d of it maps the wedge of v to the norm  *)
(* of b times it (EXTERIOR_POWER_MAP_ALGEBRA_NORM); /\^k of a module free on *)
(* v 0, ..., v (k - 1) is free on the wedge of v (EXTERIOR_POWER_TOP_BASIS); *)
(* for an s-module P = (G,e) with y |-> e y x0 a bijection from s onto G,    *)
(* the e (v i) x0 form an r-basis of P through h                             *)
(* (MODULE_BASIS_RESTRICT_SCALARS_GENERATOR), so /\^d_r P is free on their   *)
(* wedge (EXTERIOR_POWER_RESTRICT_SCALARS_GENERATOR), and for any s-module   *)
(* /\^d of y |-> e y (e g x0) maps the wedge of v to the norm of g times the *)
(* wedge of the e (v i) x0 (EXTERIOR_POWER_MAP_GENERATOR_NORM); none of      *)
(* these needs a nontrivial ring. Section 3: /\^n commutes with base change  *)
(* (EXTERIOR_POWER_BASE_CHANGE). Section 4: /\^n commutes with localization  *)
(* at the powers of g (EXTERIOR_POWER_LOCALIZATION); both isomorphisms are   *)
(* given on wedges through exterior_power_map. If (h,f) satisfies the        *)
(* elementwise localization clauses at g (kernel killed by powers of g,      *)
(* every element a fraction), so does /\^n f                                 *)
(* (EXTERIOR_POWER_MAP_LOCALIZATION_CLAUSES).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 53 theorems of this file is kept.    *)

needs "Library/tensor.ml";;
needs "Library/ring_det.ml";;
needs "Library/linear_algebra.ml";;
needs "Algebra/localization.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 4. Localization at the powers of g. The universal properties of   *)
(* r_s and M_s up to isomorphism, keeping the map; /\^n commutes with        *)
(* localization (base change to the localization and the isomorphisms of     *)
(* Algebra/localization.ml); the elementwise localization clauses for (h,f)  *)
(* give them for /\^n f, by transport along the ring and module isomorphisms *)
(* that the clauses provide.                                                 *)
(* ------------------------------------------------------------------------- *)

let RING_LOCALIZATION_UNIVERSAL_ISOMORPHISM = prove
 (`!r:A ring s (r':B ring) alpha.
        ring_multsys r s /\
        ring_homomorphism (r,r') alpha /\
        (!x. x IN s ==> ring_unit r' (alpha x)) /\
        (!y. y IN ring_carrier r'
             ==> ?a b. a IN ring_carrier r /\ b IN s /\
                       ring_mul r' y (alpha b) = alpha a) /\
        (!x. x IN ring_carrier r
             ==> (alpha x = ring_0 r' <=>
                  ?c. c IN s /\ ring_mul r c x = ring_0 r))
        ==> ?g. ring_isomorphism(ring_localization r s,r') g /\
                !x. x IN ring_carrier r
                    ==> g(ring_fractionate r s x) = alpha x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `r':B ring`; `alpha:A->B`]
                RING_LOCALIZATION_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(A#A->bool)->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:(A#A->bool)->B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!b:A. b IN s ==> b IN ring_carrier r` (LABEL_TAC "scar") THENL
  [ASM_MESON_TAC[RING_MULTSYS_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier r /\ b IN s
          ==> ring_mul r' (g (ring_localequiv r s (a,b))) (alpha b) =
              (alpha:A->B) a`
   (LABEL_TAC "germ") THENL
  [REPEAT STRIP_TAC THEN
   MP_TAC(ISPECL [`r:A ring`; `s:A->bool`; `a:A`; `b:A`]
     LOCALEQUIV_MUL_LCANCEL) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o AP_TERM `g:(A#A->bool)->B`) THEN MP_TAC(ISPECL
    [`ring_localization r s:(A#A->bool)ring`; `r':B ring`; `g:(A#A->bool)->B`]
    RING_HOMOMORPHISM_MUL) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPECL
    [`ring_localequiv r s (a:A,b)`; `ring_fractionate r s (b:A)`]) THEN
   ANTS_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN ASM_SIMP_TAC[];
     MATCH_MP_TAC RING_FRACTIONATE_IN_CARRIER THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
   DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
  [ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
   X_GEN_TAC `z:A#A->bool` THEN STRIP_TAC THEN
   SUBGOAL_THEN `?a:A b:A. a IN ring_carrier r /\ b IN s /\
                           z = ring_localequiv r s (a,b)`
   STRIP_ASSUME_TAC THENL
    [UNDISCH_TAC `(z:A#A->bool) IN ring_carrier (ring_localization r s)` THEN
     ASM_SIMP_TAC[RING_LOCALIZATION_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
     ALL_TAC] THEN
   SUBGOAL_THEN `(alpha:A->B) a = ring_0 r'` ASSUME_TAC THENL
   [USE_THEN "germ" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBST1_TAC(SYM(ASSUME `z = ring_localequiv r s (a:A,b)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL
    [`r:A ring`; `s:A->bool`; `a:A`; `b:A`] RING_LOCALEQUIV_EQ_0_GEN) THEN
   ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check(fun th ->
      is_forall(concl th) && free_in `ring_0 r:A` (concl th))) THEN
   ASM_REWRITE_TAC[];
   REWRITE_TAC[ring_epimorphism] THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[ring_image; EXTENSION; IN_IMAGE] THEN
   X_GEN_TAC `y:B` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_localequiv r s (a:A,b)` THEN
    SUBGOAL_THEN
     `ring_localequiv r s (a:A,b) IN ring_carrier (ring_localization r s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_LOCALEQUIV_IN_CARRIER THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul (r':B ring) y (alpha b) =
                  ring_mul r' (g (ring_localequiv r s (a:A,b))) (alpha b)`
    ASSUME_TAC THENL
     [USE_THEN "germ" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (r':B ring) (alpha (b:A))` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_unit] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `g (ring_localequiv r s (a:A,b)) IN ring_carrier (r':B ring)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
      `ring_mul (r':B ring) y (ring_mul r' (alpha (b:A)) (x:B))` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_MUL_RID]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul (r':B ring) (g (ring_localequiv r s (a:A,b)))
                           (ring_mul r' (alpha b) (x:B))` THEN
    CONJ_TAC THENL
    [SUBGOAL_THEN
       `ring_mul (r':B ring) y (ring_mul r' (alpha (b:A)) (x:B)) =
        ring_mul r' (ring_mul r' y (alpha b)) x /\
        ring_mul (r':B ring) (g (ring_localequiv r s (a:A,b)))
                             (ring_mul r' (alpha b) (x:B)) =
        ring_mul r' (ring_mul r' (g (ring_localequiv r s (a,b))) (alpha b)) x`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
      [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC[];
       ALL_TAC] THEN
     ASM_REWRITE_TAC[] THEN
     USE_THEN "germ" (MP_TAC o SPECL [`a:A`; `b:A`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN SUBST1_TAC THEN REFL_TAC;
     ASM_SMT_TAC[RING_MUL_RID]]]]);;
