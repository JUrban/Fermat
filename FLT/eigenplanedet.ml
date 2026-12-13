(* ========================================================================= *)
(* A Galois-stable plane in the base change of a Galois lattice: its         *)
(* determinants are cyclotomic.                                              *)
(*                                                                           *)
(* Setting: oo a DVR with fraction field K (emb), j its maximal ideal with   *)
(* lam IN j (lam prime), V = (G,sm) a free oo-module of finite rank, rho a   *)
(* unital multiplicative action of Gal(k/Q) on V by module endomorphisms     *)
(* (k algebraically closed of characteristic 0), j-adically continuous       *)
(* (for each n, rho g - 1 maps V into j^n V for g fixing some finite set),   *)
(* and W a rho-stable K-subspace of V_K with a basis of size 2 whose         *)
(* determinant at each Frobenius element above l, l prime to M and outside   *)
(* S, is l. Then for g acting on the lam^n-th roots of unity by z -> z^a,    *)
(* the determinant of g on W is emb d for some d in oo with d == a mod       *)
(* lam^n.                                                                    *)
(*                                                                           *)
(* Proof: the lattice L = {x | x IN V /\ x (x) 1 IN W} is a saturated        *)
(* rho-stable submodule, free of rank 2 over the PID oo                      *)
(* (BASE_CHANGE_MODULE_LATTICE_MATCHED_BASES); a basis of L gives a matrix   *)
(* representation r of the Galois group in GL_2(oo)                          *)
(* (GROUP_ACTION_MODULE_BASIS_MATRIX_REP) whose determinant is the           *)
(* determinant on W (MODULE_DET_BASIS); r is j-adically continuous by the    *)
(* saturation of L (MODULE_IDEAL_PRODUCT_PRINCIPAL_SATURATED, coordinates    *)
(* by MODULE_BASIS_PAIR_COORDINATES_UNIQUE); the engine                      *)
(* GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS_UNCOND (FLT/galrepfrob.ml)    *)
(* then gives the congruence. Stated for a general lattice V.                *)
(*                                                                           *)
(* General lemmas: BASE_CHANGE_MODULE_CLEAR_DENOMINATORS,                    *)
(* BASE_CHANGE_MODULE_UNIT_INJECTIVE, BASE_CHANGE_MODULE_UNIT_INDEPENDENT,   *)
(* BASE_CHANGE_MODULE_LATTICE_MATCHED_BASES,                                 *)
(* GROUP_ACTION_MODULE_BASIS_MATRIX_REP, ABELIAN_GROUP_SUM_PAIR,             *)
(* MODULE_IDEAL_PRODUCT_PRINCIPAL_SUBSET,                                    *)
(* MODULE_IDEAL_PRODUCT_PRINCIPAL_SATURATED,                                 *)
(* MODULE_BASIS_PAIR_COORDINATES_UNIQUE.                                     *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; real at the end; the interface is restored at the        *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 10 theorems of this file are kept.   *)

let eigenplanedet_saved_interface = !the_interface;;

needs "Library/galois.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "ANT/fingen_group.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/dedekind_zeta.ml";;
needs "Library/tensor.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/pidmodules.ml";;
needs "ANT/dedekind_struct.ml";;
needs "FLT/galrepfrob.ml";;

prioritize_num();;

let BASE_CHANGE_MODULE_CLEAR_DENOMINATORS = prove
 (`!(r:A ring) (k:C ring) (h:A->C) G (e:A->B->B) z.
        field_of_fractions (r,k) h /\ module r (G,e) /\
        z IN group_carrier(FST(base_change_module (r,k) h (G,e)))
        ==> ?d x. d IN ring_carrier r /\ ~(d = ring_0 r) /\
                  x IN group_carrier G /\
                  SND(base_change_module (r,k) h (G,e)) (h d) z =
                  module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    BASE_CHANGE_MODULE) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    BASE_CHANGE_MODULE_RESTRICT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,k:C ring) (h:A->C)`;
                 `(G:B group,e:A->B->B)`] MODULE_TENSOR_INDUCT) THEN
  DISCH_THEN(MP_TAC o SPEC
   `{w | w IN group_carrier(FST(base_change_module (r,k) h (G,e))) /\
         ?d x. d IN ring_carrier r /\ ~(d = ring_0 r) /\
               x IN group_carrier G /\
               SND(base_change_module (r,k) h (G,e)) ((h:A->C) d) w =
               module_tensor r (algebra_module (r,k) h,(G:B group,e:A->B->B))
                 (ring_1 k) x}`) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th] THEN ASSUME_TAC th) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `!t c x. t IN ring_carrier k /\ c IN ring_carrier k /\
            x IN group_carrier G
            ==> SND(base_change_module (r,k) h (G,e)) t
                 (module_tensor r (algebra_module (r,k) h,(G,e)) c x) =
                module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                                 (G:B group,e:A->B->B)) (ring_mul k t c) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `t:C`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c x. c IN ring_carrier k /\ x IN group_carrier G
          ==> module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                               (G:B group,e:A->B->B)) c x IN
              group_carrier(FST(base_change_module (r,k) h (G,e)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,k:C ring) (h:A->C)`;
                   `(G:B group,e:A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                 FST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; FST; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`c:C`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `c:C` o last o CONJUNCTS o
      GEN_REWRITE_RULE I [field_of_fractions]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`b:A`; `(e:A->B->B) a y`] THEN
    ASM_SIMP_TAC[MODULE_SMUL; RING_HOMOMORPHISM_IN_CARRIER] THEN
    TRY(CONJ_TAC THENL [ASM_MESON_TAC[MODULE_SMUL]; ALL_TAC]) THEN
    SUBGOAL_THEN `(h:A->C) a IN ring_carrier k /\ h b IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID]] THEN
  SUBGOAL_THEN
   `module (k:C ring)
     (FST(base_change_module (r:A ring,k) (h:A->C) (G:B group,e:A->B->B)),
      SND(base_change_module (r,k) h (G,e)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  ABBREV_TAC `BG = FST(base_change_module (r:A ring,k:C ring) (h:A->C)
                        (G:B group,e:A->B->B))` THEN
  ABBREV_TAC `bs = SND(base_change_module (r:A ring,k:C ring) (h:A->C)
                        (G:B group,e:A->B->B))` THEN
  GEN_REWRITE_TAC I [prove
   (`!(r:A ring) (M:X group#(A->X->X)) s.
       submodule r M s <=>
       s subgroup_of FST M /\
       (!a x. a IN ring_carrier r /\ x IN s ==> SND M a x IN s)`,
    REWRITE_TAC[FORALL_PAIR_THM; submodule])] THEN
  UNDISCH_TAC `BG = FST(tensor_module r (algebra_module (r:A ring,k:C ring)
                 (h:A->C),(G:B group,e:A->B->B)))` THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]) THEN
                       REWRITE_TAC[GSYM th]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `w:(C#B->A)->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a:A`; `w:(C#B->A)->bool`] o check
     (fun th -> free_in
        `SND (tensor_module r (algebra_module (r:A ring,k:C ring)
           (h:A->C),(G:B group,e:A->B->B)))` (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]] THEN
  FIRST_X_ASSUM(K ALL_TAC o check
   (fun th -> free_in
      `SND (tensor_module r (algebra_module (r:A ring,k:C ring)
         (h:A->C),(G:B group,e:A->B->B)))` (concl th))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check
   (fun th -> free_in `ring_mul (k:C ring)` (concl th))) THEN
  (SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->C) a IN ring_carrier k`
   ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC]) THEN
  MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l
     (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)))
    [MODULE_SMUL; MODULE_SMUL_ID; MODULE_SMUL_INV; MODULE_SMUL_MUL;
     MODULE_MUL_SMUL] THEN
  MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l
     (ASSUME `module (r:A ring) (G:B group,e:A->B->B)`)))
    [MODULE_SMUL] THEN
  MAP_EVERY (fun l -> ASSUME_TAC(MATCH_MP l (ASSUME
     `group_homomorphism (G:B group,BG:((C#B->A)->bool)group)
        (module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                          (G,e:A->B->B)) (ring_1 k))`)))
    [GROUP_HOMOMORPHISM_OF_ID; GROUP_HOMOMORPHISM_INV;
     GROUP_HOMOMORPHISM_MUL] THENL
   [ALL_TAC;
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`d:A`; `(e:A->B->B) a x`] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS `bs ((h:A->C) a) (bs (h d) (w:(C#B->A)->bool))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM
       (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]] THEN
  REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!d d' w x.
      d IN ring_carrier r /\ d' IN ring_carrier r /\
      w IN group_carrier BG /\ x IN group_carrier G /\
      bs ((h:A->C) d) w =
      module_tensor r (algebra_module (r:A ring,k:C ring) h,
                       (G:B group,e:A->B->B)) (ring_1 k) x
      ==> bs (h (ring_mul r d' d)) (w:(C#B->A)->bool) =
          module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k) (e d' x)`
  (LABEL_TAC "L") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (r:A ring,k:C ring) h`)];
    ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_ID] THEN
    MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `group_id G:B`] THEN
    ASM_SIMP_TAC[RING_1; GROUP_ID; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism (r:A ring,k:C ring) h`)] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [integral_domain]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `w:(C#B->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`d:A`; `group_inv G x:B`] THEN
    ASM_SIMP_TAC[GROUP_INV];
    MAP_EVERY X_GEN_TAC [`w1:(C#B->A)->bool`; `w2:(C#B->A)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `d1:A` (X_CHOOSE_THEN `x1:B` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `d2:A` (X_CHOOSE_THEN `x2:B` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul r d1 d2:A`; `group_mul G ((e:A->B->B) d2 x1) (e d1 x2)`] THEN
    ASM_SIMP_TAC[RING_MUL; GROUP_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    BINOP_TAC THENL
   [SUBGOAL_THEN `ring_mul r d1 d2 = ring_mul r d2 (d1:A)` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
        (G:B group,e:A->B->B)) (ring_1 k) (e d2 x1)` THEN
    CONJ_TAC THENL
     [USE_THEN "L" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
    TRANS_TAC EQ_TRANS
     `module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
        (G:B group,e:A->B->B)) (ring_1 k) (e d1 x2)` THEN
    CONJ_TAC THENL
     [FIRST [USE_THEN "L" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC;
             ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]]]]);;
let BASE_CHANGE_MODULE_UNIT_INJECTIVE = prove
 (`!(r:A ring) (k:C ring) (h:A->C) G (e:A->B->B) b u v.
        ring_monomorphism(r,k) h /\ module r (G,e) /\
        FINITE b /\ module_basis r (G,e) b /\
        u IN group_carrier G /\ v IN group_carrier G /\
        module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k) u =
        module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k) v
        ==> u = v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `u:B`]
    MODULE_BASIS_COORDINATES) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `v:B`]
    MODULE_BASIS_COORDINATES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->A` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!b0:B. b0 IN b ==> (c:B->A) b0 = d b0` ASSUME_TAC THENL
   [X_GEN_TAC `b0:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                   `b0:B`] MODULE_BASIS_COORDINATE_FUNCTIONAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `lam:B->A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FST] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `ring_additive_group(k:C ring)`;
                   `ring_mul(k:C ring)`; `(h:A->C) o (lam:B->A)`]
      BASE_CHANGE_MODULE_UNIVERSAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
      UNDISCH_TAC `module_homomorphism r ((G,e),ring_module r) (lam:B->A)` THEN
      REWRITE_TAC[module_homomorphism; ring_module; GROUP_HOMOMORPHISM] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      UNDISCH_TAC `ring_homomorphism(r:A ring,k:C ring) h` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `kk:(((C#B)->A)->bool)->C` MP_TAC) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `u:B` th) THEN MP_TAC(SPEC `v:B` th)) THEN
    ASM_REWRITE_TAC[o_THM] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(lam:B->A) u = lam v` MP_TAC THENL
     [UNDISCH_TAC `ring_monomorphism(r:A ring,k:C ring) h` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]]);;
let BASE_CHANGE_MODULE_UNIT_INDEPENDENT = prove
 (`!(r:A ring) (k:C ring) (h:A->C) G (e:A->B->B) b d.
        field_of_fractions (r,k) h /\ module r (G,e) /\
        FINITE b /\ module_basis r (G,e) b /\
        module_independent r (G,e) d
        ==> module_independent k (base_change_module (r,k) h (G,e))
             (IMAGE (module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k))
                    d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (k:C ring)
     (FST(base_change_module (r:A ring,k) (h:A->C) (G:B group,e:A->B->B)),
      SND(base_change_module (r,k) h (G,e)))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\
          module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                           (G:B group,e:A->B->B)) (ring_1 k) x =
          module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k) y
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `b:B->bool`; `x:B`; `y:B`]
      BASE_CHANGE_MODULE_UNIT_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[module_independent] THEN
  UNDISCH_TAC `module_independent (r:A ring) (G:B group,e:A->B->B) d` THEN
  REWRITE_TAC[module_independent] THEN STRIP_TAC THEN
  ABBREV_TAC `u = module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                    (G:B group,e:A->B->B)) (ring_1 k)` THEN
  ABBREV_TAC `BG = FST(base_change_module (r:A ring,k:C ring) (h:A->C)
                        (G:B group,e:A->B->B))` THEN
  ABBREV_TAC `bs = SND(base_change_module (r:A ring,k:C ring) (h:A->C)
                        (G:B group,e:A->B->B))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:((C#B->A)->bool)->bool`; `c:((C#B->A)->bool)->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`u:B->(C#B->A)->bool`; `d:B->bool`;
                 `t:((C#B->A)->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `!x y. x IN t0 /\ y IN t0 /\ (u:B->(C#B->A)->bool) x = u y ==> x = y`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`BG:((C#B->A)->bool)group`; `u:B->(C#B->A)->bool`;
    `\x:(C#B->A)->bool. (bs:C->((C#B->A)->bool)->(C#B->A)->bool)
      ((c:((C#B->A)->bool)->C) x) x`; `t0:B->bool`]
    GROUP_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; o_DEF])) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`;
    `\x:B. (c:((C#B->A)->bool)->C) (u x)`; `t0:B->bool`]
    FRACTION_FIELD_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `a:B->A`)))) THEN
  SUBGOAL_THEN `!x:B. x IN t0 ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->C) D IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:B->(C#B->A)->bool) (group_sum G t0 (\y. (e:A->B->B) (a y) y)) =
    u (group_id G)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
      `BG:((C#B->A)->bool)group`;
      `\a:A. (bs:C->((C#B->A)->bool)->(C#B->A)->bool) ((h:A->C) a)`;
      `u:B->(C#B->A)->bool`; `t0:B->bool`; `a:B->A`]
      MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET] THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
      EXISTS_TAC `k:C ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_sum BG t0 (\y. bs ((h:A->C) D)
        (bs ((c:((C#B->A)->bool)->C) (u y)) ((u:B->(C#B->A)->bool) y)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`))];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `bs ((h:A->C) D) (group_sum BG t0
        (\y. bs ((c:((C#B->A)->bool)->C) (u y))
                 ((u:B->(C#B->A)->bool) y)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`BG:((C#B->A)->bool)group`; `BG:((C#B->A)->bool)group`;
        `(bs:C->((C#B->A)->bool)->(C#B->A)->bool) ((h:A->C) D)`;
        `t0:B->bool`;
        `\y. (bs:C->((C#B->A)->bool)->(C#B->A)->bool)
               ((c:((C#B->A)->bool)->C) (u y)) ((u:B->(C#B->A)->bool) y)`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      REWRITE_TAC[o_DEF] THEN
      DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
        ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
        REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
          (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`);
          MATCH_MP MODULE_SMUL_MUL
          (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)];
        ASM_SIMP_TAC[FINITE_RESTRICT];
        ASM_SIMP_TAC[MATCH_MP MODULE_SMUL
          (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [module_homomorphism] (ASSUME
     `module_homomorphism r ((G:B group,e:A->B->B),BG,
        (\a. (bs:C->((C#B->A)->bool)->(C#B->A)->bool) ((h:A->C) a)))
        (u:B->(C#B->A)->bool)`))) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID
      (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_sum G t0 (\y. (e:A->B->B) (a y) y) = group_id G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ASSUME `!x y. x IN group_carrier G /\ y IN group_carrier G /\
                   (u:B->(C#B->A)->bool) x = u y ==> x = y`) THEN
    ASM_REWRITE_TAC[GROUP_SUM; GROUP_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t0:B->bool`; `a:B->A`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((h:A->C) D = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0; ring_monomorphism; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:C ring`; `(h:A->C) D`;
                 `(c:((C#B->A)->bool)->C) (u(x:B))`]
    INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MATCH_MP RING_HOMOMORPHISM_0
    (ASSUME `ring_homomorphism (r:A ring,k:C ring) h`)]);;
let BASE_CHANGE_MODULE_LATTICE_MATCHED_BASES = prove
 (`!(r:A ring) (k:C ring) (h:A->C) G (e:A->B->B) b W c.
        PID r /\ field_of_fractions (r,k) h /\ module r (G,e) /\
        FINITE b /\ module_basis r (G,e) b /\
        submodule k (base_change_module (r,k) h (G,e)) W /\
        FINITE c /\
        module_basis k (subgroup_generated
                         (FST(base_change_module (r,k) h (G,e))) W,
                        SND(base_change_module (r,k) h (G,e))) c
        ==> ?d. FINITE d /\ CARD d = CARD c /\
                module_basis r
                 (subgroup_generated G
                   {x | x IN group_carrier G /\
                        module_tensor r (algebra_module (r,k) h,(G,e))
                          (ring_1 k) x IN W}, e) d /\
                module_basis k (subgroup_generated
                         (FST(base_change_module (r,k) h (G,e))) W,
                        SND(base_change_module (r,k) h (G,e)))
                  (IMAGE (module_tensor r (algebra_module (r,k) h,(G,e))
                            (ring_1 k)) d)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (k:C ring)
     (FST(base_change_module (r:A ring,k) (h:A->C) (G:B group,e:A->B->B)),
      SND(base_change_module (r,k) h (G,e))) /\
    submodule k
     (FST(base_change_module (r:A ring,k) (h:A->C) (G:B group,e:A->B->B)),
      SND(base_change_module (r,k) h (G,e))) W`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. module_independent r (G:B group,e:A->B->B) d
        ==> module_independent (k:C ring)
             (FST(base_change_module (r:A ring,k) (h:A->C) (G,e)),
              SND(base_change_module (r,k) h (G,e)))
             (IMAGE (module_tensor r (algebra_module (r,k) h,(G,e))
                     (ring_1 k)) d)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[PAIR] THEN
    MATCH_MP_TAC BASE_CHANGE_MODULE_UNIT_INDEPENDENT THEN
    EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  REWRITE_TAC[FST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\
          module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                           (G:B group,e:A->B->B)) (ring_1 k) x =
          module_tensor r (algebra_module (r,k) h,(G,e)) (ring_1 k) y
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `b:B->bool`; `x:B`; `y:B`]
      BASE_CHANGE_MODULE_UNIT_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ASSUME `module_basis r (G:B group,e:A->B->B) b`) THEN
  REWRITE_TAC[module_basis] THEN STRIP_TAC THEN
  ABBREV_TAC `u = module_tensor r (algebra_module (r:A ring,k:C ring) (h:A->C),
                    (G:B group,e:A->B->B)) (ring_1 k)` THEN
  ABBREV_TAC `BG = FST(base_change_module (r:A ring,k:C ring) (h:A->C)
                        (G:B group,e:A->B->B))` THEN
  ABBREV_TAC `bs = SND(base_change_module (r:A ring,k:C ring) (h:A->C)
                        (G:B group,e:A->B->B))` THEN
  ABBREV_TAC `L = {x | x IN group_carrier G /\
                       (u:B->(C#B->A)->bool) x IN W}`) THEN
  (MP_TAC(ASSUME `submodule (k:C ring) (BG:((C#B->A)->bool)group,bs) W`) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN STRIP_TAC THEN
  MP_TAC(ASSUME `module_homomorphism r ((G:B group,e:A->B->B),BG,
    (\a. (bs:C->((C#B->A)->bool)->(C#B->A)->bool) ((h:A->C) a)))
    (u:B->(C#B->A)->bool)`) THEN
  REWRITE_TAC[module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> MAP_EVERY
    (fun l -> ASSUME_TAC(MATCH_MP l th))
    [GROUP_HOMOMORPHISM_OF_ID; GROUP_HOMOMORPHISM_INV;
     GROUP_HOMOMORPHISM_MUL]) ASSUME_TAC) THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->C) a IN ring_carrier k`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL; MATCH_MP MODULE_SMUL
      (ASSUME `module r (G:B group,e:A->B->B)`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `L:B->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "L" THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:B->bool`) THEN
  (REWRITE_TAC[GSYM module_basis] THEN
   ASM_SIMP_TAC[MODULE_BASIS_SUBMODULE]) THEN
  (SUBGOAL_THEN
   `!x:B. x IN L <=> x IN group_carrier G /\ (u:B->(C#B->A)->bool) x IN W`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `{x | x IN group_carrier G /\
                 (u:B->(C#B->A)->bool) x IN W} = L`); IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (u:B->(C#B->A)->bool) d SUBSET W` ASSUME_TAC THENL
   [UNDISCH_TAC `d SUBSET (L:B->bool)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span (k:C ring) (BG:((C#B->A)->bool)group,bs)
      (IMAGE (u:B->(C#B->A)->bool) d) = W`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:(C#B->A)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `w:(C#B->A)->bool`]
      BASE_CHANGE_MODULE_CLEAR_DENOMINATORS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:A` (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:B->(C#B->A)->bool) x IN W` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:B->(C#B->A)->bool) x IN
      module_span (k:C ring) (BG:((C#B->A)->bool)group,bs) (IMAGE u d)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
        `BG:((C#B->A)->bool)group`;
        `\a:A. (bs:C->((C#B->A)->bool)->(C#B->A)->bool) ((h:A->C) a)`;
        `u:B->(C#B->A)->bool`; `d:B->bool`] MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
          EXISTS_TAC `k:C ring` THEN ASM_REWRITE_TAC[];
          UNDISCH_TAC `d SUBSET (L:B->bool)` THEN
          ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM
        `\s:((C#B->A)->bool)->bool. (u:B->(C#B->A)->bool) x IN s`) THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SPEC_TAC(`(u:B->(C#B->A)->bool) x`,`z:(C#B->A)->bool`) THEN
      REWRITE_TAC[GSYM SUBSET] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_RESTRICT_SCALARS THEN EXISTS_TAC `k:C ring` THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
        MATCH_MP_TAC(SET_RULE
         `(s:((C#B->A)->bool)->bool) SUBSET t ==> c INTER s SUBSET t`) THEN
        MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->C) d0 = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; ring_monomorphism; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `w = (bs:C->((C#B->A)->bool)->(C#B->A)->bool)
            (ring_inv k ((h:A->C) d0)) ((u:B->(C#B->A)->bool) x)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`));
        RING_INV; FIELD_MUL_LINV; MATCH_MP MODULE_1_SMUL
        (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP MODULE_SPAN_CLOSED
      (ASSUME `module (k:C ring) (BG:((C#B->A)->bool)group,bs)`)) THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:C ring`; `subgroup_generated (BG:((C#B->A)->bool)group) W`;
    `bs:C->((C#B->A)->bool)->(C#B->A)->bool`; `c:((C#B->A)->bool)->bool`;
    `IMAGE (u:B->(C#B->A)->bool) d`] MODULE_BASIS_FINITE_CARD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASIS_SUBMODULE; MODULE_SUBMODULE] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1(GEN_REWRITE_RULE I
      [integral_domain] (MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN th))]);
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `d SUBSET (L:B->bool)` THEN ASM_REWRITE_TAC[SUBSET] THEN
  ASM_SMT_TAC[]));;

prioritize_real();;

the_interface := eigenplanedet_saved_interface;;
