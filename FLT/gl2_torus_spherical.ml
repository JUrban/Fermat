(* ========================================================================= *)
(* Lattices in modules of GL2 of a finite field and their reductions: the    *)
(* notion, general lemmas, and the modules without a vector fixed by the     *)
(* unipotent matrices (the cuspidal modules).                                *)
(*                                                                           *)
(* f is a finite field with q elements, G = GL2(f), k a field of             *)
(* characteristic 0, (M,act) a module of G over k with a finite basis, b a   *)
(* principal ideal domain with a ring monomorphism iota : b -> k and a       *)
(* residue map pl : b -> kf onto a field.                                    *)
(*                                                                           *)
(*   - group_lattice_reduction b iota k kf pl G M act vm ra: the module      *)
(*     (vm,ra) of G over kf is the reduction of a lattice of M: there are a  *)
(*     b-submodule la of M, stable under G, free with a finite basis that is *)
(*     a basis of M over k, and a map u of la onto vm that is additive,      *)
(*     semilinear over pl and equivariant, and whose kernel consists of the  *)
(*     multiples d z with pl d = 0 (the hypotheses of ML_COEFF_REDUCE for    *)
(*     the lattice la). GROUP_LATTICE_REDUCTION_TRANSPORT gives it from a    *)
(*     b-module L with a finite basis, an action of G and an injective       *)
(*     equivariant b-linear map j : L -> M that carries the basis to a basis *)
(*     of M, with a reduction map on L.                                      *)
(*   - General lemmas: the trace of a map x |-> phi(x) w                     *)
(*     (MODULE_TRACE_RANK_ONE_MAP); common denominators                      *)
(*     (RING_OF_INT_COMMON_DENOMINATOR); the lattice lemma                   *)
(*     MODULE_LATTICE_BASIS: a b-submodule of M that lies in the b-span of a *)
(*     finite set independent over k and that spans M over k has a finite    *)
(*     b-basis, and every finite b-basis of it is a basis of M over k;       *)
(*     functions on a finite transitive G-set: a submodule that occurs once  *)
(*     (every equivariant map of it into all functions is a multiple of the  *)
(*     inclusion) has at most a line of vectors fixed by the stabilizer of a *)
(*     point, spanned by a vector with the value 1 at the point              *)
(*     (GROUP_ACTION_FUNCTIONS_ONCE_FIXED_LINE); the proof uses the          *)
(*     operators E_h(y)(x) = SUM y(g h x0) over the g with g x0 = x.         *)
(*   - Spherical pairs. Let v in M be fixed by the diagonal matrices, lam a  *)
(*     linear functional on M invariant under them with lam(v) = 1, and let  *)
(*     no nonzero vector of M be fixed by the unipotent matrices u_s =       *)
(*     (1 s; 0 1). Then lam(u_s v) = -1/(q - 1) for s <> 0                   *)
(*     (GL2_SPHERICAL_UNIPOTENT_VALUE), the vectors u_s v, s <> 0, are       *)
(*     independent, and a combination y of them has the coefficients         *)
(*     ((q - 1)/q) (lam(u_(-s) y) - lam(y)) (GL2_SPHERICAL_COORDINATES); if  *)
(*     the vectors fixed by the diagonal matrices are the line k v then      *)
(*     |T| lam(h v) is the sum of the traces of h t over the diagonal        *)
(*     matrices t (GL2_SPHERICAL_FUNCTION_TRACE), so the values lam(g v) are *)
(*     rational when the character is.                                       *)
(*   - THE LATTICE (GL2_SPHERICAL_LATTICE): for M of dimension q - 1 with    *)
(*     rational character the set of the y with lam(g y) in iota(b) for all  *)
(*     g is a lattice of M; and its reduction is the heart of the functions  *)
(*     on the projective line, twisted by a sign character sg of the         *)
(*     determinant, when sg(det gm) trace(gm) + 2 lies in the maximal ideal  *)
(*     for the matrices gm without eigenvalue                                *)
(*     (GL2_CUSPIDAL_LATTICE_REDUCTION_SIGN, from                            *)
(*     GL2_CUSPIDAL_LATTICE_REDUCTION_MAP, for GL2(F_q), q prime).           *)
(*                                                                           *)
(* The needs line: FLT/gl2_torus_lattices.ml (the transfer of the            *)
(* properties of a module to a lattice) and through it the files on the      *)
(* torus modules and the projective line. The file sets the numeral          *)
(* priority to num and type_invention_error on for its text, and restores    *)
(* both at the end.                                                          *)
(* ========================================================================= *)

needs "FLT/gl2_torus_lattices.ml";;

let gl2_torus_spherical_saved_interface = !the_interface;;
let gl2_torus_spherical_saved_invention = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The clauses of GROUP_MODULE_ACTION for a group module given as a theorem  *)
(* (an assumption): module, closure, identity, products, sums, inverses,     *)
(* zero, scalars, with FST and SND reduced.                                  *)
(* ------------------------------------------------------------------------- *)

let gl2ts_action th =
  REWRITE_RULE[FST; SND] (MATCH_MP GROUP_MODULE_ACTION th);;

(* Instances of the assumption labelled lab at the terms tms are put on the  *)
(* goal, and the tactic tac runs while that assumption is set aside (so that *)
(* it cannot rewrite its own instances to T).                                *)

let gl2ts_inst lab tms tac =
  REMOVE_THEN lab (fun th ->
    MAP_EVERY (fun tm -> MP_TAC(SPEC tm th)) tms THEN tac THEN
    LABEL_TAC lab th);;

(* An assumption of the form "... ==> x = t" with a variable x on the left   *)
(* would be tried by the simplifier as a conditional rewrite of every term   *)
(* of the type of x. Such an assumption is kept doubly negated (gl2ts_guard) *)
(* and recovered where it is used (gl2ts_plain).                             *)

let gl2ts_guard = MATCH_MP (TAUT `p ==> ~ ~p`);;

let gl2ts_plain = CONV_RULE(REWR_CONV(TAUT `~ ~p <=> p`));;

(* ------------------------------------------------------------------------- *)
(* The reduction of a lattice.                                               *)
(* ------------------------------------------------------------------------- *)

let group_lattice_reduction = new_definition
 `group_lattice_reduction (b:B ring) (iota:B->A) (k:A ring) (kf:K ring)
        (pl:B->K) (G:L group) (M:C group#(A->C->C)) (act:L->C->C)
        (vm:D group#(K->D->D)) (ra:L->D->D) <=>
        group_module kf G vm ra /\
        ?la bs u.
           la SUBSET group_carrier(FST M) /\
           submodule b (restrict_scalars iota M) la /\
           FINITE bs /\
           module_basis b
             (subgroup_generated (FST M) la,SND(restrict_scalars iota M)) bs /\
           module_basis k M bs /\
           (!s y. s IN group_carrier G /\ y IN la ==> act s y IN la) /\
           group_homomorphism (subgroup_generated (FST M) la,FST vm) u /\
           IMAGE u la = group_carrier(FST vm) /\
           (!d y. d IN ring_carrier b /\ y IN la
                  ==> u(SND M (iota d) y) = SND vm (pl d) (u y)) /\
           (!s y. s IN group_carrier G /\ y IN la
                  ==> u(act s y) = ra s (u y)) /\
           (!y. y IN la
                ==> (u y = group_id(FST vm) <=>
                     ?d z. d IN ring_carrier b /\ pl d = ring_0 kf /\
                           z IN la /\ y = SND M (iota d) z))`;;

(* The action on the reduction matters only on the carrier.                  *)
let GROUP_LATTICE_REDUCTION_ACTION_EQ = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) (G:L group)
    (M:C group#(A->C->C)) (act:L->C->C) (vm:D group#(K->D->D)) ra ra'.
        group_lattice_reduction b iota k kf pl G M act vm ra /\
        group_module kf G vm ra' /\
        (!s x. s IN group_carrier G /\ x IN group_carrier(FST vm)
               ==> ra' s x = ra s x)
        ==> group_lattice_reduction b iota k kf pl G M act vm ra'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_lattice_reduction] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT2)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `la:C->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `bs:C->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:C->D` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`s:L`; `y:C`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:C->D) y IN group_carrier(FST(vm:D group#(K->D->D)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (u:C->D) la = group_carrier(FST(vm:D group#(K->D->D)))` THEN
    UNDISCH_TAC `(y:C) IN la` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:C->D) ((act:L->C->C) s y) = (ra:L->D->D) s (u y)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN USE_THEN "eq" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Transport: a b-module N with a finite basis and an action of G, an        *)
(* injective equivariant b-linear map j of N into M that carries the basis   *)
(* to a basis of M over k, and a reduction map on N give a lattice of M (the *)
(* image of j) with its reduction.                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_LATTICE_REDUCTION_TRANSPORT = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) (G:L group)
    (M:C group#(A->C->C)) (act:L->C->C) (vm:D group#(K->D->D)) (ra:L->D->D)
    (N:E group#(B->E->E)) (rhol:L->E->E) bl (j:E->C) (u:E->D).
        ring_homomorphism (b,k) iota /\
        group_module k G M act /\ group_module kf G vm ra /\
        group_module b G N rhol /\ FINITE bl /\ module_basis b N bl /\
        group_module_homomorphism b G (N,restrict_scalars iota M)
          (rhol,act) j /\
        (!x y. x IN group_carrier(FST N) /\ y IN group_carrier(FST N) /\
               j x = j y ==> x = y) /\
        module_basis k M (IMAGE j bl) /\
        group_homomorphism (FST N,FST vm) u /\
        IMAGE u (group_carrier(FST N)) = group_carrier(FST vm) /\
        (!a y. a IN ring_carrier b /\ y IN group_carrier(FST N)
               ==> u(SND N a y) = SND vm (pl a) (u y)) /\
        (!s y. s IN group_carrier G /\ y IN group_carrier(FST N)
               ==> u(rhol s y) = ra s (u y)) /\
        (!y. y IN group_carrier(FST N)
             ==> (u y = group_id(FST vm) <=>
                  ?a z. a IN ring_carrier b /\ pl a = ring_0 kf /\
                        z IN group_carrier(FST N) /\ y = SND N a z))
        ==> group_lattice_reduction b iota k kf pl G M act vm ra`,
  let expla = SUBST1_TAC(SYM(ASSUME
   `IMAGE (j:E->C) (group_carrier ng) = la`)) in
  REWRITE_TAC[FORALL_PAIR_THM; group_lattice_reduction; FST; SND;
              RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `G:L group`; `vg:C group`; `sm:A->C->C`; `act:L->C->C`;
    `wg:D group`; `wm:K->D->D`; `ra:L->D->D`; `ng:E group`; `nm:B->E->E`;
    `rhol:L->E->E`; `bl:E->bool`; `j:E->C`; `u:E->D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "jhom") (LABEL_TAC "jeq") o
      REWRITE_RULE[group_module_homomorphism; FST])
   (CONJUNCTS_THEN2 (LABEL_TAC "jinj") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "uhom") (CONJUNCTS_THEN2 (LABEL_TAC "uim")
   (CONJUNCTS_THEN2 (LABEL_TAC "usm") (CONJUNCTS_THEN2 (LABEL_TAC "ueq")
     (LABEL_TAC "uker")))))))))))))) THEN
  SUBGOAL_THEN
   `module k (vg:C group,sm:A->C->C) /\ module b (ng:E group,nm:B->E->E)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "jhom" (STRIP_ASSUME_TAC o REWRITE_RULE[module_homomorphism]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module (b:B ring) (G:L group) (ng:E group,nm:B->E->E)
                 (rhol:L->E->E)`)) THEN
  DISCH_THEN(LABEL_TAC "rclo" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(!x:E. x IN group_carrier ng ==> (j:E->C) x IN group_carrier vg) /\
    (!x y. x IN group_carrier ng /\ y IN group_carrier ng
           ==> j(group_mul ng x y) = group_mul vg (j x) (j y)) /\
    (!x:E. x IN group_carrier ng ==> (u:E->D) x IN group_carrier wg) /\
    (!x y. x IN group_carrier ng /\ y IN group_carrier ng
           ==> u(group_mul ng x y) = group_mul wg (u x) (u y))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (ng:E group,vg:C group) j` THEN
    USE_THEN "uhom" MP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `la = IMAGE (j:E->C) (group_carrier ng)` THEN
  SUBGOAL_THEN `(la:C->bool) subgroup_of vg` ASSUME_TAC THENL
   [EXPAND_TAC "la" THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ng:E group` THEN ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated vg (la:C->bool)) = la`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier b /\ x IN group_carrier ng
          ==> (nm:B->E->E) a x IN group_carrier ng`
  (LABEL_TAC "nclo") THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a))) la`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[submodule] THEN expla THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(nm:B->E->E) a x` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module b (subgroup_generated vg la,
              (\a. (sm:A->C->C) ((iota:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (ng:E group,subgroup_generated vg la) (j:E->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_INTO_SUBGROUP THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  USE_THEN "jinj" (MP_TAC o GEN_REWRITE_RULE I [INJECTIVE_ON_LEFT_INVERSE])
  THEN DISCH_THEN(X_CHOOSE_THEN `ji:C->E` (LABEL_TAC "ji")) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`la:C->bool`; `IMAGE (j:E->C) bl`; `\y:C. (u:E->D) ((ji:C->E) y)`] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[subgroup_of];
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`ng:E group`; `nm:B->E->E`] THEN
    ASM_REWRITE_TAC[module_isomorphism; module_homomorphism;
                    GROUP_ISOMORPHISM];
    expla THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `s:L` THEN DISCH_TAC THEN X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(rhol:L->E->E) s x` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_REWRITE_TAC[] THEN expla THEN
    REWRITE_TAC[SUBSET; IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:E` THEN DISCH_TAC THEN X_GEN_TAC `y:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul vg ((j:E->C) x) (j y) = j(group_mul ng x y)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul ng (x:E) y IN group_carrier ng` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "ji" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:E) IN group_carrier ng`);
                  MATCH_MP th (ASSUME `(y:E) IN group_carrier ng`);
                  MATCH_MP th
                   (ASSUME `group_mul ng (x:E) y IN group_carrier ng`)]) THEN
    ASM_SIMP_TAC[];
    USE_THEN "uim" (SUBST1_TAC o SYM) THEN expla THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A. x IN s ==> (f:A->B) x = h x) ==> IMAGE f s = IMAGE h s`) THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    expla THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `d:B` THEN DISCH_TAC THEN X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(sm:A->C->C) ((iota:B->A) d) ((j:E->C) x) = j(nm d x)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(nm:B->E->E) d x IN group_carrier ng` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ji" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:E) IN group_carrier ng`);
                  MATCH_MP th
                   (ASSUME `(nm:B->E->E) d x IN group_carrier ng`)]) THEN
    ASM_SIMP_TAC[];
    expla THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `s:L` THEN DISCH_TAC THEN X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(act:L->C->C) s ((j:E->C) x) = j(rhol s x)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(rhol:L->E->E) s x IN group_carrier ng` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "ji" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:E) IN group_carrier ng`);
                  MATCH_MP th
                   (ASSUME `(rhol:L->E->E) s x IN group_carrier ng`)]) THEN
    ASM_SIMP_TAC[];
    expla THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:E` THEN DISCH_TAC THEN
    USE_THEN "ji" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:E) IN group_carrier ng`)]) THEN
    USE_THEN "uker" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:E) IN group_carrier ng`)]) THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `z:E`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`a:B`; `(j:E->C) z`] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      DISCH_THEN(X_CHOOSE_THEN `d:B` (X_CHOOSE_THEN `y:C`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:E` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`d:B`; `z:E`] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "jinj" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]]);;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The trace of the map x |-> ph(x) w, for a linear functional ph and a      *)
(* vector w of a module with a finite basis, is ph(w).                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_RANK_ONE_MAP = prove
 (`!(r:A ring) (M:B group#(A->B->B)) ph w b.
        module r M /\ FINITE b /\ module_basis r M b /\
        module_homomorphism r (M,ring_module r) ph /\
        w IN group_carrier(FST M)
        ==> module_homomorphism r (M,M) (\x. SND M (ph x) w) /\
            module_trace r M (\x. SND M (ph x) w) = ph w`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `vg:B group`; `sm:A->B->B`; `ph:B->A`; `w:B`;
    `b:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (ph:B->A) x IN ring_carrier r) /\
    (!x y. x IN group_carrier vg /\ y IN group_carrier vg
           ==> ph(group_mul vg x y) = ring_add r (ph x) (ph y)) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier vg
           ==> ph((sm:A->B->B) a x) = ring_mul r a (ph x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((vg:B group,sm:A->B->B),ring_module r)
                          (ph:B->A)` THEN
    REWRITE_TAC[ring_module; module_homomorphism; GROUP_HOMOMORPHISM;
                RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN b ==> (ph:B->A) y IN ring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FUNCTIONAL_SMUL THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(vg:B group,sm:A->B->B)`; `b:B->bool`; `w:B`]
    MODULE_BASIS_COORDINATES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> LABEL_TAC "wexp" (SYM th)))) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(vg:B group,sm:A->B->B)`; `\x:B. (sm:A->B->B) (ph x) w`;
    `b:B->bool`; `\(y:B) (z:B). ring_mul r ((c:B->A) z) ((ph:B->A) y)`]
   MODULE_TRACE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vg:B group`; `sm:A->B->B`; `vg:B group`; `sm:A->B->B`;
      `(sm:A->B->B) ((ph:B->A) y)`; `b:B->bool`; `c:B->A`]
     MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "wexp" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vg:B group`; `sm:A->B->B`; `ring_additive_group (r:A ring)`;
    `ring_mul (r:A ring)`; `ph:B->A`; `b:B->bool`; `c:B->A`]
   MODULE_HOMOMORPHISM_GROUP_SUM_SMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE]; ALL_TAC] THEN
  USE_THEN "wexp" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* A finite sum of integers of a ring is an integer of the ring, and         *)
(* finitely many fractions of integers have a common denominator.            *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_OF_INT_VALUES = prove
 (`!(r:A ring) (f:K->A) s.
        FINITE s /\ (!x. x IN s ==> ?m. f x = ring_of_int r m)
        ==> ?m. ring_sum r s f = ring_of_int r m`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES; NOT_IN_EMPTY] THEN
    EXISTS_TAC `&0:int` THEN REWRITE_TAC[RING_OF_INT_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:int`) ASSUME_TAC) THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  EXISTS_TAC `(m:int) + n` THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; RING_OF_INT; RING_OF_INT_ADD]);;

let RING_OF_INT_COMMON_DENOMINATOR = prove
 (`!(r:A ring) (f:K->A) s.
        FINITE s /\
        (!x. x IN s ==> f x IN ring_carrier r) /\
        (!x. x IN s
             ==> ?ia ib. ~(ib = &0) /\
                         ring_mul r (ring_of_int r ib) (f x) =
                         ring_of_int r ia)
        ==> ?ib. ~(ib = &0) /\
                 !x. x IN s
                     ==> ?ia. ring_mul r (ring_of_int r ib) (f x) =
                              ring_of_int r ia`,
  let lm1 = prove
   (`!(r:A ring) a c x y.
        a IN ring_carrier r /\ c IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ ring_mul r c x = y
        ==> ring_mul r (ring_mul r a c) x = ring_mul r a y`,
    RING_TAC)
  and lm2 = prove
   (`!(r:A ring) a c x y.
        a IN ring_carrier r /\ c IN ring_carrier r /\ x IN ring_carrier r /\
        y IN ring_carrier r /\ ring_mul r a x = y
        ==> ring_mul r (ring_mul r a c) x = ring_mul r c y`,
    RING_TAC) in
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY] THEN EXISTS_TAC `&1:int` THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "car")) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ia0:int` (X_CHOOSE_THEN `ib0:int` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ib:int` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "den"))) THEN
  EXISTS_TAC `(ib0:int) * ib` THEN ASM_REWRITE_TAC[INT_ENTIRE] THEN
  REWRITE_TAC[RING_OF_INT_MUL] THEN CONJ_TAC THENL
   [EXISTS_TAC `(ib:int) * ia0` THEN REWRITE_TAC[RING_OF_INT_MUL] THEN
    MATCH_MP_TAC lm2 THEN ASM_REWRITE_TAC[RING_OF_INT];
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    gl2ts_inst "den" [`y:K`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_TAC `ia:int`) THEN
    EXISTS_TAC `(ib0:int) * ia` THEN REWRITE_TAC[RING_OF_INT_MUL] THEN
    MATCH_MP_TAC lm1 THEN ASM_SIMP_TAC[RING_OF_INT]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice lemma. Let b be a principal ideal domain with a ring          *)
(* monomorphism iota into a field k, M a k-module with a finite basis bm,    *)
(* and la a b-submodule of M that lies in the b-span of a finite set b1      *)
(* independent over k with at most CARD bm elements, and that spans M over   *)
(* k. Then la has a finite b-basis, and every finite b-basis of la is a      *)
(* basis of M over k.                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_LATTICE_BASIS = prove
 (`!(b:B ring) (k:A ring) (iota:B->A) (M:C group#(A->C->C)) la b1 bm.
        PID b /\ field k /\ ring_monomorphism (b,k) iota /\ module k M /\
        FINITE bm /\ module_basis k M bm /\
        submodule b (restrict_scalars iota M) la /\
        FINITE b1 /\ CARD b1 <= CARD bm /\ module_independent k M b1 /\
        la SUBSET module_span b (restrict_scalars iota M) b1 /\
        module_span k M la = group_carrier(FST M)
        ==> (?bl. FINITE bl /\
                  module_basis b
                   (subgroup_generated (FST M) la,
                    SND(restrict_scalars iota M)) bl) /\
            (!bl. FINITE bl /\
                  module_basis b
                   (subgroup_generated (FST M) la,
                    SND(restrict_scalars iota M)) bl
                  ==> module_basis k M bl)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `k:A ring`; `iota:B->A`; `vg:C group`; `sm:A->C->C`;
    `la:C->bool`; `b1:C->bool`; `bm:C->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SUBGOAL_THEN `module b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. module_independent k (vg:C group,sm:A->C->C) s
        ==> module_independent b (vg,(\a. sm ((iota:B->A) a))) s`
  (LABEL_TAC "ind") THENL
   [GEN_TAC THEN REWRITE_TAC[module_independent] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kind")) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`t:C->bool`; `c:C->B`] THEN STRIP_TAC THEN
    REMOVE_THEN "kind"
     (MP_TAC o SPECL [`t:C->bool`; `\x:C. (iota:B->A) (c x)`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN t` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_independent b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a))) b1`
  ASSUME_TAC THENL
   [USE_THEN "ind" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`;
    `b1:C->bool`] PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `la:C->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:C->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!bl. module_basis b
          (subgroup_generated vg la,(\a. (sm:A->C->C) ((iota:B->A) a))) bl <=>
         bl SUBSET la /\
         module_independent b (vg,(\a. sm (iota a))) bl /\
         module_span b (vg,(\a. sm (iota a))) bl = la`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC MODULE_BASIS_SUBMODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `c0:C->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `bl:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(la:C->bool) SUBSET group_carrier vg` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`]
     SUBMODULE_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(bl:C->bool) SUBSET group_carrier vg` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`;
    `bl:C->bool`; `b1:C->bool`] PID_INDEPENDENT_CARD_LE_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `iota:B->A`; `(vg:C group,sm:A->C->C)`;
    `bl:C->bool`] MODULE_SPAN_RESTRICT_SCALARS_SUBSET) THEN
  ASM_REWRITE_TAC[RESTRICT_SCALARS_PAIR] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_span k (vg:C group,sm:A->C->C) bl = group_carrier vg`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC LAND_CONV [SYM th] THEN ASSUME_TAC th) o
      check (fun th -> is_eq(concl th) &&
                       rand(concl th) = `group_carrier(vg:C group)`)) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `bl:C->bool`]
    MODULE_SPANNING_CONTAINS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `bm:C->bool`;
                 `b':C->bool`] MODULE_BASIS_FINITE_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `b':C->bool = bl`
   (fun th -> SUBST1_TAC(SYM th) THEN FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`b':C->bool`; `bl:C->bool`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Functions on a finite G-set xs with a point x0. For h in G the operator   *)
(*   E_h(y)(x) = SUM y(g h x0) over the g with g x0 = x                      *)
(* is an endomorphism of the module of the functions on xs.                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_FUNCTIONS_HECKE_OPERATOR = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) x0 h.
        FINITE(group_carrier G) /\ group_action G xs a /\ x0 IN xs /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        h IN group_carrier G
        ==> group_module_homomorphism k G
              (product_module xs (\x:P. ring_module k),
               product_module xs (\x:P. ring_module k))
              (act,act)
              (\y. RESTRICTION xs
                    (\x. ring_sum k
                          {gx | gx IN group_carrier G /\ a gx x0 = x}
                          (\gx. y (a (group_mul G gx h) x0))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
     ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  SUBGOAL_THEN
   `!x:P. FINITE {gx:K | gx IN group_carrier G /\ (a:K->P->P) gx x0 = x}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!gx:K. gx IN group_carrier G ==> (a:K->P->P) (group_mul G gx h) x0 IN xs`
  (LABEL_TAC "pin") THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  ABBREV_TAC
   `ee = \y:P->A. RESTRICTION xs
                   (\x. ring_sum k
                         {gx:K | gx IN group_carrier G /\
                                 (a:K->P->P) gx x0 = x}
                         (\gx. y (a (group_mul G gx h) x0)))` THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
        ==> (ee:(P->A)->(P->A)) y IN
            group_carrier(FST(product_module xs (\x:P. ring_module k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN STRIP_TAC THEN
    EXPAND_TAC "ee" THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION; RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y y'. y IN group_carrier(FST(product_module xs (\x:P. ring_module k))) /\
           y' IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
           ==> (ee:(P->A)->(P->A))
                 (group_mul (FST(product_module xs (\x:P. ring_module k)))
                            y y') =
               group_mul (FST(product_module xs (\x:P. ring_module k)))
                         (ee y) (ee y')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS] THEN
    STRIP_TAC THEN EXPAND_TAC "ee" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {gx:K | gx IN group_carrier G /\ (a:K->P->P) gx x0 = x}
        (\gx. ring_add k ((y:P->A) (a (group_mul G gx h) x0))
                        (y' (a (group_mul G gx h) x0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `gg:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC RING_SUM_ADD THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `gg:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c y. c IN ring_carrier k /\
          y IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
          ==> (ee:(P->A)->(P->A))
                (SND(product_module xs (\x:P. ring_module k)) c y) =
              SND(product_module xs (\x:P. ring_module k)) c (ee y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS] THEN
    STRIP_TAC THEN EXPAND_TAC "ee" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {gx:K | gx IN group_carrier G /\ (a:K->P->P) gx x0 = x}
        (\gx. ring_mul k c ((y:P->A) (a (group_mul G gx h) x0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `gg:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `gg:K` THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier G /\
          y IN group_carrier(FST(product_module xs (\x:P. ring_module k)))
          ==> (ee:(P->A)->(P->A)) ((act:K->(P->A)->(P->A)) s y) =
              act s (ee y)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:K`; `y:P->A`] THEN
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_inv G (s:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    USE_THEN "actf" (fun th -> ASM_SIMP_TAC[th]) THEN
    EXPAND_TAC "ee" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:K->P->P) (group_inv G s) x IN xs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    SUBGOAL_THEN
     `{gx:K | gx IN group_carrier G /\
             (a:K->P->P) gx x0 = a (group_inv G s) x} =
      IMAGE (group_mul G (group_inv G s))
            {gx | gx IN group_carrier G /\ a gx x0 = x}`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `gg:K` THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `group_mul G (s:K) gg` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                     GROUP_MUL_LID] THEN
        ASM_SMT_TAC[GROUP_ACTION_RINV];
        DISCH_THEN(X_CHOOSE_THEN `g':K` STRIP_ASSUME_TAC) THEN
        ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `group_mul G (group_inv G (s:K))`;
      `\gx:K. (y:P->A) ((a:K->P->P) (group_mul G gx h) x0)`;
      `{gx:K | gx IN group_carrier G /\ (a:K->P->P) gx x0 = x}`]
     RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[GROUP_MUL_LCANCEL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `gg:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:K->P->P) (group_mul G gg h) x0 IN xs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A submodule wt of the functions on a finite transitive G-set that occurs  *)
(* once (every equivariant map of wt into all functions is a multiple of the *)
(* inclusion) and is not zero: the vectors of wt fixed by the stabilizer of  *)
(* x0 are the multiples of one vector v with v(x0) = 1, and such a vector y  *)
(* is y(x0) v. Proof: the operators E_h act on wt by scalars d_h, and for a  *)
(* fixed vector y the value of E_h(y) at x0 is |stabilizer| y(h x0).         *)
(* ------------------------------------------------------------------------- *)

let GROUP_ACTION_FUNCTIONS_ONCE_FIXED_LINE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P)
    (act:K->(P->A)->(P->A)) x0 wt.
        field k /\ ring_char k = 0 /\
        FINITE(group_carrier G) /\ FINITE xs /\
        group_action G xs a /\ x0 IN xs /\
        (!x. x IN xs ==> ?gx. gx IN group_carrier G /\ a gx x0 = x) /\
        (!gm f. gm IN group_carrier G
                ==> act gm f =
                    RESTRICTION xs (\x. f (a (group_inv G gm) x))) /\
        group_submodule k G (product_module xs (\x:P. ring_module k))
                        act wt /\
        (!e. group_module_homomorphism k G
              ((subgroup_generated
                 (FST(product_module xs (\x:P. ring_module k))) wt,
                SND(product_module xs (\x:P. ring_module k))),
               product_module xs (\x:P. ring_module k))
              (act,act) e
             ==> ?d. d IN ring_carrier k /\
                     !y. y IN wt
                         ==> e y = SND(product_module xs
                                        (\x:P. ring_module k)) d y) /\
        (?y. y IN wt /\
             ~(y = group_id(FST(product_module xs (\x:P. ring_module k)))))
        ==> ?v. v IN wt /\
                (!h. h IN group_stabilizer G a x0 ==> act h v = v) /\
                v x0 = ring_1 k /\
                (!y. y IN wt /\
                     (!h. h IN group_stabilizer G a x0 ==> act h y = y)
                     ==> y = SND(product_module xs (\x:P. ring_module k))
                                (y x0) v)`,
  let lcan = prove
   (`!(k:A ring) n d u w t.
        field k /\ n IN ring_carrier k /\ d IN ring_carrier k /\
        u IN ring_carrier k /\ w IN ring_carrier k /\ t IN ring_carrier k /\
        ~(n = ring_0 k) /\ ring_mul k n u = ring_mul k d t /\
        ring_mul k n w = ring_mul k d (ring_1 k)
        ==> u = ring_mul k t w`,
    FIELD_TAC)
  and lnz = prove
   (`!(k:A ring) n u.
        field k /\ n IN ring_carrier k /\ u IN ring_carrier k /\
        ~(n = ring_0 k) /\ ~(u = ring_0 k)
        ==> ~(ring_mul k n u = ring_0 k)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "trans") (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "once")
     (X_CHOOSE_THEN `y1:P->A` STRIP_ASSUME_TAC))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  ABBREV_TAC `st = group_stabilizer G (a:K->P->P) x0` THEN
  SUBGOAL_THEN `(st:K->bool) subgroup_of G` ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN MATCH_MP_TAC SUBGROUP_OF_GROUP_STABILIZER THEN
    EXISTS_TAC `xs:P->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(st:K->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN ASM_SIMP_TAC[FINITE_GROUP_STABILIZER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!h:K. h IN st ==> h IN group_carrier G) /\
    (!h:K. h IN st ==> (a:K->P->P) h x0 = x0) /\
    (!h:K. h IN group_carrier G /\ (a:K->P->P) h x0 = x0 ==> h IN st)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k (CARD(st:K->bool)):A = ring_0 k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id G:K` THEN ASM_SMT_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\x:P. ring_module (k:A ring)))
                 (act:K->(P->A)->(P->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
    EXISTS_TAC `a:K->P->P` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_submodule]) THEN
  REWRITE_TAC[SUBMODULE_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wsm")) (LABEL_TAC "wact")) THEN
  SUBGOAL_THEN
   `!y:P->A. y IN wt
             ==> EXTENSIONAL xs y /\ (!x. x IN xs ==> y x IN ring_carrier k)`
  (LABEL_TAC "wsub") THENL
   [REWRITE_TAC[GSYM PERMUTATION_MODULE_CARRIER] THEN
    ASM_SMT_TAC[subgroup_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier G
        ==> ?d:A. d IN ring_carrier k /\
                  !y. y IN wt /\
                      (!s. s IN st ==> (act:K->(P->A)->(P->A)) s y = y)
                      ==> ring_mul k (ring_of_num k (CARD(st:K->bool)))
                                     (y ((a:K->P->P) h x0)) =
                          ring_mul k d (y x0)`
  (LABEL_TAC "hecke") THENL
   [X_GEN_TAC `h:K` THEN DISCH_TAC THEN
    USE_THEN "once" (MP_TAC o SPEC
     `\y:P->A. RESTRICTION xs
        (\x. ring_sum k
              {gx:K | gx IN group_carrier G /\ (a:K->P->P) gx x0 = x}
              (\gx. y (a (group_mul G gx h) x0)))`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
      MATCH_MP_TAC GROUP_ACTION_FUNCTIONS_HECKE_OPERATOR THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dy")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:P->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yfix")) THEN
    gl2ts_inst "wsub" [`y:P->A`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    gl2ts_inst "dy" [`y:P->A`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(MP_TAC o C AP_THM `x0:P`) THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `{gx:K | gx IN group_carrier G /\ (a:K->P->P) gx x0 = x0} = st`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:K->P->P) h x0 IN xs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (st:K->bool) (\gx. (y:P->A) ((a:K->P->P) h x0))` THEN
    CONJ_TAC THENL
     [ALL_TAC; MATCH_MP_TAC RING_SUM_CONST THEN ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `gg:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(gg:K) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:K->P->P) gg (a h x0) IN xs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(a:K->P->P) (group_mul G gg h) x0 = a gg (a h x0)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(a:K->P->P) (group_inv G gg) (a gg (a h x0)) = a h x0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    gl2ts_inst "yfix" [`gg:K`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(MP_TAC o C AP_THM `(a:K->P->P) gg (a h x0)`) THEN
    USE_THEN "actf" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(gg:K) IN group_carrier G`)]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v0:P->A. v0 IN wt /\
              (!s. s IN st ==> (act:K->(P->A)->(P->A)) s v0 = v0) /\
              ~(v0 x0 = ring_0 k)`
  (X_CHOOSE_THEN `v0:P->A` STRIP_ASSUME_TAC) THENL
   [gl2ts_inst "wsub" [`y1:P->A`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `?x1:P. x1 IN xs /\ ~((y1:P->A) x1 = ring_0 k)`
    (X_CHOOSE_THEN `x1:P` STRIP_ASSUME_TAC) THENL
     [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
      UNDISCH_TAC
       `~(y1 = group_id(FST(product_module xs
                              (\x:P. ring_module (k:A ring)))))` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`]
        PERMUTATION_MODULE_EQ) THEN
      REWRITE_TAC[GROUP_ID] THEN
      REWRITE_TAC[PERMUTATION_MODULE_CARRIER;
                  PERMUTATION_MODULE_OPERATIONS] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    gl2ts_inst "trans" [`x1:P`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(act:K->(P->A)->(P->A)) (group_inv G g1) y1 IN wt /\
      ~(act (group_inv G g1) y1 x0 = ring_0 k)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "wact" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV];
        ASM_SIMP_TAC[GROUP_INV; RESTRICTION; GROUP_INV_INV]];
      ALL_TAC] THEN
    SPEC_TAC(`(act:K->(P->A)->(P->A)) (group_inv G g1) y1`,`y2:P->A`) THEN
    GEN_TAC THEN STRIP_TAC THEN
    gl2ts_inst "wsub" [`y2:P->A`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(y2:P->A) IN
      group_carrier(FST(product_module xs (\x:P. ring_module (k:A ring))))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[PERMUTATION_MODULE_CARRIER]; ALL_TAC] THEN
    EXISTS_TAC
     `group_sum (FST(product_module xs (\x:P. ring_module (k:A ring)))) st
                (\s:K. (act:K->(P->A)->(P->A)) s y2)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `s:K` THEN STRIP_TAC THEN
      USE_THEN "wact" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC GROUP_MODULE_SUBGROUP_SUM_FIXED THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `G:K group`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `G:K group`; `xs:P->bool`; `a:K->P->P`;
        `act:K->(P->A)->(P->A)`; `st:K->bool`; `y2:P->A`; `x0:P`]
       PERMUTATION_NORM_APPLY) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET]; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `ring_sum k st (\s:K. (y2:P->A) ((a:K->P->P) (group_inv G s) x0)) =
        ring_mul k (ring_of_num k (CARD st)) (y2 x0)`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS `ring_sum k (st:K->bool) (\s. (y2:P->A) x0)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:K` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN AP_TERM_TAC THEN
          ASM_SMT_TAC[IN_SUBGROUP_INV];
          MATCH_MP_TAC RING_SUM_CONST THEN ASM_SIMP_TAC[]];
        MATCH_MP_TAC lnz THEN ASM_SIMP_TAC[RING_OF_NUM]]];
    ALL_TAC] THEN
  gl2ts_inst "wsub" [`v0:P->A`] (ASM_REWRITE_TAC[]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_inv k ((v0:P->A) x0) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k G (product_module xs (\x:P. ring_module (k:A ring)))
                 (act:K->(P->A)->(P->A))`)) THEN
  DISCH_THEN(LABEL_TAC "asmul" o el 7 o CONJUNCTS) THEN
  SUBGOAL_THEN
   `SND(product_module xs (\x:P. ring_module (k:A ring)))
       (ring_inv k ((v0:P->A) x0)) v0 IN wt /\
    (!s. s IN st
         ==> (act:K->(P->A)->(P->A)) s
               (SND(product_module xs (\x:P. ring_module k))
                   (ring_inv k (v0 x0)) v0) =
             SND(product_module xs (\x:P. ring_module k))
                (ring_inv k (v0 x0)) v0) /\
    SND(product_module xs (\x:P. ring_module k))
       (ring_inv k (v0 x0)) v0 x0 = ring_1 k`
  MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "wsm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:K` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(act:K->(P->A)->(P->A)) s
          (SND(product_module xs (\x:P. ring_module (k:A ring)))
              (ring_inv k ((v0:P->A) x0)) v0) =
        SND(product_module xs (\x:P. ring_module k))
           (ring_inv k (v0 x0)) (act s v0)`
      SUBST1_TAC THENL
       [USE_THEN "asmul" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[PERMUTATION_MODULE_CARRIER];
        ASM_SIMP_TAC[]];
      REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS] THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL_LINV; FIELD_UNIT]];
    ALL_TAC] THEN
  SPEC_TAC(`SND(product_module xs (\x:P. ring_module (k:A ring)))
               (ring_inv k ((v0:P->A) x0)) v0`,`v:P->A`) THEN
  X_GEN_TAC `v:P->A` THEN STRIP_TAC THEN
  EXISTS_TAC `v:P->A` THEN ASM_REWRITE_TAC[] THEN
  gl2ts_inst "wsub" [`v:P->A`] (ASM_REWRITE_TAC[]) THEN
  STRIP_TAC THEN X_GEN_TAC `y:P->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yfix")) THEN
  gl2ts_inst "wsub" [`y:P->A`] (ASM_REWRITE_TAC[]) THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `k:A ring`] PERMUTATION_MODULE_EQ) THEN
  REWRITE_TAC[PERMUTATION_MODULE_CARRIER; PERMUTATION_MODULE_OPERATIONS] THEN
  ASM_REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; RING_MUL] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  gl2ts_inst "trans" [`x:P`] (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:K` (CONJUNCTS_THEN2 ASSUME_TAC
   (SUBST_ALL_TAC o SYM))) THEN
  gl2ts_inst "hecke" [`h:K`] (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> MP_TAC(SPEC `v:P->A` th) THEN MP_TAC(SPEC `y:P->A` th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC lcan THEN
  MAP_EVERY EXISTS_TAC [`ring_of_num k (CARD(st:K->bool)):A`; `d:A`] THEN
  ASM_SIMP_TAC[RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* A module homomorphism applied to a finite combination of a family.        *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_GROUP_SUM_FAMILY = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f (s:K->bool) c w.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        FINITE s /\
        (!i. i IN s
             ==> c i IN ring_carrier r /\ w i IN group_carrier(FST M))
        ==> f(group_sum (FST M) s (\i. SND M (c i) (w i))) =
            group_sum (FST N) s (\i. SND N (c i) (f (w i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `vg:B group`; `sm:A->B->B`; `wg:C group`; `wm:A->C->C`;
    `f:B->C`; `s:K->bool`; `c:K->A`; `w:K->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_homomorphism]) THEN
  MP_TAC(ISPECL
   [`vg:B group`; `wg:C group`; `f:B->C`; `s:K->bool`;
    `\i:K. (sm:A->B->B) (c i) (w i)`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; MODULE_SMUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Modules of GL2 of a finite field without vector fixed by the unipotent    *)
(* matrices u_t = (1 t; 0 1): the sum of the translates u_t x is zero.       *)
(* ========================================================================= *)

let GL2_NO_UNIPOTENT_FIXED_SUM = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act x.
        field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                      y)
             ==> y = group_id(FST M)) /\
        x IN group_carrier(FST M)
        ==> group_sum (FST M) (ring_carrier f)
              (\t. act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x) =
            group_id(FST M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nofix")
     ASSUME_TAC)))) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (LABEL_TAC "aadd") (K ALL_TAC)))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "uin") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]; ALL_TAC] THEN
  REMOVE_THEN "nofix" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_SUM] THEN
  X_GEN_TAC `s:D` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`FST(M:C group#(A->C->C))`; `FST(M:C group#(A->C->C))`;
    `(act:D^2^2->C->C) (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))`;
    `ring_carrier(f:D ring)`;
    `\t. (act:D^2^2->C->C)
           (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (f:D ring)`; `FST(M:C group#(A->C->C))`;
    `\t. (act:D^2^2->C->C)
           (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) x`; `s:D`]
   GROUP_SUM_TRANSLATE) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 f) (ring_add f t s) (ring_0 f) (ring_1 f):D^2^2 =
    group_mul (general_linear_group f)
      (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))
      (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_MUL_LID];
    CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Spherical pairs: a vector v fixed by the diagonal matrices and a linear   *)
(* functional lam invariant under them with lam(v) = 1, in a module without  *)
(* vector fixed by the unipotent matrices.                                   *)
(* ========================================================================= *)

(* lam(u_s v) = -1/(q - 1) for s <> 0.                                       *)
let GL2_SPHERICAL_UNIPOTENT_VALUE = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v lam.
        field k /\ field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                      y)
             ==> y = group_id(FST M)) /\
        v IN group_carrier(FST M) /\
        (!a d. ring_unit f a /\ ring_unit f d
               ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) v = v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit f a /\ ring_unit f d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 f) (ring_0 f) d) y) =
                     lam y)
        ==> !s. s IN ring_carrier f /\ ~(s = ring_0 f)
                ==> ring_mul k (ring_of_num k (CARD(ring_carrier f) - 1))
                      (lam(act (ring_mat2 (ring_1 f) s (ring_0 f)
                                          (ring_1 f)) v)) =
                    ring_neg k (ring_1 k)`,
  let lar = prove
   (`!(k:A ring) n c.
        n IN ring_carrier k /\ c IN ring_carrier k /\
        ring_add k (ring_mul k (ring_add k n (ring_1 k)) c)
                   (ring_sub k (ring_1 k) c) = ring_0 k
        ==> ring_mul k n c = ring_neg k (ring_1 k)`,
    RING_TAC)
  and lsp = prove
   (`!(k:A ring) c.
        c IN ring_carrier k
        ==> ring_add k c (ring_sub k (ring_1 k) c) = ring_1 k /\
            ring_add k c (ring_0 k) = c`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN RING_TAC)
  and lmat = prove
   (`!(f:D ring) a t.
        a IN ring_carrier f /\ t IN ring_carrier f
        ==> ring_matrix_mul f
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) =
            ring_matrix_mul f
              (ring_mat2 (ring_1 f) (ring_mul f a t) (ring_0 f) (ring_1 f))
              (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))`,
    REPEAT STRIP_TAC THEN RING_MAT2_EQ_TAC)
  and ldiv = prove
   (`!(f:D ring) s t.
        field f /\ s IN ring_carrier f /\ t IN ring_carrier f /\
        ~(t = ring_0 f)
        ==> ring_mul f (ring_div f s t) t = s`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "vfix") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "laminv")))))))))) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP_GEN) THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(M:C group#(A->C->C)),ring_additive_group k)
                       (lam:C->A)`
  (LABEL_TAC "lgh") THENL
   [UNDISCH_TAC
     `module_homomorphism k (M:C group#(A->C->C),ring_module k)
                          (lam:C->A)` THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN; ring_module; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M:C group#(A->C->C)))
         ==> (lam:C->A) x IN ring_carrier k) /\
    lam(group_id(FST M)) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "lgh" MP_TAC THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "uin") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f)
      (\t. (lam:C->A)
             ((act:D^2^2->C->C)
                (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)) =
    ring_0 k`
  (LABEL_TAC "sum0") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
      `v:C`] GL2_NO_UNIPOTENT_FIXED_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `lam:C->A`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`FST(M:C group#(A->C->C))`; `ring_additive_group (k:A ring)`;
      `lam:C->A`; `ring_carrier(f:D ring)`;
      `\t. (act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF];
    ALL_TAC] THEN
  X_GEN_TAC `s:D` THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = (lam:C->A)
          ((act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)) v)` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> (lam:C->A)
              ((act:D^2^2->C->C)
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v) =
            ring_add k c
             (if t = ring_0 f then ring_sub k (ring_1 k) c else ring_0 k)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `t:D` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[lsp] THENL
     [SUBGOAL_THEN
       `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f):D^2^2 =
        group_id(general_linear_group f)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_div f s t IN ring_carrier f /\
      ring_unit f (ring_div f (s:D) t) /\
      ring_mul f (ring_div f s t) t = s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_DIV; FIELD_DIV_EQ_0; ldiv]; ALL_TAC] THEN
    ABBREV_TAC `av = ring_div f (s:D) t` THEN
    SUBGOAL_THEN
     `ring_mat2 av (ring_0 f) (ring_0 f) (ring_1 f) IN
      group_carrier(general_linear_group (f:D ring))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(lam:C->A)
        ((act:D^2^2->C->C) (ring_mat2 av (ring_0 f) (ring_0 f) (ring_1 f))
           (act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "laminv" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_UNIT_1];
      ALL_TAC] THEN
    EXPAND_TAC "c" THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `(act:D^2^2->C->C)
        (group_mul (general_linear_group f)
          (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))
          (ring_mat2 av (ring_0 f) (ring_0 f) (ring_1 f))) v` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul (general_linear_group f)
          (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))
          (ring_mat2 av (ring_0 f) (ring_0 f) (ring_1 f)):D^2^2 =
        group_mul (general_linear_group f)
          (ring_mat2 av (ring_0 f) (ring_0 f) (ring_1 f))
          (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))`
      SUBST1_TAC THENL
       [REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
        MP_TAC(ISPECL [`f:D ring`; `av:D`; `t:D`] lmat) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      TRANS_TAC EQ_TRANS
       `(act:D^2^2->C->C) (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))
          (act (ring_mat2 av (ring_0 f) (ring_0 f) (ring_1 f)) v)` THEN
      CONJ_TAC THENL
       [USE_THEN "amul" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        AP_TERM_TAC THEN USE_THEN "vfix" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_UNIT_1]]];
    ALL_TAC] THEN
  USE_THEN "sum0" MP_TAC THEN
  SUBGOAL_THEN
   `ring_sum k (ring_carrier f)
      (\t. (lam:C->A)
             ((act:D^2^2->C->C)
                (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)) =
    ring_add k
      (ring_mul k (ring_of_num k (CARD(ring_carrier (f:D ring)))) c)
      (ring_sub k (ring_1 k) c)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k (ring_carrier f)
        (\t:D. ring_add k c
                (if t = ring_0 f then ring_sub k (ring_1 k) (c:A)
                 else ring_0 k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `\t:D. (c:A)`;
      `\t:D. if t = ring_0 f then ring_sub k (ring_1 k) (c:A)
             else ring_0 k`;
      `ring_carrier(f:D ring)`] RING_SUM_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_0];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_SUM_CONST; RING_SUM_DELTA; RING_0; RING_SUB; RING_1];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC lar THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
  SUBGOAL_THEN
   `ring_add k (ring_of_num k (CARD(ring_carrier (f:D ring)) - 1))
               (ring_1 k):A =
    ring_of_num k (CARD(ring_carrier f))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN MP_TAC(ISPEC `f:D ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The coefficients of a combination y of the vectors u_t v, t <> 0:         *)
(* q c_s = (q - 1) (lam(u_(-s) y) - lam(y)).                                 *)
let GL2_SPHERICAL_COORDINATES = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v lam c.
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                      y)
             ==> y = group_id(FST M)) /\
        v IN group_carrier(FST M) /\
        (!a d. ring_unit f a /\ ring_unit f d
               ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) v = v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit f a /\ ring_unit f d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 f) (ring_0 f) d) y) =
                     lam y) /\
        (!t. t IN ring_carrier f ==> c t IN ring_carrier k)
        ==> !s. s IN ring_carrier f /\ ~(s = ring_0 f)
                ==> ring_mul k (ring_of_num k (CARD(ring_carrier f))) (c s) =
                    ring_mul k (ring_of_num k (CARD(ring_carrier f) - 1))
                     (ring_sub k
                       (lam(act (ring_mat2 (ring_1 f) (ring_neg f s)
                                           (ring_0 f) (ring_1 f))
                             (group_sum (FST M)
                               (ring_carrier f DELETE ring_0 f)
                               (\t. SND M (c t)
                                     (act (ring_mat2 (ring_1 f) t (ring_0 f)
                                                     (ring_1 f)) v)))))
                       (lam(group_sum (FST M)
                             (ring_carrier f DELETE ring_0 f)
                             (\t. SND M (c t)
                                   (act (ring_mat2 (ring_1 f) t (ring_0 f)
                                                   (ring_1 f)) v)))))`,
  let lr1 = prove
   (`!(k:A ring) x y.
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ring_sub k (ring_mul k x (ring_1 k)) (ring_mul k x y) =
            ring_mul k x (ring_sub k (ring_1 k) y)`,
    RING_TAC)
  and lr2 = prove
   (`!(k:A ring) n x y.
        n IN ring_carrier k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_mul k n y = ring_neg k (ring_1 k)
        ==> ring_mul k (ring_add k n (ring_1 k)) x =
            ring_mul k n (ring_mul k x (ring_sub k (ring_1 k) y))`,
    RING_TAC)
  and lcan2 = prove
   (`!(k:A ring) n x y z.
        field k /\ n IN ring_carrier k /\ x IN ring_carrier k /\
        y IN ring_carrier k /\ z IN ring_carrier k /\ ~(n = ring_0 k) /\
        ring_mul k n x = z /\ ring_mul k n y = z
        ==> x = y`,
    FIELD_TAC)
  and lne = prove
   (`!(f:D ring) s t.
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_add f t (ring_neg f s) = ring_0 f
        ==> t = s`,
    RING_TAC) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nofix" o EQT_INTRO)
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vfix")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "laminv") (LABEL_TAC "cin")))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `M:C group#(A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`] GL2_SPHERICAL_UNIPOTENT_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "val")] THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (M:C group#(A->C->C))
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
     (K ALL_TAC))))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:C group#(A->C->C)))
        ==> (lam:C->A) x IN ring_carrier k`
  (LABEL_TAC "lcar") THENL
   [UNDISCH_TAC
     `module_homomorphism k (M:C group#(A->C->C),ring_module k)
                          (lam:C->A)` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ring_module; FST; SND;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "uin") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> (act:D^2^2->C->C)
              (ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f)) v IN
            group_carrier(FST(M:C group#(A->C->C)))`
  (LABEL_TAC "wm") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> (lam:C->A)
              ((act:D^2^2->C->C)
                 (ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f)) v) IN
            ring_carrier k`
  (LABEL_TAC "lamu") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `dz = ring_carrier f DELETE ring_0 (f:D ring)` THEN
  SUBGOAL_THEN
   `FINITE(dz:D->bool) /\ (!t. t IN dz ==> t IN ring_carrier f) /\
    (!t. t IN dz ==> ~(t = ring_0 (f:D ring)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dz" THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN dz ==> (c:D->A) t IN ring_carrier k`
  (LABEL_TAC "cz") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num k (CARD(ring_carrier (f:D ring)) - 1):A = ring_0 k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC `f:D ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `y = group_sum (FST(M:C group#(A->C->C))) dz
          (\t. SND M ((c:D->A) t)
                ((act:D^2^2->C->C)
                   (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v))` THEN
  SUBGOAL_THEN
   `(lam:C->A) y =
    ring_sum k dz
     (\t:D. ring_mul k (c t)
             (lam ((act:D^2^2->C->C)
                     (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:C group#(A->C->C)`; `ring_module (k:A ring)`;
      `lam:C->A`; `dz:D->bool`; `c:D->A`;
      `\t. (act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v`]
     MODULE_HOMOMORPHISM_GROUP_SUM_FAMILY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_RING_MODULE]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_module; FST; SND] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  X_GEN_TAC `s:D` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f) IN
    group_carrier(general_linear_group (f:D ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k (M:C group#(A->C->C),M)
     ((act:D^2^2->C->C)
        (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:C->A)
      ((act:D^2^2->C->C)
         (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f)) y) =
    ring_sum k dz
     (\t:D. ring_mul k (c t)
             (lam (act (ring_mat2 (ring_1 f) (ring_add f t (ring_neg f s))
                                  (ring_0 f) (ring_1 f)) v)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:C group#(A->C->C)`; `M:C group#(A->C->C)`;
      `(act:D^2^2->C->C)
         (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))`;
      `dz:D->bool`; `c:D->A`;
      `\t. (act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v`]
     MODULE_HOMOMORPHISM_GROUP_SUM_FAMILY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:C group#(A->C->C)`; `ring_module (k:A ring)`;
      `lam:C->A`; `dz:D->bool`; `c:D->A`;
      `\t. (act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))
             (act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)`]
     MODULE_HOMOMORPHISM_GROUP_SUM_FAMILY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_RING_MODULE]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ring_module; FST; SND] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 f) (ring_add f t (ring_neg f s)) (ring_0 f)
                (ring_1 f):D^2^2 =
      group_mul (general_linear_group f)
        (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))
        (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))`
    SUBST1_TAC THENL
     [REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_NEG;
                   RING_MUL_LID];
      CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\t:D. ring_mul k (c t)
            ((lam:C->A)
               ((act:D^2^2->C->C)
                  (ring_mat2 (ring_1 f) (ring_add f t (ring_neg f s))
                             (ring_0 f) (ring_1 f)) v))`;
    `\t:D. ring_mul k (c t)
            ((lam:C->A)
               ((act:D^2^2->C->C)
                  (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v))`;
    `dz:D->bool`] RING_SUM_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_ADD; RING_NEG];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_sum k dz
     (\x:D. ring_sub k
             (ring_mul k (c x)
               ((lam:C->A)
                  ((act:D^2^2->C->C)
                     (ring_mat2 (ring_1 f) (ring_add f x (ring_neg f s))
                                (ring_0 f) (ring_1 f)) v)))
             (ring_mul k (c x)
               (lam (act (ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f))
                         v)))) =
    ring_sum k dz
     (\x:D. if x = s
            then ring_mul k (c s)
                  (ring_sub k (ring_1 k)
                    (lam (act (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))
                              v)))
            else ring_0 k)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `ring_add f s (ring_neg f s) = ring_0 (f:D ring)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[RING_ADD_RNEG]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(act:D^2^2->C->C)
          (ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f)) v = v`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_mat2 (ring_1 f) (ring_0 f) (ring_0 f) (ring_1 f):D^2^2 =
          group_id(general_linear_group f)`
        SUBST1_TAC THENL
         [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2];
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC lr1 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_add f t (ring_neg f s) = ring_0 (f:D ring))`
    ASSUME_TAC THENL [ASM_MESON_TAC[lne]; ALL_TAC] THEN
    gl2ts_inst "val" [`ring_add f t (ring_neg f s):D`; `t:D`]
     (ASM_SIMP_TAC[RING_ADD; RING_NEG]) THEN
    REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_of_num k (CARD(ring_carrier (f:D ring)) - 1):A`;
      `(lam:C->A)
         ((act:D^2^2->C->C)
            (ring_mat2 (ring_1 f) (ring_add f t (ring_neg f s))
                       (ring_0 f) (ring_1 f)) v)`;
      `(lam:C->A)
         ((act:D^2^2->C->C)
            (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)`;
      `ring_neg k (ring_1 k):A`] lcan2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM; RING_NEG; RING_1; RING_ADD];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:D) IN dz` ASSUME_TAC THENL
   [EXPAND_TAC "dz" THEN ASM_REWRITE_TAC[IN_DELETE]; ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DELTA] THEN
  SUBGOAL_THEN
   `ring_mul k (c (s:D))
      (ring_sub k (ring_1 k)
        ((lam:C->A)
           ((act:D^2^2->C->C)
              (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)) v))) IN
    ring_carrier k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_of_num k (CARD(ring_carrier (f:D ring))):A =
    ring_add k (ring_of_num k (CARD(ring_carrier f) - 1)) (ring_1 k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN MP_TAC(ISPEC `f:D ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC lr2 THEN ASM_SIMP_TAC[RING_OF_NUM]);;

(* The vectors u_t v, t <> 0, are distinct, and they are a basis when the    *)
(* module has dimension q - 1.                                               *)
let GL2_SPHERICAL_BASIS = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v lam bs.
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                      y)
             ==> y = group_id(FST M)) /\
        v IN group_carrier(FST M) /\
        (!a d. ring_unit f a /\ ring_unit f d
               ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) v = v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit f a /\ ring_unit f d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 f) (ring_0 f) d) y) =
                     lam y) /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f)
        ==> (!s t. s IN ring_carrier f /\ t IN ring_carrier f /\
                   act (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)) v =
                   act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v
                   ==> s = t) /\
            module_basis k M
             (IMAGE (\t. act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)
                    (ring_carrier f DELETE ring_0 f))`,
  let lne = prove
   (`!(f:D ring) s t.
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ring_add f t (ring_neg f s) = ring_0 f
        ==> t = s`,
    RING_TAC)
  and lq = prove
   (`!(k:A ring) n.
        n IN ring_carrier k /\
        ring_mul k n (ring_1 k) = ring_neg k (ring_1 k)
        ==> ring_add k n (ring_1 k) = ring_0 k`,
    RING_TAC)
  and lz = prove
   (`!(k:A ring) n x.
        field k /\ n IN ring_carrier k /\ x IN ring_carrier k /\
        ~(n = ring_0 k) /\ ring_mul k n x = ring_0 k
        ==> x = ring_0 k`,
    FIELD_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`; `bs:C->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`] GL2_SPHERICAL_UNIPOTENT_VALUE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(LABEL_TAC "val") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`] GL2_SPHERICAL_COORDINATES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(LABEL_TAC "coord") THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "azero") (K ALL_TAC)))))))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (lam:C->A) x IN ring_carrier k) /\
    lam(group_id vg) = ring_0 k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (lam:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module; group_homomorphism;
                SUBSET; FORALL_IN_IMAGE; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "uin") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> (act:D^2^2->C->C)
              (ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f)) v IN
            group_carrier vg`
  (LABEL_TAC "wm") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_add k (ring_of_num k (CARD(ring_carrier (f:D ring)) - 1))
                 (ring_1 k):A = ring_0 k) /\
    ~(ring_of_num k (CARD(ring_carrier (f:D ring))):A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
    UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC `f:D ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t. s IN ring_carrier f /\ t IN ring_carrier f /\
          (act:D^2^2->C->C)
            (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)) v =
          act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v
          ==> s = t`
  (LABEL_TAC "inj") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "est"))) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(ring_add f t (ring_neg f s) = ring_0 (f:D ring))`
    ASSUME_TAC THENL [ASM_SMT_TAC[lne]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f) IN
      group_carrier(general_linear_group (f:D ring))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:D^2^2->C->C)
        (ring_mat2 (ring_1 f) (ring_add f t (ring_neg f s)) (ring_0 f)
                   (ring_1 f)) v = v`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(act:D^2^2->C->C)
          (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))
          (act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_mat2 (ring_1 f) (ring_add f t (ring_neg f s)) (ring_0 f)
                    (ring_1 f):D^2^2 =
          group_mul (general_linear_group f)
            (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))
            (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))`
        SUBST1_TAC THENL
         [REWRITE_TAC[CONJUNCT2 GENERAL_LINEAR_GROUP] THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_NEG;
                       RING_MUL_LID];
          USE_THEN "amul" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
        USE_THEN "est" (SUBST1_TAC o SYM) THEN
        TRANS_TAC EQ_TRANS
         `(act:D^2^2->C->C)
            (group_mul (general_linear_group f)
              (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f))) v` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
          ASM_SIMP_TAC[];
          SUBGOAL_THEN
           `group_mul (general_linear_group f)
              (ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f))
              (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)):D^2^2 =
            group_id(general_linear_group f)`
          SUBST1_TAC THENL
           [REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2] THEN
            ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2_AFFINE; RING_1; RING_NEG;
                         RING_MUL_LID; RING_ADD_RNEG];
            ASM_SIMP_TAC[]]]];
      ALL_TAC] THEN
    gl2ts_inst "val" [`ring_add f t (ring_neg f s):D`]
    (ASM_SIMP_TAC[RING_ADD; RING_NEG]) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `ring_of_num k (CARD(ring_carrier (f:D ring)) - 1):A`]
     lq) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `dz = ring_carrier f DELETE ring_0 (f:D ring)` THEN
  SUBGOAL_THEN
   `FINITE(dz:D->bool) /\ (!t. t IN dz ==> t IN ring_carrier f) /\
    (!t. t IN dz ==> ~(t = ring_0 (f:D ring))) /\
    CARD(dz:D->bool) = CARD(ring_carrier (f:D ring)) - 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dz" THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; CARD_DELETE; RING_0];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "inj" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_INDEPENDENT_CARD_EQ_DIMENSION THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_FINITE_BASIS] THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC MODULE_INDEPENDENT_IMAGE_INJECTIVE THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:D->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel")) THEN
    USE_THEN "coord" (MP_TAC o SPEC
     `\t:D. if t IN dz then (c:D->A) t else ring_0 k`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `t:D` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `group_sum vg dz
       (\t:D. (sm:A->C->C) (if t IN dz then c t else ring_0 k)
               ((act:D^2^2->C->C)
                  (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)) =
      group_id vg`
    SUBST1_TAC THENL
     [USE_THEN "rel" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "cs") THEN X_GEN_TAC `i:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:D^2^2->C->C)
        (ring_mat2 (ring_1 f) (ring_neg f i) (ring_0 f) (ring_1 f))
        (group_id vg) = group_id vg`
    ASSUME_TAC THENL
     [USE_THEN "azero" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
      ALL_TAC] THEN
    gl2ts_inst "cs" [`i:D`]
    (ASM_SIMP_TAC[RING_SUB_REFL; RING_0; RING_MUL_RZERO; RING_OF_NUM]) THEN
    DISCH_TAC THEN MATCH_MP_TAC lz THEN
    EXISTS_TAC `ring_of_num k (CARD(ring_carrier (f:D ring))):A` THEN
    ASM_SIMP_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `bs:C->bool`]
    MODULE_DIMENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`\t. (act:D^2^2->C->C)
           (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v`;
    `dz:D->bool`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The spherical function and the character: if the scalar matrices act      *)
(* trivially and the vectors fixed by the diagonal matrices are the line k v *)
(* then (q - 1) lam(h v) is the sum of the traces of h diag(a,1) over the    *)
(* units a. (The average of the diag(a,1) is y |-> lam(y) v, a map of rank   *)
(* one.)                                                                     *)
(* ------------------------------------------------------------------------- *)

let GL2_SPHERICAL_FUNCTION_TRACE = prove
 (`!(k:A ring) (f:D ring) (M:C group#(A->C->C)) act v lam bs h.
        field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        v IN group_carrier(FST M) /\
        (!x. x IN group_carrier(FST M) /\
             (!a d. ring_unit f a /\ ring_unit f d
                    ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) x = x)
             ==> ?c. c IN ring_carrier k /\ x = SND M c v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit f a /\ ring_unit f d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 f) (ring_0 f) d) y) =
                     lam y) /\
        h IN group_carrier(general_linear_group f)
        ==> ring_mul k (ring_of_num k (CARD {a | ring_unit f a}))
                       (lam (act h v)) =
            ring_sum k {a | ring_unit f a}
              (\a. module_trace k M
                     (act (group_mul (general_linear_group f) h
                             (ring_mat2 a (ring_0 f) (ring_0 f)
                                        (ring_1 f)))))`,
  let lz = prove
   (`!(f:D ring) a d.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        ~(d = ring_0 f)
        ==> ring_matrix_mul f (ring_mat2 d (ring_0 f) (ring_0 f) d)
              (ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f) (ring_1 f)) =
            ring_mat2 a (ring_0 f) (ring_0 f) d`,
    REPEAT STRIP_TAC THEN RING_MAT2_NORM_TAC THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN FIELD_TAC)
  and lu = prove
   (`!(f:D ring) a d.
        field f /\ ring_unit f a /\ ring_unit f d
        ==> ring_unit f (ring_div f a d) /\ a IN ring_carrier f /\
            d IN ring_carrier f /\ ~(d = ring_0 f)`,
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV; FIELD_DIV_EQ_0]) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `f:D ring`; `vg:C group`; `sm:A->C->C`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`; `bs:C->bool`; `h:D^2^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "centre")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "line")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "laminv") ASSUME_TAC))))))))))) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "asmul")))))))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_homomorphism (vg:C group,ring_additive_group k) (lam:C->A) /\
    (!x. x IN group_carrier vg ==> lam x IN ring_carrier k) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier vg
           ==> lam((sm:A->C->C) a x) = ring_mul k a (lam x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (lam:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `uu = {a:D | ring_unit f a}` THEN
  SUBGOAL_THEN
   `FINITE(uu:D->bool) /\ (!a:D. a IN uu <=> ring_unit f a) /\
    uu subgroup_of unit_group (f:D ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier (f:D ring)` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      REWRITE_TAC[GSYM(CONJUNCT1 UNIT_GROUP); CARRIER_SUBGROUP_OF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. ring_unit f a
        ==> ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "din") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`]
   GL2_DIAGONAL_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `nn = ring_of_num k (CARD(uu:D->bool)):A` THEN
  SUBGOAL_THEN `(nn:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier vg
        ==> group_sum vg uu
             (\a:D. (act:D^2^2->C->C)
                      (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y) =
            (sm:A->C->C) (ring_mul k nn ((lam:C->A) y)) v`
  (LABEL_TAC "avg") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!a. ring_unit f a
          ==> (act:D^2^2->C->C)
                (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
                (group_sum vg uu
                  (\a:D. act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))
                             y)) =
              group_sum vg uu
               (\a:D. act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y)`
    MP_TAC THENL
     [X_GEN_TAC `a:D` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `unit_group (f:D ring)`; `(vg:C group,sm:A->C->C)`;
        `\a:D. (act:D^2^2->C->C)
                 (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))`;
        `uu:D->bool`; `y:C`; `a:D`] GROUP_MODULE_SUBGROUP_SUM_FIXED) THEN
      REWRITE_TAC[FST] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`vg:C group`; `uu:D->bool`;
      `\a:D. (act:D^2^2->C->C)
               (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y`]
     GROUP_SUM) THEN
    MP_TAC(ISPECL
     [`vg:C group`; `ring_additive_group (k:A ring)`; `lam:C->A`;
      `uu:D->bool`;
      `\a:D. (act:D^2^2->C->C)
               (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    SPEC_TAC(`group_sum vg uu
               (\a:D. (act:D^2^2->C->C)
                        (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y)`,
             `py:C`) THEN
    X_GEN_TAC `py:C` THEN
    DISCH_THEN(LABEL_TAC "lpy") THEN DISCH_TAC THEN
    DISCH_THEN(LABEL_TAC "pfix") THEN
    SUBGOAL_THEN
     `!a d. ring_unit f a /\ ring_unit f d
            ==> (act:D^2^2->C->C)
                  (ring_mat2 a (ring_0 f) (ring_0 f) d) py = py`
    ASSUME_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:D`; `d:D`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:D ring`; `a:D`; `d:D`] lu) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`f:D ring`; `a:D`; `d:D`] lz) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))]
      THEN
      SUBGOAL_THEN
       `(act:D^2^2->C->C)
          (ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f)
                     (ring_1 (f:D ring))) py = py`
      ASSUME_TAC THENL
       [USE_THEN "pfix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "amul" (fun th ->
        MP_TAC(ISPECL
         [`ring_mat2 d (ring_0 f) (ring_0 f) d:D^2^2`;
          `ring_mat2 (ring_div f a d) (ring_0 f) (ring_0 f)
                     (ring_1 (f:D ring)):D^2^2`; `py:C`] th)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0;
                        GSYM RING_MATRIX_SCALAR_EQ_MAT2;
                        IN_GENERAL_LINEAR_GROUP_SCALAR];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "centre" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    gl2ts_inst "line" [`py:C`] (ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REMOVE_THEN "lpy" MP_TAC THEN
    SUBGOAL_THEN `(lam:C->A) ((sm:A->C->C) c v) = c` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_RID]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
    TRANS_TAC EQ_TRANS `ring_sum k (uu:D->bool) (\a. (lam:C->A) y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `a:D` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "laminv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_UNIT_1] THEN ASM_SMT_TAC[];
      EXPAND_TAC "nn" THEN MATCH_MP_TAC RING_SUM_CONST THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(act:D^2^2->C->C) h v IN group_carrier vg /\
    group_homomorphism (vg:C group,vg) (act h)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    gl2ts_inst "ahom" [`h:D^2^2`]
    (ASM_SIMP_TAC[module_homomorphism]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(sm:A->C->C) nn ((act:D^2^2->C->C) h v) IN group_carrier vg`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(vg:C group,sm:A->C->C)`; `lam:C->A`;
    `(sm:A->C->C) nn ((act:D^2^2->C->C) h v)`; `bs:C->bool`]
   MODULE_TRACE_RANK_ONE_MAP) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(lam:C->A) ((sm:A->C->C) nn ((act:D^2^2->C->C) h v)) =
    ring_mul k nn (lam (act h v))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(vg:C group,sm:A->C->C)`;
    `\a:D. (act:D^2^2->C->C)
             (group_mul (general_linear_group f) h
                (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)))`;
    `uu:D->bool`; `bs:C->bool`] MODULE_TRACE_GROUP_SUM) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:D` THEN DISCH_TAC THEN
    USE_THEN "ahom" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "din" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `(act:D^2^2->C->C) h
      (group_sum vg uu
        (\a:D. act (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`vg:C group`; `vg:C group`; `(act:D^2^2->C->C) h`; `uu:D->bool`;
      `\a:D. (act:D^2^2->C->C)
               (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f)) y`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `a:D` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "din" MATCH_MP_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "avg" (fun th -> ASM_SIMP_TAC[th]) THEN
  TRANS_TAC EQ_TRANS
   `(sm:A->C->C) (ring_mul k nn ((lam:C->A) y))
                 ((act:D^2^2->C->C) h v)` THEN
  CONJ_TAC THENL
   [USE_THEN "asmul" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul k nn ((lam:C->A) y) = ring_mul k (lam y) nn`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Scaling a basis of a vector space by a nonzero scalar gives a basis.      *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_SCALE = prove
 (`!k G (e:A->B->B) c bv.
        field k /\ module k (G,e) /\ c IN ring_carrier k /\
        ~(c = ring_0 k) /\ module_basis k (G,e) bv
        ==> module_basis k (G,e) (IMAGE (e c) bv)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE THEN
  MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_inv k (c:A) IN ring_carrier k /\
    ring_mul k c (ring_inv k c) = ring_1 k /\
    ring_mul k (ring_inv k c) c = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_MUL_RINV; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
    `(e:A->B->B) c`; `(e:A->B->B) (ring_inv k c)`]
   MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
  ASM_SMT_TAC[MODULE_MUL_SMUL; MODULE_1_SMUL; MODULE_SMUL]);;

(* ========================================================================= *)
(* THE LATTICE of a spherical pair in a module of dimension q - 1 with       *)
(* rational character, over a principal ideal domain b with a monomorphism   *)
(* iota : b -> k: the vectors y with lam(g y) in iota(b) for all g.          *)
(* ========================================================================= *)

let GL2_SPHERICAL_LATTICE = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (f:D ring) (M:C group#(A->C->C))
    act v lam bs la.
        PID b /\ ring_monomorphism (b,k) iota /\
        field k /\ ring_char k = 0 /\ field f /\ FINITE(ring_carrier f) /\
        group_module k (general_linear_group f) M act /\
        FINITE bs /\ module_basis k M bs /\
        CARD bs + 1 = CARD(ring_carrier f) /\
        (!c x. ring_unit f c /\ x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 f) (ring_0 f) c) x = x) /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier f
                  ==> act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) y =
                      y)
             ==> y = group_id(FST M)) /\
        v IN group_carrier(FST M) /\
        (!a d. ring_unit f a /\ ring_unit f d
               ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) v = v) /\
        (!x. x IN group_carrier(FST M) /\
             (!a d. ring_unit f a /\ ring_unit f d
                    ==> act (ring_mat2 a (ring_0 f) (ring_0 f) d) x = x)
             ==> ?c. c IN ring_carrier k /\ x = SND M c v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit f a /\ ring_unit f d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 f) (ring_0 f) d) y) =
                     lam y) /\
        (!gm. gm IN group_carrier(general_linear_group f)
             ==> ?ia ib. ~(ib = &0) /\
                         ring_mul k (ring_of_int k ib)
                                    (module_trace k M (act gm)) =
                         ring_of_int k ia) /\
        la = {y | y IN group_carrier(FST M) /\
                  !gm. gm IN group_carrier(general_linear_group f)
                      ==> ?z. z IN ring_carrier b /\ iota z = lam(act gm y)}
        ==> submodule b (restrict_scalars iota M) la /\
            (!gm y. gm IN group_carrier(general_linear_group f) /\ y IN la
                   ==> act gm y IN la) /\
            (?bl. FINITE bl /\
                  module_basis b
                   (subgroup_generated (FST M) la,
                    SND(restrict_scalars iota M)) bl) /\
            (!bl. FINITE bl /\
                  module_basis b
                   (subgroup_generated (FST M) la,
                    SND(restrict_scalars iota M)) bl
                  ==> module_basis k M bl)`,
  let lq2 = prove
   (`!(k:A ring) n c x.
        field k /\ n IN ring_carrier k /\ c IN ring_carrier k /\
        x IN ring_carrier k /\ ~(n = ring_0 k) /\ ring_mul k n c = x
        ==> c = ring_mul k x (ring_inv k n)`,
    FIELD_TAC)
  and lnz = prove
   (`!(k:A ring) n u.
        field k /\ n IN ring_carrier k /\ u IN ring_carrier k /\
        ~(n = ring_0 k) /\ ~(u = ring_0 k)
        ==> ~(ring_mul k n u = ring_0 k)`,
    FIELD_TAC)
  and las = prove
   (`!(k:A ring) x y z.
        x IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k
        ==> ring_mul k (ring_mul k x y) z = ring_mul k x (ring_mul k y z)`,
    RING_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `f:D ring`; `vg:C group`;
    `sm:A->C->C`; `act:D^2^2->C->C`; `v:C`; `lam:C->A`; `bs:C->bool`;
    `la:C->bool`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY (fun (i,th) ->
      if i = 11 then LABEL_TAC "nofix" th else ASSUME_TAC th)
     (zip (0--18) (butlast ths)) THEN
    MP_TAC(last ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`; `bs:C->bool`] GL2_SPHERICAL_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "inj" o ONCE_REWRITE_RULE
     [TAUT `(p /\ q /\ r ==> s) <=> (p /\ q /\ ~s ==> ~r)`])
   (LABEL_TAC "ubasis")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`] GL2_SPHERICAL_COORDINATES) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(LABEL_TAC "coord") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:D ring`; `(vg:C group,sm:A->C->C)`; `act:D^2^2->C->C`;
    `v:C`; `lam:C->A`; `bs:C->bool`] GL2_SPHERICAL_FUNCTION_TRACE) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN(LABEL_TAC "tr") THEN
  REMOVE_THEN "nofix" (K ALL_TAC) THEN
  DISCH_THEN(LABEL_TAC "lain" o REWRITE_RULE[EXTENSION; IN_ELIM_THM]) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group f) (vg:C group,sm:A->C->C)
                 (act:D^2^2->C->C)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "clo")
   (CONJUNCTS_THEN2 (LABEL_TAC "aid") (CONJUNCTS_THEN2 (LABEL_TAC "amul")
   (CONJUNCTS_THEN2 (LABEL_TAC "aadd") (CONJUNCTS_THEN2 (LABEL_TAC "ainv")
   (CONJUNCTS_THEN2 (LABEL_TAC "azero") (LABEL_TAC "asmul")))))))) THEN
  FIRST_ASSUM(LABEL_TAC "ahom" o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier vg ==> (lam:C->A) x IN ring_carrier k) /\
    lam(group_id vg) = ring_0 k /\
    (!x. x IN group_carrier vg
         ==> lam(group_inv vg x) = ring_neg k (lam x)) /\
    (!x y. x IN group_carrier vg /\ y IN group_carrier vg
           ==> lam(group_mul vg x y) = ring_add k (lam x) (lam y)) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier vg
           ==> lam((sm:A->C->C) a x) = ring_mul k a (lam x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism k ((vg:C group,sm:A->C->C),ring_module k)
                          (lam:C->A)` THEN
    REWRITE_TAC[module_homomorphism; ring_module] THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
             RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!gm. gm IN group_carrier(general_linear_group f)
         ==> (lam:C->A) ((act:D^2^2->C->C) gm (group_id vg)) = ring_0 k) /\
    (!gm y. gm IN group_carrier(general_linear_group f) /\
           y IN group_carrier vg
           ==> lam(act gm (group_inv vg y)) = ring_neg k (lam(act gm y))) /\
    (!gm y y'. gm IN group_carrier(general_linear_group f) /\
              y IN group_carrier vg /\ y' IN group_carrier vg
              ==> lam(act gm (group_mul vg y y')) =
                  ring_add k (lam(act gm y)) (lam(act gm y'))) /\
    (!gm c y. gm IN group_carrier(general_linear_group f) /\
             c IN ring_carrier k /\ y IN group_carrier vg
             ==> lam(act gm ((sm:A->C->C) c y)) =
                 ring_mul k c (lam(act gm y)))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier b ==> (iota:B->A) z IN ring_carrier k) /\
    iota(ring_0 b) = ring_0 k /\
    (!z. z IN ring_carrier b ==> iota(ring_neg b z) = ring_neg k (iota z)) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_add b z z') = ring_add k (iota z) (iota z')) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_sub b z z') = ring_sub k (iota z) (iota z')) /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> iota(ring_mul b z z') = ring_mul k (iota z) (iota z')) /\
    (!n. iota(ring_of_num b n) = ring_of_num k n) /\
    (!n. iota(ring_of_int b n) = ring_of_int k n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun ih ->
      let th0 = MATCH_MP RING_HOMOMORPHISM_0 ih in
      REWRITE_TAC
       [th0; MATCH_MP RING_HOMOMORPHISM_NEG ih;
        MATCH_MP RING_HOMOMORPHISM_ADD ih; MATCH_MP RING_HOMOMORPHISM_SUB ih;
        MATCH_MP RING_HOMOMORPHISM_MUL ih;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM ih;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_INT ih]) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a))) la`
  ASSUME_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; SUBSET] THEN
    USE_THEN "lain" (fun th -> REWRITE_TAC[th; GROUP_ID]) THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
      EXISTS_TAC `ring_0 b:B` THEN ASM_SIMP_TAC[RING_0];
      X_GEN_TAC `x:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx")) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
      gl2ts_inst "hx" [`gm:D^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_neg b z:B` THEN ASM_SIMP_TAC[RING_NEG];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy"))) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
      gl2ts_inst "hx" [`gm:D^2^2`]
       (gl2ts_inst "hy" [`gm:D^2^2`] (ASM_REWRITE_TAC[])) THEN
      DISCH_THEN(X_CHOOSE_THEN `z':B` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add b z z':B` THEN ASM_SIMP_TAC[RING_ADD];
      MAP_EVERY X_GEN_TAC [`a:B`; `x:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx"))) THEN
      SUBGOAL_THEN `(iota:B->A) a IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
      X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
      gl2ts_inst "hx" [`gm:D^2^2`] (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul b a z:B` THEN ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm y. gm IN group_carrier(general_linear_group (f:D ring)) /\ y IN la
          ==> (act:D^2^2->C->C) gm y IN la`
  ASSUME_TAC THENL
   [USE_THEN "lain" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`gm:D^2^2`; `y:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy"))) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `h:D^2^2` THEN DISCH_TAC THEN
    gl2ts_inst "hy"
     [`group_mul (general_linear_group f) (h:D^2^2) gm`]
    (ASM_SIMP_TAC[GROUP_MUL]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dz = ring_carrier f DELETE ring_0 (f:D ring)` THEN
  SUBGOAL_THEN
   `FINITE(dz:D->bool) /\ (!t. t IN dz ==> t IN ring_carrier f) /\
    (!t. t IN dz ==> ~(t = ring_0 (f:D ring)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dz" THEN ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f) IN
            group_carrier(general_linear_group (f:D ring))`
  (LABEL_TAC "uin") THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier f
        ==> (act:D^2^2->C->C)
              (ring_mat2 (ring_1 f) x (ring_0 f) (ring_1 f)) v IN
            group_carrier vg`
  (LABEL_TAC "wm") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL o
    check (fun th -> concl th = `field(k:A ring)`)) THEN
  ABBREV_TAC `qk = ring_of_num k (CARD(ring_carrier (f:D ring))):A` THEN
  SUBGOAL_THEN
   `(qk:A) IN ring_carrier k /\ ~(qk = ring_0 k) /\
    ring_inv k qk IN ring_carrier k /\ ~(ring_inv k qk = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(qk:A) IN ring_carrier k /\ ~(qk = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "qk" THEN REWRITE_TAC[RING_OF_NUM] THEN
      UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPEC `f:D ring` FINITE_FIELD_CARD_GE_2) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `qk:A`] RING_MUL_RINV) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MUL_RZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `b1 = IMAGE ((sm:A->C->C) (ring_inv k qk))
               (IMAGE (\t. (act:D^2^2->C->C)
                             (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)
                      (dz:D->bool))` THEN
  SUBGOAL_THEN `module_basis k (vg:C group,sm:A->C->C) b1` ASSUME_TAC THENL
   [EXPAND_TAC "b1" THEN MATCH_MP_TAC MODULE_BASIS_SCALE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `bs:C->bool`;
                 `b1:C->bool`] MODULE_BASIS_FINITE_CARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module b (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN dz
        ==> (sm:A->C->C) (ring_inv k qk)
              ((act:D^2^2->C->C)
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v) IN
            module_span b (vg,(\a. sm ((iota:B->A) a))) b1`
  (LABEL_TAC "b1span") THENL
   [X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_BASIS_SUBSET];
      EXPAND_TAC "b1" THEN REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(la:C->bool) SUBSET
    module_span b (vg,(\a. (sm:A->C->C) ((iota:B->A) a))) b1`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:C` THEN
    USE_THEN "lain" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hy")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(vg:C group,sm:A->C->C)`; `dz:D->bool`;
      `\t. (act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v`]
     MODULE_ISOMORPHISM_FREE_MODULE_INDEXED_BASIS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST; SND] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:D->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "yc" o SYM) MP_TAC)) THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
    USE_THEN "coord" (MP_TAC o SPEC
     `\t:D. if t IN dz then (c:D->A) t else ring_0 k`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `t:D` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      REWRITE_TAC[]] THEN
    SUBGOAL_THEN
     `group_sum vg dz
       (\t:D. (sm:A->C->C) (if t IN dz then c t else ring_0 k)
               ((act:D^2^2->C->C)
                  (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)) = y`
    SUBST1_TAC THENL
     [USE_THEN "yc" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[];
      DISCH_THEN(LABEL_TAC "cs")] THEN
    SUBGOAL_THEN
     `!s. s IN dz
          ==> ?z. z IN ring_carrier b /\
                  ring_mul k qk ((c:D->A) s) = (iota:B->A) z`
    MP_TAC THENL
     [X_GEN_TAC `s:D` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f) (ring_1 f) IN
        group_carrier(general_linear_group (f:D ring))`
      ASSUME_TAC THENL
       [USE_THEN "uin" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG];
        ALL_TAC] THEN
      gl2ts_inst "hy"
       [`ring_mat2 (ring_1 f) (ring_neg f s) (ring_0 f)
                   (ring_1 (f:D ring)):D^2^2`;
        `group_id(general_linear_group (f:D ring)):D^2^2`]
       (ASM_SIMP_TAC[GROUP_ID; RING_NEG]) THEN
      DISCH_THEN(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `z1:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `ring_mul b (ring_of_num b (CARD(ring_carrier (f:D ring)) - 1))
                   (ring_sub b z1 z0):B` THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM] THEN
      gl2ts_inst "cs" [`s:D`] (ASM_SIMP_TAC[]);
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `be:D->B` (LABEL_TAC "be")) THEN
    USE_THEN "yc" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_SUM THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`]
       SUBMODULE_IMP_SUBGROUP) THEN
      MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `s:D` THEN REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    gl2ts_inst "be" [`s:D`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(sm:A->C->C) ((c:D->A) s)
        ((act:D^2^2->C->C)
           (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)) v) =
      (\a. sm ((iota:B->A) a)) (be s)
        (sm (ring_inv k qk)
            (act (ring_mat2 (ring_1 f) s (ring_0 f) (ring_1 f)) v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `qk:A`; `(c:D->A) s`; `(iota:B->A) ((be:D->B) s)`] lq2)
      THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_MUL_SMUL) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`]
       MODULE_SPAN_CLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\gm:D^2^2. module_trace k (vg:C group,sm:A->C->C)
                             ((act:D^2^2->C->C) gm)`;
    `group_carrier(general_linear_group (f:D ring):(D^2^2)group)`]
   RING_OF_INT_COMMON_DENOMINATOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_GENERAL_LINEAR_GROUP] THEN
    X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
    EXISTS_TAC `bs:C->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ib:int`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "den"))) THEN
  SUBGOAL_THEN
   `FINITE {a | ring_unit (f:D ring) a} /\
    ~(ring_of_num k (CARD {a | ring_unit (f:D ring) a}):A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `ring_carrier (f:D ring)` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      DISCH_TAC] THEN
    UNDISCH_TAC `ring_char(k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?dk db. dk IN ring_carrier k /\ ~(dk = ring_0 k) /\
            db IN ring_carrier b /\ (iota:B->A) db = dk /\
            !h. h IN group_carrier(general_linear_group (f:D ring))
                ==> ?m. ring_mul k dk
                          ((lam:C->A) ((act:D^2^2->C->C) h v)) =
                        ring_of_int k m`
  MP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_mul k (ring_of_int k ib)
                  (ring_of_num k (CARD {a | ring_unit (f:D ring) a})):A`;
      `ring_mul b (ring_of_int b ib)
                  (ring_of_num b (CARD {a | ring_unit (f:D ring) a})):B`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_INT; RING_OF_NUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC lnz THEN
      ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM; RING_OF_INT_EQ_0_CHAR_0];
      ALL_TAC] THEN
    X_GEN_TAC `h:D^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k (ring_of_int k ib)
                    (ring_of_num k (CARD {a | ring_unit (f:D ring) a})))
                 ((lam:C->A) ((act:D^2^2->C->C) h v)) =
      ring_sum k {a | ring_unit (f:D ring) a}
       (\a. ring_mul k (ring_of_int k ib)
             (module_trace k (vg:C group,sm:A->C->C)
               (act (group_mul (general_linear_group f) h
                      (ring_mat2 a (ring_0 f) (ring_0 f) (ring_1 f))))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `ring_of_int k ib:A`;
        `ring_of_num k (CARD {a | ring_unit (f:D ring) a}):A`;
        `(lam:C->A) ((act:D^2^2->C->C) h v)`] las) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "tr" (fun th -> ASM_SIMP_TAC[th]) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_REWRITE_TAC[RING_OF_INT; IN_ELIM_THM] THEN
      X_GEN_TAC `a:D` THEN DISCH_TAC THEN MATCH_MP_TAC MODULE_TRACE THEN
      EXISTS_TAC `bs:C->bool` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ahom" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_OF_INT_VALUES THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `a:D` THEN DISCH_TAC THEN
    USE_THEN "den" MATCH_MP_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dk:A` (X_CHOOSE_THEN `db:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dkint"))))))) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier f
        ==> (sm:A->C->C) dk
              ((act:D^2^2->C->C)
                 (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v) IN la`
  (LABEL_TAC "dkla") THENL
   [X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    USE_THEN "lain" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `(act:D^2^2->C->C)
        (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v IN
      group_carrier vg /\
      ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f) IN
      group_carrier(general_linear_group (f:D ring))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL
       (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `gm:D^2^2` THEN DISCH_TAC THEN
    gl2ts_inst "dkint"
     [`group_mul (general_linear_group f) (gm:D^2^2)
        (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f))`]
    (ASM_SIMP_TAC[GROUP_MUL]) THEN
    DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
    EXISTS_TAC `ring_of_int b m:B` THEN ASM_REWRITE_TAC[RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(la:C->bool) SUBSET group_carrier vg` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`b:B ring`; `vg:C group`; `\a. (sm:A->C->C) ((iota:B->A) a)`]
     SUBMODULE_IMP_SUBSET) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "lain" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `module_span k (vg:C group,sm:A->C->C) la = group_carrier vg`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    USE_THEN "ubasis" (fun th ->
      GEN_REWRITE_TAC LAND_CONV
       [SYM(CONJUNCT2(GEN_REWRITE_RULE I [module_basis] th))]) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:C->bool) SUBSET t ==> u INTER s SUBSET t`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `t:D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(act:D^2^2->C->C)
        (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v IN group_carrier vg`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:D^2^2->C->C)
        (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v =
      (sm:A->C->C) (ring_inv k dk)
        (sm dk (act (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `(sm:A->C->C) (ring_mul k (ring_inv k dk) dk)
          ((act:D^2^2->C->C)
             (ring_mat2 (ring_1 f) t (ring_0 f) (ring_1 f)) v)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP MODULE_MUL_SMUL
         (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
        ASM_SIMP_TAC[RING_INV];
        ASM_SIMP_TAC[RING_MUL_LINV; FIELD_UNIT] THEN
        MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL
         (ASSUME `module k (vg:C group,sm:A->C->C)`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`]
      MODULE_SPAN_CLOSED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_INV] THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; `k:A ring`; `iota:B->A`; `(vg:C group,sm:A->C->C)`;
    `la:C->bool`; `b1:C->bool`; `bs:C->bool`] MODULE_LATTICE_BASIS) THEN
  REWRITE_TAC[FST; SND; RESTRICT_SCALARS_PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL] THEN
    UNDISCH_TAC `module_basis k (vg:C group,sm:A->C->C) b1` THEN
    SIMP_TAC[module_basis];
    DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Transport with a sign: as GROUP_LATTICE_REDUCTION_TRANSPORT, for a map u  *)
(* that is equivariant from the action of G on N twisted by a character sgc  *)
(* with values 1 and -1 in b. Then u is equivariant from the action on N     *)
(* itself to the action on vm twisted by pl o sgc.                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_LATTICE_REDUCTION_SIGN_TRANSPORT = prove
 (`!(b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) (G:L group)
    (M:C group#(A->C->C)) (act:L->C->C) (vm:D group#(K->D->D)) (qa:L->D->D)
    (N:E group#(B->E->E)) (rhol:L->E->E) bl (j:E->C) (u:E->D) (sgc:L->B).
        ring_homomorphism (b,k) iota /\ ring_homomorphism (b,kf) pl /\
        group_module k G M act /\ group_module kf G vm qa /\
        group_module b G N rhol /\ FINITE bl /\ module_basis b N bl /\
        group_module_homomorphism b G (N,restrict_scalars iota M)
          (rhol,act) j /\
        (!x y. x IN group_carrier(FST N) /\ y IN group_carrier(FST N) /\
               j x = j y ==> x = y) /\
        module_basis k M (IMAGE j bl) /\
        (!s. s IN group_carrier G
             ==> sgc s = ring_1 b \/ sgc s = ring_neg b (ring_1 b)) /\
        (!s s'. s IN group_carrier G /\ s' IN group_carrier G
                ==> sgc(group_mul G s s') = ring_mul b (sgc s) (sgc s')) /\
        group_homomorphism (FST N,FST vm) u /\
        IMAGE u (group_carrier(FST N)) = group_carrier(FST vm) /\
        (!a y. a IN ring_carrier b /\ y IN group_carrier(FST N)
               ==> u(SND N a y) = SND vm (pl a) (u y)) /\
        (!s y. s IN group_carrier G /\ y IN group_carrier(FST N)
               ==> u(SND N (sgc s) (rhol s y)) = qa s (u y)) /\
        (!y. y IN group_carrier(FST N)
             ==> (u y = group_id(FST vm) <=>
                  ?a z. a IN ring_carrier b /\ pl a = ring_0 kf /\
                        z IN group_carrier(FST N) /\ y = SND N a z))
        ==> group_lattice_reduction b iota k kf pl G M act vm
              (\s y. SND vm (pl (sgc s)) (qa s y))`,
  let lsq = prove
   (`!(r:A ring).
        ring_mul r (ring_1 r) (ring_1 r) = ring_1 r /\
        ring_mul r (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) =
        ring_1 r`,
    GEN_TAC THEN CONJ_TAC THEN RING_TAC) in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; RESTRICT_SCALARS_PAIR] THEN
  MAP_EVERY X_GEN_TAC
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `G:L group`; `vg:C group`; `sm:A->C->C`; `act:L->C->C`;
    `wg:D group`; `wm:K->D->D`; `qa:L->D->D`; `ng:E group`; `nm:B->E->E`;
    `rhol:L->E->E`; `bl:E->bool`; `j:E->C`; `u:E->D`; `sgc:L->B`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 8 then LABEL_TAC "jinj" (gl2ts_guard th)
      else if i >= 10 then
        LABEL_TAC (el (i - 10)
          ["ch1"; "chm"; "uhom"; "uim"; "usm"; "ueq"; "uker"]) th
      else ASSUME_TAC th) (zip (0--16) (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier G ==> (sgc:L->B) s IN ring_carrier b) /\
    (!s. s IN group_carrier G ==> ring_unit b ((sgc:L->B) s)) /\
    (!s. s IN group_carrier G ==> ring_mul b (sgc s) (sgc s) = ring_1 b)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM] THEN X_GEN_TAC `s:L` THEN
    ASM_CASES_TAC `(s:L) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    gl2ts_inst "ch1" [`s:L`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[lsq] THEN
    SIMP_TAC[RING_1; RING_NEG; RING_UNIT_1; RING_UNIT_NEG];
    ALL_TAC] THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module kf (G:L group) (wg:D group,wm:K->D->D) (qa:L->D->D)`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module b (G:L group) (ng:E group,nm:B->E->E) (rhol:L->E->E)`)) THEN
  DISCH_THEN(LABEL_TAC "rclo" o CONJUNCT1 o CONJUNCT2) THEN
  USE_THEN "uhom" (LABEL_TAC "ucar" o CONJUNCT1 o
    REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `(!z. z IN ring_carrier b ==> (pl:B->K) z IN ring_carrier kf) /\
    pl(ring_1 b) = ring_1 kf /\
    (!z z'. z IN ring_carrier b /\ z' IN ring_carrier b
            ==> pl(ring_mul b z z') = ring_mul kf (pl z) (pl z'))`
  STRIP_ASSUME_TAC THENL
   [(let ih = ASSUME `ring_homomorphism (b,kf) (pl:B->K)` in
     REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 ih;
                 MATCH_MP RING_HOMOMORPHISM_MUL ih]) THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `b:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G:L group,unit_group kf) (\s. (pl:B->K) (sgc s))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `s:L` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `b:B ring` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s:L`; `s':L`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `G:L group`; `(wg:D group,wm:K->D->D)`; `qa:L->D->D`;
    `\s:L. (pl:B->K) (sgc s)`] GROUP_MODULE_CHARACTER_TWIST) THEN
  ASM_REWRITE_TAC[SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `G:L group`; `(vg:C group,sm:A->C->C)`; `act:L->C->C`;
    `(wg:D group,wm:K->D->D)`;
    `\(s:L) (y:D). (wm:K->D->D) ((pl:B->K) (sgc s)) ((qa:L->D->D) s y)`;
    `(ng:E group,nm:B->E->E)`; `rhol:L->E->E`; `bl:E->bool`; `j:E->C`;
    `u:E->D`] GROUP_LATTICE_REDUCTION_TRANSPORT) THEN
  REWRITE_TAC[FST; SND; RESTRICT_SCALARS_PAIR] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "jinj" (fun th -> ASM_REWRITE_TAC[gl2ts_plain th]) THEN
  MAP_EVERY X_GEN_TAC [`s:L`; `y:E`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(sgc:L->B) s IN ring_carrier b /\
    ring_mul b (sgc s) (sgc s) = ring_1 b /\
    (rhol:L->E->E) s y IN group_carrier ng`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:E->D) ((rhol:L->E->E) s y) IN group_carrier wg /\
    (pl:B->K) (sgc s) IN ring_carrier kf`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "ueq" (MP_TAC o SPECL [`s:L`; `y:E`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "usm" (MP_TAC o SPECL [`(sgc:L->B) s`; `(rhol:L->E->E) s y`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`kf:K ring`; `wg:D group`; `wm:K->D->D`]
    MODULE_MUL_SMUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(pl:B->K) (sgc (s:L))`; `(pl:B->K) (sgc (s:L))`;
    `(u:E->D) ((rhol:L->E->E) s y)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `ring_mul kf ((pl:B->K) (sgc (s:L))) (pl (sgc s)) = ring_1 kf`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(pl:B->K) (ring_mul b (sgc (s:L)) (sgc s))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL
   (ASSUME `module kf (wg:D group,wm:K->D->D)`)) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THE REDUCTION of the lattice of a spherical pair in a module of dimension *)
(* q - 1 over the field with q elements, q prime. Let b be a local principal *)
(* ideal domain with maximal ideal jb = kernel of pl : b -> kf, and sgc a    *)
(* character of GL2(F_q) with values 1 and -1 in b, trivial on the scalar    *)
(* and on the unipotent matrices, such that sgc(gm) t + 2 lies in jb for the *)
(* matrices gm without eigenvalue and t in b with iota t = trace of gm. Then *)
(* the characteristic of kf divides q + 1 and the lattice reduces onto the   *)
(* heart of the functions on the projective line with values in kf, the      *)
(* reduction map being equivariant for the action on the heart twisted by    *)
(* pl o sgc.                                                                 *)
(* ========================================================================= *)

let GL2_CUSPIDAL_SPHERICAL_REDUCTION = prove
 (`!q (b:B ring) (iota:B->A) (k:A ring) (kf:K ring) (pl:B->K) jb
    (M:C group#(A->C->C)) act v lam bs sgc.
        prime q /\ PID b /\ local_ring b /\ maximal_ideal b jb /\
        ring_monomorphism (b,k) iota /\ field k /\ ring_char k = 0 /\
        field kf /\ ring_epimorphism (b,kf) pl /\
        ring_kernel (b,kf) pl = jb /\
        group_module k (general_linear_group (integer_mod_ring q)) M act /\
        FINITE bs /\ module_basis k M bs /\ CARD bs + 1 = q /\
        (!c x. ring_unit (integer_mod_ring q) c /\
               x IN group_carrier(FST M)
               ==> act (ring_mat2 c (ring_0 (integer_mod_ring q))
                                    (ring_0 (integer_mod_ring q)) c) x = x) /\
        (!y. y IN group_carrier(FST M) /\
             (!t. t IN ring_carrier (integer_mod_ring q)
                  ==> act (ring_mat2 (ring_1 (integer_mod_ring q)) t
                                     (ring_0 (integer_mod_ring q))
                                     (ring_1 (integer_mod_ring q))) y = y)
             ==> y = group_id(FST M)) /\
        v IN group_carrier(FST M) /\
        (!a d. ring_unit (integer_mod_ring q) a /\
               ring_unit (integer_mod_ring q) d
               ==> act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                    (ring_0 (integer_mod_ring q)) d) v = v) /\
        (!x. x IN group_carrier(FST M) /\
             (!a d. ring_unit (integer_mod_ring q) a /\
                    ring_unit (integer_mod_ring q) d
                    ==> act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                         (ring_0 (integer_mod_ring q)) d) x =
                        x)
             ==> ?c. c IN ring_carrier k /\ x = SND M c v) /\
        module_homomorphism k (M,ring_module k) lam /\ lam v = ring_1 k /\
        (!a d y. ring_unit (integer_mod_ring q) a /\
                 ring_unit (integer_mod_ring q) d /\
                 y IN group_carrier(FST M)
                 ==> lam(act (ring_mat2 a (ring_0 (integer_mod_ring q))
                                          (ring_0 (integer_mod_ring q)) d)
                             y) =
                     lam y) /\
        (!gm. gm IN group_carrier(general_linear_group (integer_mod_ring q))
              ==> ?ia ib. ~(ib = &0) /\
                          ring_mul k (ring_of_int k ib)
                                     (module_trace k M (act gm)) =
                          ring_of_int k ia) /\
        (!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
             ==> sgc s = ring_1 b \/ sgc s = ring_neg b (ring_1 b)) /\
        (!s s'.
            s IN group_carrier(general_linear_group (integer_mod_ring q)) /\
            s' IN group_carrier(general_linear_group (integer_mod_ring q))
            ==> sgc(group_mul (general_linear_group (integer_mod_ring q))
                             s s') =
                ring_mul b (sgc s) (sgc s')) /\
        (!c. ring_unit (integer_mod_ring q) c
             ==> sgc(ring_mat2 c (ring_0 (integer_mod_ring q))
                              (ring_0 (integer_mod_ring q)) c) = ring_1 b) /\
        (!t. t IN ring_carrier (integer_mod_ring q)
             ==> sgc(ring_mat2 (ring_1 (integer_mod_ring q)) t
                              (ring_0 (integer_mod_ring q))
                              (ring_1 (integer_mod_ring q))) = ring_1 b) /\
        (!gm t. gl2_elliptic (integer_mod_ring q) gm /\
                t IN ring_carrier b /\
                iota t = module_trace k M (act gm)
                ==> ring_add b (ring_mul b (sgc gm) t) (ring_of_num b 2) IN
                    jb)
        ==> ring_char kf divides q + 1 /\
            group_lattice_reduction b iota k kf pl
              (general_linear_group (integer_mod_ring q)) M act
              (permutation_heart_module (cuspidal_projline q) kf)
              (\s y. SND(permutation_heart_module (cuspidal_projline q) kf)
                        (pl (sgc s))
                        (group_quotient_module_action
                          (permutation_augmentation_module
                            (cuspidal_projline q) kf)
                          (permutation_constants (cuspidal_projline q) kf)
                          (cuspidal_ind q kf) s y))`,
  let lrs = prove
   (`!r s (h:A->C) (G:K group) (M:B group#(C->B->B)) (act:K->B->B).
        ring_homomorphism(r,s) h /\ group_module s G M act
        ==> group_module r G (restrict_scalars h M) act`,
    REWRITE_TAC[group_module; RESTRICT_SCALARS] THEN
    SMT_TAC[MODULE_RESTRICT_SCALARS_GEN;
              MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN]) in
  let gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and fmt = `free_module (b:B ring) {i:num | i < q - 1}`
  and hmt = `permutation_heart_module (cuspidal_projline q) (kf:K ring)`
  and qat =
   `group_quotient_module_action
     (permutation_augmentation_module (cuspidal_projline q) (kf:K ring))
     (permutation_constants (cuspidal_projline q) kf)
     (cuspidal_ind q kf)` in
  let fmg = mk_icomb(`FST:A#B->A`,fmt) and fms = mk_icomb(`SND:A#B->B`,fmt) in
  let fmrule th =
    REWRITE_RULE[PAIR; MODULE_FREE_MODULE] (ISPECL [`b:B ring`; fmg; fms] th)
  in
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`;
    `jb:B->bool`; `vg:C group`; `sm:A->C->C`; `act:int^2^2->C->C`; `v:C`;
    `lam:C->A`; `bs:C->bool`; `sgc:int^2^2->B`] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (i,th) ->
      if i = 15 then LABEL_TAC "nofix" (gl2ts_guard th)
      else if i >= 23 then
        LABEL_TAC (el (i - 23) ["ch1"; "chm"; "chz"; "chu"; "cong"]) th
      else ASSUME_TAC th) (zip (0--27) (CONJUNCTS th))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field(integer_mod_ring q) /\ FINITE(ring_carrier(integer_mod_ring q)) /\
    CARD(ring_carrier(integer_mod_ring q)) = q`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING] THEN
    MATCH_MP_TAC CARD_INTEGER_MOD_RING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(ring_1 k = ring_0 (k:A ring))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(b:B ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:B ring`; `k:A ring`; `iota:B->A`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(gl2ts_action (ASSUME
   `group_module k (general_linear_group (integer_mod_ring q))
                 (vg:C group,sm:A->C->C) (act:int^2^2->C->C)`)) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `la = {y | y IN group_carrier vg /\
              !gm. gm IN group_carrier
                          (general_linear_group (integer_mod_ring q))
                   ==> ?z. z IN ring_carrier b /\
                           (iota:B->A) z =
                           (lam:C->A) ((act:int^2^2->C->C) gm y)}` THEN
  MP_TAC(ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `integer_mod_ring q`;
    `(vg:C group,sm:A->C->C)`; `act:int^2^2->C->C`; `v:C`; `lam:C->A`;
    `bs:C->bool`; `la:C->bool`] GL2_SPHERICAL_LATTICE) THEN
  REWRITE_TAC[FST; SND; RESTRICT_SCALARS_PAIR] THEN ANTS_TAC THENL
   [USE_THEN "nofix" (fun th -> ASM_REWRITE_TAC[gl2ts_plain th]);
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "lastab")
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `bl:C->bool` STRIP_ASSUME_TAC)
     (LABEL_TAC "kbasis")))) THEN
  SUBGOAL_THEN `module_basis k (vg:C group,sm:A->C->C) bl` ASSUME_TAC THENL
   [USE_THEN "kbasis" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vg:C group`; `sm:A->C->C`; `bs:C->bool`;
                 `bl:C->bool`] MODULE_BASIS_FINITE_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(bl:C->bool) HAS_SIZE (q - 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE] THEN
    UNDISCH_TAC `CARD(bs:C->bool) + 1 = q` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module b (general_linear_group (integer_mod_ring q))
      (subgroup_generated vg la,(\a. (sm:A->C->C) ((iota:B->A) a)))
      (act:int^2^2->C->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`b:B ring`; gt;
      `(vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a)))`;
      `act:int^2^2->C->C`; `la:C->bool`]
     GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[group_submodule] THEN
    MP_TAC(ISPECL
     [`b:B ring`; `k:A ring`; `iota:B->A`; gt;
      `(vg:C group,sm:A->C->C)`; `act:int^2^2->C->C`] lrs) THEN
    ASM_REWRITE_TAC[RESTRICT_SCALARS_PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; gt;
    `(subgroup_generated (vg:C group) la,
      (\a. (sm:A->C->C) ((iota:B->A) a)))`;
    `act:int^2^2->C->C`; `bl:C->bool`; `q - 1`]
   GROUP_MODULE_FREE_MODULE_TRANSPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rl:int^2^2->(num->B)->(num->B)`
   (X_CHOOSE_THEN `fi:(num->B)->C`
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "fihom") (LABEL_TAC "fiiso"))))) THEN
  SUBGOAL_THEN
   `?blf. FINITE blf /\
          module_basis b (free_module (b:B ring) {i:num | i < q - 1}) blf`
  (X_CHOOSE_THEN `blf:(num->B)->bool` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC
     `IMAGE (free_module_basis (b:B ring) {i:num | i < q - 1})
            {i:num | i < q - 1}` THEN
    REWRITE_TAC[MODULE_BASIS_FREE_MODULE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  (let th = ASSUME
     `group_module b (general_linear_group (integer_mod_ring q))
        (free_module b {i:num | i < q - 1})
        (rl:int^2^2->(num->B)->(num->B))` in
   LABEL_TAC "rclo" (CONJUNCT1(CONJUNCT2(gl2ts_action th))) THEN
   LABEL_TAC "rlhom"
    (CONJUNCT2(CONJUNCT2(GEN_REWRITE_RULE I [group_module] th)))) THEN
  SUBGOAL_THEN
   `group_module_homomorphism b (general_linear_group (integer_mod_ring q))
     (free_module b {i:num | i < q - 1},
      (vg:C group,(\a. (sm:A->C->C) ((iota:B->A) a))))
     ((rl:int^2^2->(num->B)->(num->B)),(act:int^2^2->C->C))
     (fi:(num->B)->C)`
  ASSUME_TAC THENL
   [USE_THEN "fihom" MP_TAC THEN
    REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN; FST; SND;
                GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ_GEN] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "fiiso" (LABEL_TAC "fiinj" o gl2ts_guard o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST; SND]) THEN
  SUBGOAL_THEN
   `module_basis k (vg:C group,sm:A->C->C) (IMAGE (fi:(num->B)->C) blf)`
  ASSUME_TAC THENL
   [USE_THEN "kbasis" MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC(ISPECL
     [`b:B ring`; fmt;
      `(subgroup_generated (vg:C group) la,
        (\a. (sm:A->C->C) ((iota:B->A) a)))`;
      `fi:(num->B)->C`; `blf:(num->B)->bool`]
     MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_module]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `integer_mod_ring q`; `(vg:C group,sm:A->C->C)`;
    `act:int^2^2->C->C`; `b:B ring`; `iota:B->A`; fmt;
    `rl:int^2^2->(num->B)->(num->B)`; `fi:(num->B)->C`;
    `blf:(num->B)->bool`] GL2_LATTICE_TRANSFER) THEN
  REWRITE_TAC[FST; SND; RESTRICT_SCALARS_PAIR] THEN ANTS_TAC THENL
   [USE_THEN "fiinj" (fun th -> ASM_REWRITE_TAC[gl2ts_plain th]);
    ALL_TAC] THEN
  USE_THEN "nofix" (fun th -> ASM_REWRITE_TAC[gl2ts_plain th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lcentre") (CONJUNCTS_THEN2
   (LABEL_TAC "lnofix" o gl2ts_guard) (LABEL_TAC "ltrace"))) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
        ==> ring_unit b ((sgc:int^2^2->B) s)`
  (LABEL_TAC "chunit") THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    gl2ts_inst "ch1" [`s:int^2^2`] (ASM_REWRITE_TAC[]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_UNIT_1; RING_UNIT_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group (integer_mod_ring q),unit_group b)
     (sgc:int^2^2->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`b:B ring`; gt; fmt; `rl:int^2^2->(num->B)->(num->B)`;
    `sgc:int^2^2->B`] GROUP_MODULE_CHARACTER_TWIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `b:B ring`; `jb:B->bool`; `kf:K ring`; `pl:B->K`;
    `\(s:int^2^2) (x:num->B).
        SND(free_module (b:B ring) {i:num | i < q - 1})
           ((sgc:int^2^2->B) s)
           ((rl:int^2^2->(num->B)->(num->B)) s x)`]
   GL2_CUSPIDAL_LATTICE_REDUCTION_MAP) THEN
  REWRITE_TAC[GSYM gl2_elliptic] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`c:int`; `x:num->B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[fmrule MODULE_1_SMUL];
      X_GEN_TAC `x:num->B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xfix")) THEN
      USE_THEN "lnofix" (MATCH_MP_TAC o gl2ts_plain) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:int` THEN DISCH_TAC THEN
      gl2ts_inst "xfix" [`t:int`]
       (ASM_SIMP_TAC[fmrule MODULE_1_SMUL;
                     IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1]);
      X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [gl2_elliptic]) THEN
      MP_TAC(ISPECL
       [`b:B ring`; fmt; `(rl:int^2^2->(num->B)->(num->B)) gm`;
        `(sgc:int^2^2->B) gm`; `blf:(num->B)->bool`] MODULE_TRACE_SMUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_FREE_MODULE; RING_UNIT_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      gl2ts_inst "ltrace" [`gm:int^2^2`] (ASM_REWRITE_TAC[]) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:(num->B)->((int^2->bool)->K)->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "uhom") (CONJUNCTS_THEN2 (LABEL_TAC "uim")
     (CONJUNCTS_THEN2 (LABEL_TAC "usm") (CONJUNCTS_THEN2 (LABEL_TAC "ueq")
       (LABEL_TAC "uker" o REWRITE_RULE
         [ring_kernel; IN_ELIM_THM; GSYM CONJ_ASSOC]))))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `kf:K ring`] GL2_PROJLINE_HEART_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC(REWRITE_RULE[FST; SND; RESTRICT_SCALARS_PAIR] (ISPECL
   [`b:B ring`; `iota:B->A`; `k:A ring`; `kf:K ring`; `pl:B->K`; gt;
    `(vg:C group,sm:A->C->C)`; `act:int^2^2->C->C`; hmt; qat; fmt;
    `rl:int^2^2->(num->B)->(num->B)`; `blf:(num->B)->bool`;
    `fi:(num->B)->C`; `u:(num->B)->((int^2->bool)->K)->bool`;
    `sgc:int^2^2->B`] GROUP_LATTICE_REDUCTION_SIGN_TRANSPORT)) THEN
  USE_THEN "fiinj" (fun th -> ASM_REWRITE_TAC[gl2ts_plain th]));;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := gl2_torus_spherical_saved_interface;;
type_invention_error := gl2_torus_spherical_saved_invention;;
