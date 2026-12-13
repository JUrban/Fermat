(* ========================================================================= *)
(* Flat Galois representations. For a field k of characteristic 0 and a      *)
(* prime p, rat_localized_at k p is the copy {a / b | ~(p divides b)} of     *)
(* Z_(p) in k: v INTER k0 for any valuation subring v of k over p            *)
(* (RAT_LOCALIZED_AT_PLACE), a DVR and PID with fraction field the prime     *)
(* field k0 (RAT_LOCALIZED_AT_DVR), and, when k is Galois over k0, elements  *)
(* of k fixed by every automorphism are fractions of it                      *)
(* (RAT_LOCALIZED_AT_DESCENT), the descent hypothesis of finflat.ml's        *)
(* closure laws. galois_rep_flat_at (k,l) h a j r p, in the matrix form      *)
(* (FLT/galrep.ml): a/j is finite, and for every ideal J of a with a/J       *)
(* finite the level module (a/J)^N, with the action of r reduced mod J, is a *)
(* flat Galois module over Z_(p). galois_rep_flat_at_place (k,l) h a j r     *)
(* (v,m) is the local form                                                   *)
(* (L1) at a place (v,m) of l over p, over the valuation ring O = v INTER F  *)
(* of the decomposition field F (FLT/qbar.ml's                               *)
(* QBAR_DECOMPOSITION_FIELD_GALOIS_GROUP, _DESCENT and _DVR). Global         *)
(* flatness gives flatness at every place over p                             *)
(* (GALOIS_REP_FLAT_AT_IMP_PLACE). Flatness passes along a coefficient map a *)
(* -> b with b/j' finite (GALOIS_REP_FLAT_AT_BASE_CHANGE) and descends along *)
(* a jointly injective pair of maps into finite rings                        *)
(* (GALOIS_REP_FLAT_AT_JOINT). A ring B of functions M -> w on a finite      *)
(* abelian group M, finite over a PID r inside w with the descent            *)
(* hypothesis, Galois-equivariant, closed under the comultiplication f(xy) = *)
(* sum_i f1_i(x) f2_i(y) and under f(x^-1), and separating the points of M   *)
(* makes M a flat Galois module over r                                       *)
(* (FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA).                                    *)
(* Such a B is finite over r when its trace form sum_x f(x) e(x) against a   *)
(* finite family E is integral and nondegenerate                             *)
(* (FINITE_ALGEBRA_FUNCTION_ALGEBRA_TRACE_FORM and                           *)
(* RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE). Conversely the points of a flat  *)
(* Galois module give such an algebra                                        *)
(* (FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA), and the Galois-invariant part  *)
(* of such an algebra over the ring of a decomposition field is closed under *)
(* the comultiplication (FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION, with   *)
(* finflat.ml's EQUIVARIANT_FUNCTION_ALGEBRA_LATTICE and the residue field   *)
(* F_p of QBAR_DECOMPOSITION_FIELD_RESIDUE). At finite level, flatness of a  *)
(* finite module over O at one place over p gives flatness over Z_(p)        *)
(* (FLAT_GALOIS_MODULE_OF_PLACE, the module form of L1 => global, with       *)
(* GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS); so for an adic            *)
(* representation over a local Noetherian ring, flatness at one place over p *)
(* is flatness (GALOIS_REP_FLAT_AT_PLACE_IFF). The same descent works        *)
(* between two fields k -> c (FLAT_GALOIS_MODULE_DESCENT_EMBEDDING), which   *)
(* FLT/flatrep_padic.ml applies to Z_p inside an algebraic extension of      *)
(* Q_p. Unramified modules are flat: if M is at finite level and inertia at  *)
(* every place over p acts trivially, M is a flat Galois module over Z_(p)   *)
(* (FLAT_GALOIS_MODULE_UNRAMIFIED). The equivariant functions with values in *)
(* every place over p form a free algebra over Z_(p) with reduced fibre      *)
(* (UNRAMIFIED_FUNCTION_ALGEBRA_DIVIDE, by qbar.ml's inertia DVRs), hence    *)
(* with a unit discriminant (BASIS_DISCRIMINANT_UNIT_REDUCED_FIBRE) and a    *)
(* dual basis, which gives the comultiplication                              *)
(* (FUNCTION_ALGEBRA_COMULTIPLICATION_DUAL). So a representation at finite   *)
(* level with a/j finite and unramified at p is flat at p                    *)
(* (GALOIS_REP_FLAT_AT_UNRAMIFIED; the residual case is                      *)
(* GALOIS_REP_FLAT_AT_RESIDUAL_UNRAMIFIED), and so is an adic representation *)
(* over a local Noetherian ring (GALOIS_REP_FLAT_AT_UNRAMIFIED_ADIC).        *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 28 theorems of this file are kept.  *)

needs "FLT/flatcond.ml";;
needs "FLT/galrep.ml";;

(* ------------------------------------------------------------------------- *)
(* Matrix actions on level modules. matrix_action a r g is a-linear when r g *)
(* is a matrix over a (MODULE_HOMOMORPHISM_MATRIX_ACTION); ring_matrix_map   *)
(* carries matrices over a to matrices over b (RING_MATRIX_MAP_RING_MATRIX)  *)
(* and is the identity for \x. x (RING_MATRIX_MAP_ID). A ring map f: a -> b  *)
(* with f(I) SUBSET J induces a/I -> b/J (ring_quotient_lift), and the       *)
(* residue map of level modules carries the action of r mod I to that of the *)
(* image of r mod J (MATRIX_ACTION_QUOTIENT_MAP). Over a PID with the        *)
(* descent hypothesis, a flat a^n with any action rho gives a flat b^n for a *)
(* ring map f: a -> b with b finite and a b-linear action rho' compatible    *)
(* with residue_vector n f (FLAT_GALOIS_MODULE_FREE_PUSHFORWARD): b^n is the *)
(* image of the product over the elements j of b of copies of a^n under the  *)
(* sum of j f(x_j), as in flatcond.ml's FLAT_CONDITION_PUSHFORWARD.          *)
(* ------------------------------------------------------------------------- *)

let FLAT_GALOIS_MODULE_FREE_PUSHFORWARD = prove
 (`!(r:R ring) (w:W ring) u n (a:A ring) (b:B ring) (f:A->B) rho rho'.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        ring_homomorphism(a,b) f /\ FINITE(ring_carrier b) /\
        flat_galois_module (r,w) u (FST(free_module a {i | i < n})) rho /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> module_homomorphism b
                   (free_module b {i | i < n},free_module b {i | i < n})
                   (rho' g)) /\
        (!g v. g IN group_carrier(galois_group(r,w) u) /\
               v IN group_carrier(FST(free_module a {i | i < n}))
               ==> residue_vector n f (rho g v) =
                   rho' g (residue_vector n f v))
        ==> flat_galois_module (r,w) u (FST(free_module b {i | i < n}))
              rho'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(ISPECL [`r:R ring`; `w:W ring`; `u:R->W`; `ring_carrier(b:B ring)`;
                 `\j:B. FST(free_module (a:A ring) {i:num | i < n})`;
                 `\j:B. (rho:(W->W)->(num->A)->num->A)`]
    FLAT_GALOIS_MODULE_PRODUCT) THEN
  ASM_REWRITE_TAC[RING_CARRIER_NONEMPTY] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module (a:A ring)
      (FST(free_module (b:B ring) {i:num | i < n}),
       \c. SND(free_module b {i:num | i < n}) ((f:A->B) c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `FST(free_module (b:B ring) {i:num | i < n})`;
                   `SND(free_module (b:B ring) {i:num | i < n})`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j v. j IN ring_carrier b /\
          v IN group_carrier(FST(free_module (a:A ring) {i:num | i < n}))
          ==> SND(free_module b {i:num | i < n}) j
                (residue_vector n (f:A->B) v) IN
              group_carrier(FST(free_module (b:B ring) {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(MATCH_MP MODULE_SMUL_GEN
     (ISPECL [`b:B ring`; `{i:num | i < n}`] MODULE_FREE_MODULE)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
      RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:R`,`:A`; `:W`,`:D`; `:B->num->A`,`:V`;
                          `:num->B`,`:W`]
    FLAT_GALOIS_MODULE_EPIMORPHIC_IMAGE) THEN
  MAP_EVERY EXISTS_TAC
   [`product_group (ring_carrier(b:B ring))
      (\j:B. FST(free_module (a:A ring) {i:num | i < n}))`;
    `\g x. RESTRICTION (ring_carrier(b:B ring))
             (\j:B. (rho:(W->W)->(num->A)->num->A) g ((x:B->num->A) j))`;
    `\x:B->num->A.
       group_sum (FST(free_module (b:B ring) {i:num | i < n})) (ring_carrier b)
         (\j. SND(free_module b {i:num | i < n}) j
                (residue_vector n (f:A->B) (x j)))`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `module_homomorphism (a:A ring)
        (sum_module (ring_carrier(b:B ring))
           (\j:B. free_module a {i:num | i < n}),
         (FST(free_module (b:B ring) {i:num | i < n}),
          \c. SND(free_module b {i:num | i < n}) ((f:A->B) c)))
        (\x. group_sum (FST(free_module b {i:num | i < n})) (ring_carrier b)
               (\j. (\j v. SND(free_module b {i:num | i < n}) j
                             (residue_vector n f v)) j (x j)))`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_SUM THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
      X_GEN_TAC `j:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                     `FST(free_module (b:B ring) {i:num | i < n})`;
                     `SND(free_module (b:B ring) {i:num | i < n})`;
                     `FST(free_module (b:B ring) {i:num | i < n})`;
                     `SND(free_module (b:B ring) {i:num | i < n})`;
                     `SND(free_module (b:B ring) {i:num | i < n}) j`]
        MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
      ASM_SIMP_TAC[PAIR; MODULE_HOMOMORPHISM_SCALAR_GEN;
                   MODULE_FREE_MODULE] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `(\v. SND(free_module (b:B ring) {i:num | i < n}) j
               (residue_vector n (f:A->B) v)) =
        SND(free_module b {i:num | i < n}) j o residue_vector n f`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `(FST(free_module (b:B ring) {i:num | i < n}),
         \c. SND(free_module b {i:num | i < n}) ((f:A->B) c))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; product_module] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `!z i. (!j. j IN ring_carrier b
                 ==> (z:B->num->B) j IN
                     group_carrier
                      (FST(free_module (b:B ring) {i:num | i < n}))) /\
            i < n
            ==> group_sum (FST(free_module b {i:num | i < n}))
                          (ring_carrier b) z i =
                ring_sum b (ring_carrier b) (\j. z j i)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`FST(free_module (b:B ring) {i:num | i < n})`;
                     `ring_additive_group (b:B ring)`; `\x:num->B. x i`;
                     `ring_carrier(b:B ring)`; `z:B->num->B`]
        GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; o_DEF] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; ABELIAN_RING_ADDITIVE_GROUP] THEN
      REWRITE_TAC[FREE_MODULE; ABELIAN_SUM_GROUP;
                  ABELIAN_RING_ADDITIVE_GROUP] THEN
      MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL [`\i:num. ring_additive_group(b:B ring)`;
                     `{i:num | i < n}`; `i:num`]
        GROUP_EPIMORPHISM_SUM_PROJECTION) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[group_epimorphism] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                         "group_homomorphism")) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:num->B` THEN DISCH_TAC THEN
    ABBREV_TAC
     `ind = \j:B. RESTRICTION {i:num | i < n}
                   (\i. if (y:num->B) i = j then ring_1 (a:A ring)
                        else ring_0 a)` THEN
    SUBGOAL_THEN
     `(!j:B. (ind:B->num->A) j IN
             group_carrier(FST(free_module (a:A ring) {i:num | i < n}))) /\
      (!j i. i < n
             ==> (ind:B->num->A) j i =
                 if (y:num->B) i = j then ring_1 a else ring_0 a)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ind" THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM; CARRIER_FREE_MODULE] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      GEN_TAC THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `RESTRICTION (ring_carrier(b:B ring)) (ind:B->num->A)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[PRODUCT_GROUP; RESTRICTION_IN_CARTESIAN_PRODUCT]] THEN
    SUBGOAL_THEN
     `group_sum (FST(free_module (b:B ring) {i:num | i < n})) (ring_carrier b)
        (\j. SND(free_module b {i:num | i < n}) j
               (residue_vector n (f:A->B)
                 (RESTRICTION (ring_carrier b) (ind:B->num->A) j))) =
      group_sum (FST(free_module b {i:num | i < n})) (ring_carrier b)
        (\j. SND(free_module b {i:num | i < n}) j
               (residue_vector n f (ind j)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `{i:num | i < n}` THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(y:num->B) IN
        group_carrier(FST(free_module (b:B ring) {i:num | i < n}))` THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; IN];
      MP_TAC(ISPECL [`FST(free_module (b:B ring) {i:num | i < n})`;
                     `ring_carrier(b:B ring)`;
                     `\j. SND(free_module (b:B ring) {i:num | i < n}) j
                            (residue_vector n (f:A->B) ((ind:B->num->A) j))`]
        GROUP_SUM) THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; IN];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`\j. SND(free_module (b:B ring) {i:num | i < n}) j
             (residue_vector n (f:A->B) ((ind:B->num->A) j))`; `i:num`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_sum:B ring->(B->bool)->(B->B)->B`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE; residue_vector] THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; o_THM] THEN
    SUBGOAL_THEN `(y:num->B) i IN ring_carrier b` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:num->B) IN
        group_carrier(FST(free_module (b:B ring) {i:num | i < n}))` THEN
      ASM_SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum b (ring_carrier b)
        (\j. if j = (y:num->B) i then y i else ring_0 b)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_SUM_DELTA]; ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `(y:num->B) i = j` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th;
                                       MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th ->
        concl th = `ring_homomorphism(a:A ring,b:B ring) f`)) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`s:W->W`; `x:B->num->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j IN ring_carrier b
          ==> (x:B->num->A) j IN
              group_carrier(FST(free_module (a:A ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(x:B->num->A) IN
        group_carrier(product_group (ring_carrier(b:B ring))
                       (\j. FST(free_module (a:A ring) {i:num | i < n})))` THEN
      SIMP_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(free_module (b:B ring) {i:num | i < n})`;
      `FST(free_module (b:B ring) {i:num | i < n})`;
      `(rho':(W->W)->(num->B)->num->B) s`;
      `ring_carrier(b:B ring)`;
      `\j. SND(free_module (b:B ring) {i:num | i < n}) j
             (residue_vector n (f:A->B) ((x:B->num->A) j))`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[FREE_MODULE; ABELIAN_SUM_GROUP; ABELIAN_RING_ADDITIVE_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    SUBGOAL_THEN
     `residue_vector n (f:A->B) ((x:B->num->A) j) IN
      group_carrier(FST(free_module (b:B ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                      FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Hopf orders in function algebras.                                         *)
(* An element of a field w that is integral over a PID r inside w and is a   *)
(* fraction of elements of r lies in r (INTEGRAL_ELEMENT_FRACTION_IN_IMAGE,  *)
(* as a PID is a UFD). For a finite set N on which galois_group(r,w) u acts  *)
(* by bijections act g, the sum over N of an equivariant function with       *)
(* values integral over r lies in u(r)                                       *)
(* (RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE). A subring B of the functions N  *)
(* -> w containing the constants u(r) is finite over a Noetherian r when its *)
(* trace form sum_x f(x) e(x) against a finite family E of functions takes   *)
(* values in u(r) and is nondegenerate on B                                  *)
(* (FINITE_ALGEBRA_FUNCTION_ALGEBRA_TRACE_FORM): f |-> (sum_x f(x) e(x))_e   *)
(* embeds B in the Noetherian r-module r^E. Let r have the descent           *)
(* hypothesis in w, let M be a finite abelian group on which                 *)
(* galois_group(r,w) u acts by group homomorphisms m g, and let B be a       *)
(* subring of the functions M -> w containing the constants u(r), finite     *)
(* over r, Galois-equivariant (f(m g x) = g(f x)), closed under the          *)
(* comultiplication (f(xy) = sum_i f1_i(x) f2_i(y) with all f1_i and f2_i in *)
(* B) and under f(x^-1), and separating the points of M. Then M is a flat    *)
(* Galois module over r (FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA): B is free     *)
(* over r (FINITE_FLAT_ALGEBRA_PID) with a basis of at most CARD M elements  *)
(* (EQUIVARIANT_FUNCTIONS_INDEPENDENT and FUNCTIONS_INDEPENDENT_CARD_LE);    *)
(* the comultiplication, counit and antipode are evaluation at xy, at 1 and  *)
(* at x^-1, the counit landing in r since f(1) is Galois-fixed and integral  *)
(* over r; the Hopf axioms and cocommutativity hold since the evaluations at *)
(* points of M separate B and B (x) B (HOPF_ALGEBRA_SEPARATING_POINTS and    *)
(* HOPF_COCOMMUTATIVE_SEPARATING_POINTS); and the evaluations are all the    *)
(* points (HOPF_POINTS_CARD_LE). The values of the elements of a finite      *)
(* r-algebra of functions are integral over r                                *)
(* (FUNCTION_ALGEBRA_VALUES_INTEGRAL), and over a PID such an algebra has a  *)
(* finite r-basis of functions (FUNCTION_ALGEBRA_BASIS_PID, the argument     *)
(* inside FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA), enumerated as a free basis   *)
(* b_0, ..., b_(n-1) with pointwise independence and spanning                *)
(* (FUNCTION_ALGEBRA_FREE_BASIS_PID; FREE_BASIS_FUNCTION_ALGEBRA turns       *)
(* pointwise basis data into free_basis). If B contains a family spanning    *)
(* all functions N -> w and all its pairings sum_x f(x) g(x) lie in u(r),    *)
(* then B is finite over a Noetherian r and separates points                 *)
(* (FUNCTION_ALGEBRA_SPANNING_FINITE, the shared step of                     *)
(* FLAT_GALOIS_MODULE_OF_PLACE, FLAT_GALOIS_MODULE_DESCENT_EMBEDDING and     *)
(* FLAT_GALOIS_MODULE_UNRAMIFIED). When a free basis b of B over r is also a *)
(* basis of the functions N -> w, the trace of f in B over r is sum_x f(x)   *)
(* (FUNCTION_ALGEBRA_TRACE_SUM, by finflat.ml's                              *)
(* ALGEBRA_TRACE_PRODUCT_RING_FINITE); and if functions d_j dual to the b_j  *)
(* give pairings sum_y d_l(y) sum_x d_j(x) f(xy) in u(r) for every f in B,   *)
(* then B is closed under the comultiplication                               *)
(* (FUNCTION_ALGEBRA_COMULTIPLICATION_DUAL, by finflat.ml's                  *)
(* FUNCTIONS_DUAL_BASIS_EXPANSION at (x,y) |-> f(xy)). Conversely, if M is a *)
(* flat Galois module over r, evaluating the Hopf algebra at the points of M *)
(* gives a ring B of functions with all seven properties                     *)
(* (FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA, with no PID or field            *)
(* hypothesis). For subrings R SUBSET O of w with R a PID with the descent   *)
(* hypothesis, let S be such a ring over O and B its part equivariant for    *)
(* the Galois group of R, finite over R. If every f in S is b + sum_i c_i    *)
(* e_i with b in B, c_i in O and e_i in B (finflat.ml's                      *)
(* EQUIVARIANT_FUNCTION_ALGEBRA_LATTICE), then B is closed under the         *)
(* comultiplication with coefficients in B                                   *)
(* (FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION): an R-basis of B spans S    *)
(* over O, and the coefficients of f(xy) in it are equivariant by            *)
(* EQUIVARIANT_FUNCTIONS_COEFFICIENTS. A Galois group galois_group(k,l) h    *)
(* acting on N at finite level, the automorphisms fixing some finite s       *)
(* SUBSET l acting trivially, has Galois-closed stabilizers                  *)
(* (GALOIS_ACTION_FINITE_LEVEL_CLOSED_STABILIZERS): each stabilizer contains *)
(* the open subgroup fixing s, so it is closed in the Krull topology and is  *)
(* the Galois group of its fixed field. Local flatness then gives global     *)
(* flatness (FLAT_GALOIS_MODULE_OF_PLACE, L1 => global). Let k be Galois     *)
(* over its prime field k0, of characteristic 0, (v,m) a place of k over p,  *)
(* O = v INTER F for the decomposition field F, and M a finite abelian group *)
(* on which the Galois group G of Z_(p) acts by automorphisms at finite      *)
(* level. If M is a flat Galois module over O, let S be its function algebra *)
(* over O (FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA) and B the G-equivariant  *)
(* part of S. For a G-equivariant basis e of the functions M -> k            *)
(* (finflat.ml's EQUIVARIANT_FUNCTIONS_BASIS) the p^t e_i lie in S for some  *)
(* t (EQUIVARIANT_FUNCTIONS_SUBRING_MULTIPLE_FAMILY and                      *)
(* QBAR_DECOMPOSITION_FIELD_DVR), hence in B. For f and g in B the pairings  *)
(* sum_x f(x) g(x) are fixed by G and integral over O, so they lie in v      *)
(* INTER k0 = Z_(p), and since the p^t e_i span, B is finite over Z_(p) and  *)
(* separates points (FUNCTION_ALGEBRA_SPANNING_FINITE). B is closed under    *)
(* the comultiplication (EQUIVARIANT_FUNCTION_ALGEBRA_LATTICE with           *)
(* QBAR_DECOMPOSITION_FIELD_APPROXIMATION, then                              *)
(* FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION) and under f(x^-1). So M is a *)
(* flat Galois module over Z_(p) (FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA). The  *)
(* same works between two fields. Let u: k -> c be a monomorphism, R a       *)
(* subring of k with the descent hypothesis that generates a PID, O a        *)
(* subring of c with u(R) SUBSET O, S a ring of functions M -> c over O      *)
(* closed under the comultiplication, and B a finite R-algebra of the        *)
(* G-equivariant functions f: M -> k with u o f in S, containing all of      *)
(* them. If an equivariant basis e of the functions M -> k lies in B and     *)
(* every s in S is u o b + sum_i c_i (u o e_i) with b in B and c_i in O,     *)
(* then B is closed under the comultiplication                               *)
(* (FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION_EMBEDDING, re-expanding with *)
(* RING_SUM_REEXPAND_HOMOMORPHISM): the coefficients of f(xy) in an R-basis  *)
(* b_j (x) b_l of B (x) B are G-fixed, and their images under u lie in O, by *)
(* the comultiplication of S and the independence of the u o b_j             *)
(* (FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE). Hence flatness descends from c *)
(* to k (FLAT_GALOIS_MODULE_DESCENT_EMBEDDING). Let rc be a domain in c      *)
(* through uc with the descent hypothesis, and L map galois_group(rc,c) uc   *)
(* into G with e(L t x) = t(e x) for a monomorphism e: k -> c. Suppose that  *)
(* e(R) SUBSET uc(rc), that the G-fixed y in k with e y integral over rc lie *)
(* in R, and that for some nonzero pr in R every nonzero element of rc       *)
(* divides a power of e(pr) and uc(rc) = e(R) + e(pr)^n uc(rc) for every n.  *)
(* Then a finite abelian M on which G acts by automorphisms with             *)
(* Galois-closed stabilizers, and which is a flat Galois module over rc for  *)
(* the action through L, is a flat Galois module over R. The proof is that   *)
(* of FLAT_GALOIS_MODULE_OF_PLACE, with the lattice step done in c           *)
(* (finflat.ml's EQUIVARIANT_FUNCTION_ALGEBRA_LATTICE_FRACTIONS) and         *)
(* finiteness and separation again from FUNCTION_ALGEBRA_SPANNING_FINITE.    *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_EQUIVARIANT_INTEGRAL_IN_IMAGE = prove
 (`!r w (u:A->W) (act:(W->W)->X->X) N (f:X->W).
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        FINITE N /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> IMAGE (act g) N = N) /\
        (!x. x IN N ==> integral_element (r,w) u (f x)) /\
        (!g x. g IN group_carrier(galois_group(r,w) u) /\ x IN N
               ==> f(act g x) = g(f x))
        ==> ring_sum w N f IN IMAGE u (ring_carrier r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `!x. x IN N ==> (f:X->W) x IN ring_carrier w` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_FRACTION_IN_IMAGE THEN
  EXISTS_TAC `w:W ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_CLOSED THEN ASM_SIMP_TAC[INTEGRAL_ELEMENT_ADD] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[SYM(MATCH_MP RING_HOMOMORPHISM_0 th)]) THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[RING_0]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_SUM] THEN
  X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(w,w) (g:W->W)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:X->W`; `N:X->bool`] (MATCH_MP RING_HOMOMORPHISM_SUM
    (ASSUME `ring_homomorphism(w:W ring,w) (g:W->W)`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum w N ((f:X->W) o (act:(W->W)->X->X) g)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
      (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`w:W ring`; `(act:(W->W)->X->X) g`; `f:X->W`; `N:X->bool`]
    RING_SUM_IMAGE) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`N:X->bool`; `(act:(W->W)->X->X) g`]
      SURJECTIVE_IFF_INJECTIVE) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `IMAGE ((act:(W->W)->X->X) g) N = N` THEN SET_TAC[];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

let FUNCTION_ALGEBRA_VALUES_INTEGRAL = prove
 (`!r w (u:A->W) (N:X->bool) S f x.
        S subring_of product_ring N (\x. w) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) S)
                       (\a. RESTRICTION N (\x. u a)) /\
        f IN S /\ x IN N
        ==> integral_element (r,w) u (f x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `sg = subring_generated (product_ring N (\x:X. (w:W ring))) S` THEN
  SUBGOAL_THEN `ring_carrier sg = (S:(X->W)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [finite_algebra]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN th]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(X->W)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `integral_element (r,sg) (\a. RESTRICTION N (\x:X. (u:A->W) a)) f`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_SPAN THEN EXISTS_TAC `b:(X->W)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(S:(X->W)->bool) = ring_carrier sg` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN UNDISCH_TAC `(f:X->W) IN S` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sg:(X->W) ring`; `w:W ring`;
    `\a. RESTRICTION N (\x:X. (u:A->W) a)`; `\f:X->W. f x`;
    `f:X->W`] INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "sg" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    MP_TAC(ISPECL [`\x:X. (w:W ring)`; `N:X->bool`; `x:X`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    BETA_TAC THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION]]);;

let FUNCTION_ALGEBRA_BASIS_PID = prove
 (`!r w (u:A->W) (N:X->bool) B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        B subring_of product_ring N (\x. w) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) B)
                       (\a. RESTRICTION N (\x. u a))
        ==> ?b. FINITE b /\ b SUBSET B /\
                (!c. (!f. f IN b ==> c f IN ring_carrier r) /\
                     (!x. x IN N
                          ==> ring_sum w b (\f. ring_mul w (u(c f)) (f x)) =
                              ring_0 w)
                     ==> !f. f IN b ==> c f = ring_0 r) /\
                (!f. f IN B
                     ==> ?c. (!g. g IN b ==> c g IN ring_carrier r) /\
                             !x. x IN N
                                 ==> f x = ring_sum w b
                                             (\g. ring_mul w (u(c g)) (g x)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = product_ring N (\x:X. (w:W ring))` THEN
  ABBREV_TAC `sg = subring_generated P (B:(X->W)->bool)` THEN
  ABBREV_TAC `h = \a:A. RESTRICTION N (\x:X. (u:A->W) a)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [finite_algebra])
  THEN
  SUBGOAL_THEN `ring_carrier sg = (B:(X->W)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:X->W. f IN B
             ==> f IN EXTENSIONAL N /\ !x. x IN N ==> f x IN ring_carrier w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `B subring_of (P:(X->W) ring)` THEN
    EXPAND_TAC "P" THEN
    REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IN_CARTESIAN_PRODUCT] THEN
    SMT_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN B /\ x IN N ==> (f:X->W) x IN ring_carrier w`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN N ==> ring_homomorphism(sg,w) (\f:X->W. f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`\x:X. (w:W ring)`; `N:X->bool`; `x:X`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r ==> (h:A->X->W) a IN B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_carrier sg = (B:(X->W)->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN N ==> (h:A->X->W) a x = u a`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN N ==> (ring_0 sg:X->W) x = ring_0 w`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
     (MATCH_MP (ASSUME `!x. x IN N ==> ring_homomorphism(sg,w)
                                          (\f:X->W. f x)`)
               (ASSUME `(x:X) IN N`))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a f x. a IN ring_carrier r /\ f IN B /\ x IN N
            ==> ring_mul sg ((h:A->X->W) a) f x = ring_mul w (u a) (f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(h:A->X->W) a`; `f:X->W`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP (ASSUME `!x. x IN N ==> ring_homomorphism(sg,w)
                                            (\f:X->W. f x)`)
                 (ASSUME `(x:X) IN N`)))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `flat_algebra (r:A ring,sg:(X->W) ring) h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[flat_algebra] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,sg:(X->W) ring) h`]
      FLAT_MODULE_PID) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN
    X_GEN_TAC `f:X->W` THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `N:X->bool` THEN
      SUBGOAL_THEN `(ring_0 sg:X->W) IN B` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_carrier sg = (B:(X->W)->bool)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_0];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:X` o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)))) THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(u:A->W) a IN ring_carrier w` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `a:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(ring_0 sg:X->W) IN B` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_carrier sg = (B:(X->W)->bool)` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_0];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1(r:A ring)` THEN
      ASM_SIMP_TAC[RING_1; INTEGRAL_DOMAIN_NONTRIVIAL] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      UNDISCH_TAC `ring_carrier sg = (B:(X->W)->bool)` THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `sg:(X->W) ring`; `h:A->X->W`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(X->W)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `sg:(X->W) ring`; `h:A->X->W`; `b:(X->W)->bool`]
    MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:(X->W)->bool) SUBSET B` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_spanning (r:A ring,sg:(X->W) ring) h b` THEN
    ASM_SIMP_TAC[ring_spanning];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g:X->W. g IN b ==> g IN B` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `b:(X->W)->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c x. (!g. g IN b ==> c g IN ring_carrier r) /\ x IN N
          ==> ring_sum sg b (\g. ring_mul sg ((h:A->X->W)(c g)) g) x =
              ring_sum w b (\g:X->W. ring_mul w ((u:A->W)(c g)) (g x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\g. ring_mul sg ((h:A->X->W)((c:(X->W)->A) g)) g`;
                   `b:(X->W)->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (MATCH_MP (ASSUME `!x. x IN N ==> ring_homomorphism(sg,w)
                                            (\f:X->W. f x)`)
                 (ASSUME `(x:X) IN N`)))) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `g:X->W` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:X->W` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:(X->W)->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_0 (sg:(X->W) ring)`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `N:X->bool` THEN
    SUBGOAL_THEN
     `ring_sum sg b (\g. ring_mul sg ((h:A->X->W)((c:(X->W)->A) g)) g) IN B /\
      (ring_0 sg:X->W) IN B`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_carrier sg = (B:(X->W)->bool)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM; RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:X->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:X->W) IN ring_span (r:A ring,sg) (h:A->X->W) b`
  MP_TAC THENL
   [UNDISCH_TAC `ring_spanning (r:A ring,sg:(X->W) ring) h b` THEN
    ASM_SIMP_TAC[ring_spanning];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->X->W`; `r:A ring`; `sg:(X->W) ring`;
                 `b:(X->W)->bool`] RING_SPAN_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:(X->W)->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[]);;

let FUNCTION_ALGEBRA_FREE_BASIS_PID = prove
 (`!r w (u:A->W) (N:X->bool) B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\ FINITE N /\
        B subring_of product_ring N (\x. w) /\
        (!a. a IN ring_carrier r ==> RESTRICTION N (\x. u a) IN B) /\
        finite_algebra (r,subring_generated (product_ring N (\x. w)) B)
                       (\a. RESTRICTION N (\x. u a))
        ==> ?n b. (!i. i < n ==> b i IN B) /\
                  (!c. (!i. i < n ==> c i IN ring_carrier r) /\
                       (!x. x IN N
                            ==> ring_sum w {i:num | i < n}
                                  (\i. ring_mul w (u(c i)) (b i x)) =
                                ring_0 w)
                       ==> !i. i < n ==> c i = ring_0 r) /\
                  (!f. f IN B
                       ==> ?c. (!i. i < n ==> c i IN ring_carrier r) /\
                               !x. x IN N
                                   ==> f x =
                                       ring_sum w {i:num | i < n}
                                        (\i. ring_mul w (u(c i)) (b i x))) /\
                  free_basis
                   (r,subring_generated (product_ring N (\x. w)) B)
                   (\a. RESTRICTION N (\x. u a)) n b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `N:X->bool`;
                 `B:(X->W)->bool`] FUNCTION_ALGEBRA_BASIS_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(X->W)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`bs:(X->W)->bool`; `CARD(bs:(X->W)->bool)`]
    HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  ABBREV_TAC `n = CARD(bs:(X->W)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->X->W` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j. i < n /\ j < n /\ (b:num->X->W) i = b j ==> i = j`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (b:num->X->W) {i | i < n} = bs` MP_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN(SUBST_ALL_TAC o SYM)] THEN
  SUBGOAL_THEN
   `!h:(X->W)->W. ring_sum w (IMAGE (b:num->X->W) {i | i < n}) h =
                  ring_sum w {i | i < n} (\i. h(b i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (b:num->X->W) i IN B` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (b:num->X->W) {i | i < n} SUBSET B` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n ==> (@i. i < n /\ (b:num->X->W) i = b j) = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!i j. i < n /\ j < n /\ (b:num->X->W) i = b j ==> i = j`)) THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> c i IN ring_carrier r) /\
        (!x. x IN N
             ==> ring_sum w {i:num | i < n}
                   (\i. ring_mul w ((u:A->W)(c i)) ((b:num->X->W) i x)) =
                 ring_0 w)
        ==> !i. i < n ==> c i = ring_0 r`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      SPEC `\f:X->W. (c:num->A)(@i. i < n /\ (b:num->X->W) i = f)` o
      check (fun th -> is_forall(concl th) &&
        is_imp(snd(dest_forall(concl th))) &&
        is_forall(rand(snd(dest_forall(concl th)))) &&
        not(is_exists(rand(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        X_GEN_TAC `x:X` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
         [SYM(MATCH_MP th (ASSUME `(x:X) IN N`))]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN B
        ==> ?c. (!i. i < n ==> c i IN ring_carrier r) /\
                !x. x IN N
                    ==> f x =
                        ring_sum w {i:num | i < n}
                         (\i. ring_mul w ((u:A->W)(c i))
                               ((b:num->X->W) i x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:X->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:X->W) IN B`) o
      check (fun th -> is_forall(concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(X->W)->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. (c:(X->W)->A)((b:num->X->W) i)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `b:num->X->W`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FREE_BASIS_FUNCTION_ALGEBRA THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
  FIRST_ASSUM ACCEPT_TAC);;

let FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA = prove
 (`!r w (u:A->W) (M:V group) m B.
        PID r /\ field w /\ ring_monomorphism(r,w) u /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier(galois_group(r,w) u) ==> g y = y)
             ==> ?p q. p IN ring_carrier r /\ q IN ring_carrier r /\
                       ~(q = ring_0 r) /\ ring_mul w (u q) y = u p) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        (!g. g IN group_carrier(galois_group(r,w) u)
             ==> group_homomorphism (M,M) (m g)) /\
        B subring_of product_ring (group_carrier M) (\x. w) /\
        (!a. a IN ring_carrier r
             ==> RESTRICTION (group_carrier M) (\x. u a) IN B) /\
        finite_algebra
         (r,subring_generated (product_ring (group_carrier M) (\x. w)) B)
         (\a. RESTRICTION (group_carrier M) (\x. u a)) /\
        (!f g x. f IN B /\ g IN group_carrier(galois_group(r,w) u) /\
                 x IN group_carrier M
                 ==> f(m g x) = g(f x)) /\
        (!f. f IN B
             ==> ?(n:num) f1 f2.
                   (!i. i < n ==> f1 i IN B /\ f2 i IN B) /\
                   !x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> f(group_mul M x y) =
                             ring_sum w {i:num | i < n}
                               (\i. ring_mul w (f1 i x) (f2 i y))) /\
        (!f. f IN B
             ==> RESTRICTION (group_carrier M) (\x. f(group_inv M x)) IN B) /\
        (!x y. x IN group_carrier M /\ y IN group_carrier M /\
               (!f. f IN B ==> f x = f y)
               ==> x = y)
        ==> flat_galois_module (r,w) u M m`,
  let DCHAR_TAC =
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = rand(snd(strip_forall(concl th))) in
       is_eq c && is_comb(lhs c) &&
       rator(lhs c) = `d:(V->W)->((V->W)#(V->W)->A)->bool`))) in
  let LIFT_TAC =
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `(x:V) IN group_carrier M`)
            (ASSUME `(y:V) IN group_carrier M`)))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_homomorphism")) (concl th))) in
  let POINTWISE_TAC i =
    FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(i(MATCH_MP th
      (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`))))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "RESTRICTION")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_mul")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_add")) (concl th))) in
  let DPROP_TAC =
    FIRST_ASSUM((fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(g:V->W) IN B`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t ->
          t = `d:(V->W)->((V->W)#(V->W)->A)->bool`)) (concl th) &&
        not(is_eq(rand(snd(strip_forall(concl th))))))) THEN
    REPEAT STRIP_TAC in
  let ECHAR_TAC =
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = rand(snd(strip_forall(concl th))) in
       is_eq c && is_comb(lhs c) && rator(lhs c) = `e:(V->W)->A`))) in
  let EPROP_TAC tm =
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME tm))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> t = `e:(V->W)->A`)) (concl th) &&
        not(is_imp(rand(snd(strip_forall(concl th))))))) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC `P = product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
  ABBREV_TAC `s = subring_generated (P:(V->W) ring) B` THEN
  ABBREV_TAC `h = \a:A. RESTRICTION (group_carrier M) (\x:V. (u:A->W) a)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `ev = \x:V. RESTRICTION B (\f:V->W. f x)` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `ring_carrier(s:(V->W) ring) = B` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `B SUBSET ring_carrier(P:(V->W) ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,s:(V->W) ring) h` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                 FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
      EXPAND_TAC "h" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION; ETA_AX];
      EXPAND_TAC "h" THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (ev:V->(V->W)->W) x IN
            hopf_points (r:A ring,s,w) (h,u:A->W)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `\f:V->W. f x` THEN
      ASM_SIMP_TAC[RESTRICTION] THEN EXPAND_TAC "s" THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      EXPAND_TAC "P" THEN
      MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier(M:V group)`; `x:V`]
        RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M /\
          (ev:V->(V->W)->W) x = ev y
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `f:V->W` o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      rator(lhs(concl th)) = `ev:V->(V->W)->W`)) THEN
    EXPAND_TAC "ev" THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f g. f IN B /\ g IN B
          ==> ring_mul (s:(V->W) ring) f g =
              RESTRICTION (group_carrier M) (\x:V. ring_mul w (f x) (g x)) /\
              ring_add s f g =
              RESTRICTION (group_carrier M) (\x:V. ring_add w (f x) (g x))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBRING_GENERATED; PRODUCT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_0 (s:(V->W) ring) = RESTRICTION (group_carrier M) (\x:V. ring_0 w) /\
    ring_1 s = RESTRICTION (group_carrier M) (\x:V. ring_1 w)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBRING_GENERATED; PRODUCT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:V->W. f IN B
             ==> EXTENSIONAL (group_carrier M) f /\
                 !x. x IN group_carrier M ==> f x IN ring_carrier w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:V->W) IN ring_carrier(P:(V->W) ring)` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "P" THEN
    REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
    MESON_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `flat_algebra (r:A ring,s:(V->W) ring) h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[flat_algebra] THEN
    MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:(V->W) ring) h`]
      FLAT_MODULE_PID) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[algebra_module; module_torsion; FST; RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN
    X_GEN_TAC `f:V->W` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->V->W) a IN B` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`; `a:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul (s:(V->W) ring) ((h:A->V->W) a) f =
        RESTRICTION (group_carrier M) (\x:V. ring_0 (w:W ring))` THEN
      ASM_SIMP_TAC[RESTRICTION_EXTENSION] THEN EXPAND_TAC "h" THEN
      ASM_SIMP_TAC[RESTRICTION] THEN DISCH_TAC THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN
      EXISTS_TAC `group_carrier(M:V group)` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; MESON[IN]
       `!s (f:V->W). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(u:A->W) a IN ring_carrier w` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_0 (w:W ring)) IN B`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_0 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_0 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_0) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1(r:A ring)` THEN
      SUBGOAL_THEN `(h:A->V->W) (ring_1 r) IN B` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_1; RESTRICTION_EXTENSION] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_NONTRIVIAL];
        EXPAND_TAC "h" THEN
        ASM_SIMP_TAC[RESTRICTION; RING_MUL_RZERO; RING_1;
                     MATCH_MP RING_HOMOMORPHISM_1
                      (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `h:A->V->W`]
    FINITE_FLAT_ALGEBRA_PID) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(V->W)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `h:A->V->W`; `b:(V->W)->bool`]
    MODULE_BASIS_ALGEBRA_MODULE_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:(V->W)->bool) SUBSET B` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_spanning (r:A ring,s:(V->W) ring) h b` THEN
    ASM_SIMP_TAC[ring_spanning];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier M /\ z IN B
          ==> (ev:V->(V->W)->W) x z = z x`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ring_homomorphism(s:(V->W) ring,w:W ring)
              ((ev:V->(V->W)->W) x) /\
            !a. a IN ring_carrier r ==> ev x ((h:A->V->W) a) = (u:A->W) a`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hopf_points")) (concl th))) THEN
    ASM_REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!f. f IN b ==> c f IN ring_carrier r) /\
        (!x. x IN group_carrier M
             ==> ring_sum w b (\f:V->W. ring_mul w ((u:A->W)(c f)) (f x)) =
                 ring_0 w)
        ==> !f. f IN b ==> c f = ring_0 (r:A ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:(V->W)->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `s:(V->W) ring`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_sum")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!f. f IN b
          ==> ring_mul (s:(V->W) ring) ((h:A->V->W)((c:(V->W)->A) f)) f IN B`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->V->W)((c:(V->W)->A) f) IN B /\ f IN B`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ASM SET_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`s:(V->W) ring`; `(h:A->V->W)((c:(V->W)->A) f)`;
                     `f:V->W`] RING_MUL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `z = ring_sum (s:(V->W) ring) b
            (\f. ring_mul s ((h:A->V->W)((c:(V->W)->A) f)) f)` THEN
    SUBGOAL_THEN `(z:V->W) IN B` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN
      MP_TAC(ISPECL [`s:(V->W) ring`; `b:(V->W)->bool`;
                     `\f. ring_mul (s:(V->W) ring)
                            ((h:A->V->W)((c:(V->W)->A) f)) f`] RING_SUM) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(M:V group)` THEN
    FIRST_ASSUM((fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(z:V->W) IN B`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL; MESON[IN]
     `!s (f:V->W). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(z:V->W) x = (ev:V->(V->W)->W) x z` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_homomorphism")) (concl th))) THEN
    EXPAND_TAC "z" THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM((fun th ->
      GEN_REWRITE_TAC RAND_CONV
       [SYM(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))]) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_var t && fst(dest_var t) = "c"))
          (concl th))) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(h:A->V->W)((c:(V->W)->A) f) IN B /\ f IN B`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ASM SET_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r:A ring,w:W ring) u) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(r:A ring,w:W ring) u)
        ==> IMAGE ((m:(W->W)->V->V) g) (group_carrier M) = group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:V` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `inverse g IN group_carrier(galois_group(r:A ring,w:W ring) u)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GALOIS_GROUP_INVERSE]; ALL_TAC] THEN
    EXISTS_TAC `(m:(W->W)->V->V) (inverse g) y` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(strip_forall(concl th)) in
       is_imp b && is_eq(rand b) && is_var(lhs(rand b)) &&
       type_of(lhs(rand b)) = `:V` &&
       can (find_term (fun t -> t = `B:(V->W)->bool`)) b))) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o check (fun th ->
      concl th =
      `(g:W->W) IN group_carrier(galois_group(r:A ring,w:W ring) u)`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_INVERSES th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(b:(V->W)->bool) <= CARD(group_carrier(M:V group))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `w:W ring`; `u:A->W`;
                   `group_carrier(galois_group(r:A ring,w:W ring) u)`;
                   `m:(W->W)->V->V`; `group_carrier(M:V group)`;
                   `\(i:V->W) (x:V). i x`; `b:(V->W)->bool`]
      EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
        REWRITE_TAC[GSYM ring_automorphism] THEN
        FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
        MAP_EVERY X_GEN_TAC [`i:V->W`; `x:V`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(i:V->W) IN B` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM((fun th ->
          MP_TAC(MATCH_MP th (ASSUME `(i:V->W) IN B`))) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(i:V->W) IN B` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[]];
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`w:W ring`; `\(i:V->W) (x:V). i x`;
                           `b:(V->W)->bool`; `group_carrier(M:V group)`]
        FUNCTIONS_INDEPENDENT_CARD_LE) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`i:V->W`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:V->W) IN B` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(i:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> ring_homomorphism(tensor_ring (r,s,s) (h:A->V->W,h),w:W ring)
                (tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                   ((ev:V->(V->W)->W) x,ev y)) /\
              (!f. f IN B
                   ==> tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y)
                         (tensor_ring_inl (r,s,s) (h,h) f) = f x) /\
              (!f. f IN B
                   ==> tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y)
                         (tensor_ring_inr (r,s,s) (h,h) f) = f y)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(y:V) IN group_carrier M`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_points")) (concl th))) THEN
    REWRITE_TAC[IN_HOPF_POINTS] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`; `w:W ring`;
                   `h:A->V->W`; `h:A->V->W`; `u:A->W`;
                   `(ev:V->(V->W)->W) x`; `(ev:V->(V->W)->W) y`]
      TENSOR_RING_LIFT) THEN
    ASM_REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z'. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
           z' IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
           (!x y. x IN group_carrier M /\ y IN group_carrier M
                  ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                        ((ev:V->(V->W)->W) x,ev y) z =
                      tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y) z')
           ==> z = z'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`; `w:W ring`;
                   `h:A->V->W`; `h:A->V->W`; `u:A->W`; `b:(V->W)->bool`;
                   `b:(V->W)->bool`;
                   `IMAGE (ev:V->(V->W)->W) (group_carrier M)`;
                   `IMAGE (ev:V->(V->W)->W) (group_carrier M)`]
      TENSOR_RING_POINTS_SEPARATE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      MP_TAC(ISPECL [`ev:V->(V->W)->W`; `group_carrier(M:V group)`]
        CARD_IMAGE_INJ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> ((ev:V->(V->W)->W) x = ev y <=> x = y)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z z'. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
           z' IN ring_carrier(tensor_ring (r,s,s) (h,h)) /\
           (!x y. x IN group_carrier M /\ y IN group_carrier M
                  ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                        ((ev:V->(V->W)->W) x,ev y) z =
                      tensor_ring_lift (r,s,s,w) (h,h,u) (ev x,ev y) z')
           ==> ring_sub (tensor_ring (r,s,s) (h,h)) z z' =
               ring_0 (tensor_ring (r,s,s) (h,h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_forall c &&
    (let b = snd(strip_forall c) in
     is_imp b &&
     (let q = rand b in
      (is_eq q && is_var(lhs q)) ||
      (is_forall q &&
       (let q' = snd(strip_forall q) in
        is_imp q' && is_eq(rand q') && is_comb(lhs(rand q')) &&
        is_var(rator(lhs(rand q')))))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`;
                 `h:A->V->W`; `h:A->V->W`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `s:(V->W) ring`;
                 `h:A->V->W`; `h:A->V->W`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!f. f IN B
        ==> ?z. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
                !x y. x IN group_carrier M /\ y IN group_carrier M
                      ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                            ((ev:V->(V->W)->W) x,ev y) z =
                          f(group_mul M x y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_mul")) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `f1:num->V->W`; `f2:num->V->W`] THEN
    STRIP_TAC THEN
    EXISTS_TAC
     `ring_sum (tensor_ring (r,s,s) (h:A->V->W,h)) {i | i < n}
        (\i. ring_mul (tensor_ring (r,s,s) (h,h))
               (tensor_ring_inl (r,s,s) (h,h) ((f1:num->V->W) i))
               (tensor_ring_inr (r,s,s) (h,h) ((f2:num->V->W) i)))` THEN
    REWRITE_TAC[RING_SUM] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `(x:V) IN group_carrier M`)
            (ASSUME `(y:V) IN group_carrier M`)))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_mul")) (concl th)))) THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> tensor_ring_inl (r,s,s) (h:A->V->W,h) ((f1:num->V->W) i) IN
              ring_carrier(tensor_ring (r,s,s) (h,h)) /\
              tensor_ring_inr (r,s,s) (h,h) ((f2:num->V->W) i) IN
              ring_carrier(tensor_ring (r,s,s) (h,h))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:(V->W) ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM th) o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `d = \f:V->W. @z. z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
          !x y. x IN group_carrier M /\ y IN group_carrier M
                ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                      ((ev:V->(V->W)->W) x,ev y) z =
                    f(group_mul M x y)` THEN
  SUBGOAL_THEN
   `!f. f IN B
        ==> (d:(V->W)->((V->W)#(V->W)->A)->bool) f IN
            ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
            !x y. x IN group_carrier M /\ y IN group_carrier M
                  ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                        ((ev:V->(V->W)->W) x,ev y) (d f) =
                      f(group_mul M x y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN EXPAND_TAC "d" THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM((fun th -> ACCEPT_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(strip_forall(concl th)))) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "tensor_ring_lift")) (concl th)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. f IN B /\ z IN ring_carrier(tensor_ring (r,s,s) (h:A->V->W,h)) /\
          (!x y. x IN group_carrier M /\ y IN group_carrier M
                 ==> tensor_ring_lift (r,s,s,w) (h,h,u:A->W)
                       ((ev:V->(V->W)->W) x,ev y) z =
                     f(group_mul M x y))
          ==> (d:(V->W)->((V->W)#(V->W)->A)->bool) f = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`tensor_ring (r,s,s) (h:A->V->W,h)`;
                   `(d:(V->W)->((V->W)#(V->W)->A)->bool) f`;
                   `z:((V->W)#(V->W)->A)->bool`]
      RING_SUB_EQ_0) THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t ->
          t = `d:(V->W)->((V->W)#(V->W)->A)->bool`)) (concl th) &&
        not(is_exists(rand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_sub")) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier (M:V group) /\ y IN group_carrier M
          ==> group_mul M x y IN group_carrier M`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,tensor_ring (r,s,s) (h:A->V->W,h))
      (h,tensor_ring_inl (r,s,s) (h,h) o h)
      (d:(V->W)->((V->W)#(V->W)->A)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    REPEAT CONJ_TAC THENL
     [DCHAR_TAC THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_1];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      DPROP_TAC THEN DCHAR_TAC THEN REPEAT CONJ_TAC THENL
       [POINTWISE_TAC CONJUNCT2 THEN
        MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_ADD) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_ADD];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      DPROP_TAC THEN DCHAR_TAC THEN REPEAT CONJ_TAC THENL
       [POINTWISE_TAC CONJUNCT1 THEN
        MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_MUL) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
        ASM_SIMP_TAC[RESTRICTION]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->V->W) a IN B` ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      DCHAR_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `s:(V->W) ring` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN LIFT_TAC THEN
        ASM_SIMP_TAC[] THEN EXPAND_TAC "h" THEN ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id M IN group_carrier(M:V group)` ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `group_id M IN group_carrier(M:V group)`))) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_homomorphism")) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "tensor_ring_lift")) (concl th)))) THEN
  SUBGOAL_THEN `!y:V->W. y IN b ==> y IN B` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o GEN_REWRITE_RULE I [SUBSET] o check (fun th ->
      concl th = `(b:(V->W)->bool) SUBSET B`));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN B
        ==> ?c. (!y. y IN b ==> c y IN ring_carrier r) /\
                (z:V->W)(group_id M) =
                ring_sum w b (\y. ring_mul w ((u:A->W)(c y)) (y(group_id M)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V->W` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `w:W ring`; `h:A->V->W`;
                   `u:A->W`; `b:(V->W)->bool`; `z:V->W`]
      HOPF_POINTS_SPANNING_EXPANSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:(V->W)->A` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `z:V->W`)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(ev:V->(V->W)->W)(group_id M)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "hopf_points")) (concl th) &&
        can (find_term (fun t -> t = `z:V->W`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ev:V->(V->W)->W)(group_id M) z = (z:V->W)(group_id M)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `y:V->W` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC]  THEN
  SUBGOAL_THEN
   `!f. f IN B ==> (f:V->W)(group_id M) IN IMAGE (u:A->W) (ring_carrier r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_FRACTION_IN_IMAGE THEN
    EXISTS_TAC `w:W ring` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:V->W)(group_id M) IN ring_carrier w` ASSUME_TAC THENL
     [FIRST_ASSUM((fun th -> MP_TAC(MATCH_MP th (ASSUME `(f:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(strip_forall(concl th)))) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "galois_group")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`f:V->W`; `g:W->W`; `group_id M:V`] o
        check (fun th -> is_forall(concl th) &&
          length(fst(strip_forall(concl th))) = 3 &&
          can (find_term (fun t -> t = `m:(W->W)->V->V`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:W->W` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_homomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID);
      ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:V->W`,`:K`] INTEGRAL_ELEMENT_FINITE_MODULE) THEN
    MAP_EVERY EXISTS_TAC [`b:(V->W)->bool`; `\q:V->W. q(group_id M)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:V->W) IN B` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:V->W) IN B`))) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_1(s:(V->W) ring)` o check (fun th ->
        is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))) &&
        can (find_term (fun t -> t = `b:(V->W)->bool`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
      (fun th -> REWRITE_TAC[th]) THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION];
      X_GEN_TAC `j:V->W` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j:V->W) IN B` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul (s:(V->W) ring) f j` o
        check (fun th -> is_forall(concl th) &&
          is_exists(rand(snd(strip_forall(concl th)))) &&
          can (find_term (fun t -> t = `b:(V->W)->bool`)) (concl th))) THEN
      SUBGOAL_THEN `ring_mul (s:(V->W) ring) f j IN B` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `j:V->W`] RING_MUL) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(j:V->W) IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = \f:V->W. @a. a IN ring_carrier r /\ (u:A->W) a = f(group_id M)` THEN
  SUBGOAL_THEN
   `!f:V->W. f IN B
             ==> (e:(V->W)->A) f IN ring_carrier r /\
                 (u:A->W)(e f) = f(group_id M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN EXPAND_TAC "e" THEN
    CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:V->W) IN B`) o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "IMAGE"))
        (concl th))) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f a. f IN B /\ a IN ring_carrier r /\ (u:A->W) a = f(group_id M)
          ==> (e:(V->W)->A) f = a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `e:(V->W)->A`)) (concl th) &&
        not(is_imp(rand(snd(strip_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,r) (h:A->V->W,(\x:A. x)) (e:(V->W)->A)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [ECHAR_TAC THEN REWRITE_TAC[RING_1] THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      EPROP_TAC `(f:V->W) IN B` THEN EPROP_TAC `(g:V->W) IN B` THEN
      ECHAR_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
      POINTWISE_TAC CONJUNCT2 THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_ADD) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
          (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
          (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "RESTRICTION")) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ring_add")) (concl th))) THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      EPROP_TAC `(f:V->W) IN B` THEN EPROP_TAC `(g:V->W) IN B` THEN
      ECHAR_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
      POINTWISE_TAC CONJUNCT1 THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`s:(V->W) ring`; `f:V->W`; `g:V->W`] RING_MUL) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(r:A ring,w:W ring) u`)] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
          (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "RESTRICTION")) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "ring_add")) (concl th))) THEN
        ASM_REWRITE_TAC[RESTRICTION]];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN ECHAR_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "h" THEN ASM_SIMP_TAC[];
        EXPAND_TAC "h" THEN ASM_SIMP_TAC[RESTRICTION]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `i = \f:V->W. RESTRICTION (group_carrier M) (\x. f(group_inv M x))` THEN
  SUBGOAL_THEN `!f:V->W. f IN B ==> (i:(V->W)->V->W) f IN B` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> group_inv M x IN group_carrier(M:V group)`
  ASSUME_TAC THENL [SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `algebra_homomorphism (r,s,s) (h:A->V->W,h) (i:(V->W)->V->W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM] THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `RESTRICTION (group_carrier M) (\x:V. ring_1(w:W ring)) IN B`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_1 (s:(V->W) ring) =
          RESTRICTION (group_carrier M) (\x:V. ring_1 (w:W ring))` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC(ISPEC `s:(V->W) ring` RING_1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:(V->W)->V->W) f IN B /\ i g IN B` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
        (CONJ (ASSUME `(i:(V->W)->V->W) f IN B`)
              (ASSUME `(i:(V->W)->V->W) g IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      MAP_EVERY X_GEN_TAC [`f:V->W`; `g:V->W`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:(V->W)->V->W) f IN B /\ i g IN B` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(i:(V->W)->V->W) f IN B`)
              (ASSUME `(i:(V->W)->V->W) g IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[CONJUNCT1(MATCH_MP th
        (CONJ (ASSUME `(f:V->W) IN B`) (ASSUME `(g:V->W) IN B`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "RESTRICTION")) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_add")) (concl th))) THEN
      EXPAND_TAC "i" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      EXPAND_TAC "i" THEN EXPAND_TAC "h" THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> hopf_conv (r,s,w) (h:A->V->W,u:A->W)
                (d:(V->W)->((V->W)#(V->W)->A)->bool)
                ((ev:V->(V->W)->W) x) (ev y) =
              ev (group_mul M x y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[hopf_conv] THEN
    EXPAND_TAC "ev" THEN REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(f:V->W) IN B`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t ->
          t = `d:(V->W)->((V->W)#(V->W)->A)->bool`)) (concl th) &&
        not(is_eq(rand(snd(strip_forall(concl th))))))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:V`; `y:V`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t ->
        t = `(d:(V->W)->((V->W)#(V->W)->A)->bool) f`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ev" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> (!f. f IN B
                 ==> ((u:A->W) o (e:(V->W)->A)) f =
                     (ev:V->(V->W)->W) (group_id M) f) /\
            (!f. f IN B
                 ==> (ev z o (i:(V->W)->V->W)) f = ev (group_inv M z) f)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THENL
     [EPROP_TAC `(f:V->W) IN B` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `(i:(V->W)->V->W) f IN B` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "i" THEN ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier M
        ==> hopf_conv (r,s,w) (h:A->V->W,u:A->W)
              (d:(V->W)->((V->W)#(V->W)->A)->bool)
              ((u:A->W) o (e:(V->W)->A)) ((ev:V->(V->W)->W) z) = ev z /\
            hopf_conv (r,s,w) (h,u) d (ev z) (u o e) = ev z /\
            hopf_conv (r,s,w) (h,u) d (ev z o (i:(V->W)->V->W)) (ev z) =
            ev (group_id M) /\
            hopf_conv (r,s,w) (h,u) d (ev z) (ev z o i) = ev (group_id M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:V` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(z:V) IN group_carrier M`))) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> t = `i:(V->W)->V->W`)) (concl th) &&
        can (find_term (fun t -> t = `e:(V->W)->A`)) (concl th))) THEN
    SUBGOAL_THEN
     `hopf_conv (r,s,w) (h:A->V->W,u:A->W)
        (d:(V->W)->((V->W)#(V->W)->A)->bool) ((u:A->W) o (e:(V->W)->A)) =
      hopf_conv (r,s,w) (h,u) d ((ev:V->(V->W)->W) (group_id M)) /\
      (!q. hopf_conv (r,s,w) (h,u) d q (u o e) =
           hopf_conv (r,s,w) (h,u) d q (ev (group_id M))) /\
      hopf_conv (r,s,w) (h,u) d (ev z o (i:(V->W)->V->W)) =
      hopf_conv (r,s,w) (h,u) d (ev (group_inv M z)) /\
      (!q. hopf_conv (r,s,w) (h,u) d q (ev z o i) =
           hopf_conv (r,s,w) (h,u) d q (ev (group_inv M z)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      (GEN_TAC ORELSE (GEN_REWRITE_TAC I [FUN_EQ_THM] THEN GEN_TAC)) THEN
      MATCH_MP_TAC HOPF_CONV_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RID;
                 GROUP_MUL_LINV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (ev:V->(V->W)->W) (group_carrier M)) = CARD(group_carrier M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hopf_algebra (r,s) (h:A->V->W) (d,e,i)` ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_ALGEBRA_SEPARATING_POINTS THEN
    MAP_EVERY EXISTS_TAC
     [`w:W ring`; `u:A->W`; `b:(V->W)->bool`;
      `IMAGE (ev:V->(V->W)->W) (group_carrier M)`] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
                    RIGHT_FORALL_IMP_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `z:V` THEN DISCH_TAC THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(z:V) IN group_carrier M`)]) o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "hopf_conv")) (concl th) &&
          can (find_term (fun t -> t = `i:(V->W)->V->W`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      X_GEN_TAC `z:V` THEN DISCH_TAC THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_cocommutative (r,s) (h:A->V->W)
      (d:(V->W)->((V->W)#(V->W)->A)->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOPF_COCOMMUTATIVE_SEPARATING_POINTS THEN
    MAP_EVERY EXISTS_TAC
     [`w:W ring`; `u:A->W`; `e:(V->W)->A`; `i:(V->W)->V->W`;
      `b:(V->W)->bool`; `IMAGE (ev:V->(V->W)->W) (group_carrier M)`] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
                    RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_mul M x y:V = group_mul M y x` ASSUME_TAC THENL
     [UNDISCH_TAC `abelian_group(M:V group)` THEN
      REWRITE_TAC[abelian_group] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `hopf_points (r,s,w) (h:A->V->W,u:A->W) =
    IMAGE (ev:V->(V->W)->W) (group_carrier M)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:(V->W) ring`; `w:W ring`; `h:A->V->W`;
                   `u:A->W`; `b:(V->W)->bool`] HOPF_POINTS_CARD_LE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_LE THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD(b:(V->W)->bool)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_isomorphism
     (M,hopf_point_group (r,s,w) (h:A->V->W,u:A->W) (d,e,i))
     (ev:V->(V->W)->W)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; HOPF_POINT_GROUP;
                 SUBSET_REFL] THEN
    REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_TAC `f:((V->W)->W)->V`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) THEN
  MATCH_MP_TAC (INST_TYPE [`:V->W`,`:B`] FLAT_GALOIS_MODULE_ANY_TYPE) THEN
  MAP_EVERY EXISTS_TAC
   [`s:(V->W) ring`; `h:A->V->W`;
    `d:(V->W)->((V->W)#(V->W)->A)->bool`; `e:(V->W)->A`;
    `i:(V->W)->V->W`; `f:((V->W)->W)->V`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `ev:V->(V->W)->W` THEN
    ONCE_REWRITE_TAC[GROUP_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `hopf_point_action s (g:W->W) ((ev:V->(V->W)->W) x) =
    ev((m:(W->W)->V->V) g x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[hopf_point_action] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "ev" THEN REWRITE_TAC[RESTRICTION_EXTENSION; o_THM] THEN
    X_GEN_TAC `q:V->W` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[]]);;

let FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA = prove
 (`!r w (u:A->W) (M:V group) m.
        ring_homomorphism(r,w) u /\ flat_galois_module (r,w) u M m
        ==> ?B. B subring_of product_ring (group_carrier M) (\x. w) /\
                (!a. a IN ring_carrier r
                     ==> RESTRICTION (group_carrier M) (\x. u a) IN B) /\
                finite_algebra
                 (r,subring_generated (product_ring (group_carrier M) (\x. w))
                                      B)
                 (\a. RESTRICTION (group_carrier M) (\x. u a)) /\
                (!f g x. f IN B /\ g IN group_carrier(galois_group(r,w) u) /\
                         x IN group_carrier M
                         ==> f(m g x) = g(f x)) /\
                (!f. f IN B
                     ==> ?(n:num) f1 f2.
                           (!i. i < n ==> f1 i IN B /\ f2 i IN B) /\
                           !x y. x IN group_carrier M /\ y IN group_carrier M
                                 ==> f(group_mul M x y) =
                                     ring_sum w {i:num | i < n}
                                       (\i. ring_mul w (f1 i x) (f2 i y))) /\
                (!f. f IN B
                     ==> RESTRICTION (group_carrier M) (\x. f(group_inv M x))
                         IN B) /\
                (!x y. x IN group_carrier M /\ y IN group_carrier M /\
                       (!f. f IN B ==> f x = f y)
                       ==> x = y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[flat_galois_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`s:(num->A) ring`; `h:A->num->A`;
    `d:(num->A)->((num->A)#(num->A)->A)->bool`; `e:(num->A)->A`;
    `i:(num->A)->num->A`; `f:((num->A)->W)->V`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `fi:V->(num->A)->W`
    (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_isomorphisms]) o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:(num->A) ring`; `w:W ring`; `h:A->num->A`;
                 `u:A->W`; `d:(num->A)->((num->A)#(num->A)->A)->bool`;
                 `e:(num->A)->A`; `i:(num->A)->num->A`] HOPF_POINT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hopf_algebra]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> (fi:V->(num->A)->W) x IN
            hopf_points (r,s,w) (h:A->num->A,u:A->W)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (M,hopf_point_group (r,s,w) (h:A->num->A,u:A->W) (d,e,i))
      (fi:V->(num->A)->W)` THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M
        ==> ring_homomorphism(s,w) ((fi:V->(num->A)->W) x) /\
            (!a. a IN ring_carrier (r:A ring)
                 ==> fi x ((h:A->num->A) a) = (u:A->W) a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:V`) THEN
    ASM_REWRITE_TAC[IN_HOPF_POINTS; algebra_homomorphism] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ev = \a:num->A. RESTRICTION (group_carrier M)
                       (\x:V. (fi:V->(num->A)->W) x a)` THEN
  SUBGOAL_THEN
   `!a x. x IN group_carrier M ==> (ev:(num->A)->V->W) a x = fi x a`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(s,product_ring (group_carrier M) (\x:V. w))
                     (ev:(num->A)->V->W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier(galois_group(r,w) (u:A->W)) /\
          x IN group_carrier M
          ==> (m:(W->W)->V->V) g x IN group_carrier M /\
              (fi:V->(num->A)->W) (m g x) = hopf_point_action s g (fi x)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:W->W`; `x:V`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:(num->A) ring`; `w:W ring`;
                   `h:A->num->A`; `u:A->W`; `g:W->W`;
                   `(fi:V->(num->A)->W) x`] HOPF_POINT_ACTION) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:((num->A)->W)->V)
        (hopf_point_action s g ((fi:V->(num->A)->W) x)) = m g x`
    (SUBST1_TAC o SYM) THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`g:W->W`; `(fi:V->(num->A)->W) x`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism
        (hopf_point_group (r,s,w) (h:A->num->A,u:A->W) (d,e,i),M)
        (f:((num->A)->W)->V)` THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (ev:(num->A)->V->W) ((h:A->num->A) a) =
            RESTRICTION (group_carrier M) (\x. (u:A->W) a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "ev" THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (ev:(num->A)->V->W) (ring_carrier s)` THEN
  SUBGOAL_THEN
   `IMAGE (ev:(num->A)->V->W) (ring_carrier s) subring_of
    product_ring (group_carrier M) (\x:V. w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `s:(num->A) ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(h:A->num->A) a` THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:num->A`,`:B`]
      FINITE_ALGEBRA_EPIMORPHIC_IMAGE) THEN
    MAP_EVERY EXISTS_TAC
     [`s:(num->A) ring`; `h:A->num->A`; `ev:(num->A)->V->W`] THEN
    ASM_SIMP_TAC[algebra_homomorphism; ring_epimorphism;
                 RING_HOMOMORPHISM_INTO_SUBRING_EQ;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:num->A` THEN DISCH_TAC THEN
    X_GEN_TAC `g:W->W` THEN DISCH_TAC THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[hopf_point_action; RESTRICTION; o_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:num->A` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `?b. FINITE b /\ ring_spanning (r,s) (h:A->num->A) b`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:(num->A) ring`; `h:A->num->A`]
        FINITELY_GENERATED_ALGEBRA_MODULE_RING_SPAN) THEN
      ASM_REWRITE_TAC[ring_spanning] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `finite_algebra (r,s) (h:A->num->A)` THEN
      SIMP_TAC[finite_algebra];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:(num->A) ring`; `s:(num->A) ring`; `h:A->num->A`;
      `h:A->num->A`; `b:(num->A)->bool`;
      `(d:(num->A)->((num->A)#(num->A)->A)->bool) a`]
     TENSOR_RING_EXPANSION_INR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[algebra_homomorphism; RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(X_CHOOSE_THEN `c:(num->A)->num->A` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`b:(num->A)->bool`; `CARD(b:(num->A)->bool)`]
      HAS_SIZE_INDEX) THEN
    ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
    ABBREV_TAC `n = CARD(b:(num->A)->bool)` THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num->num->A` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`n:num`; `\j. (ev:(num->A)->V->W) (c((k:num->num->A) j))`;
      `\j. (ev:(num->A)->V->W) ((k:num->num->A) j)`] THEN
    BETA_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[ring_spanning; SUBSET];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x1:V`; `x2:V`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL (ASSUME
     `group_homomorphism
       (M,hopf_point_group (r,s,w) (h:A->num->A,u:A->W) (d,e,i))
       (fi:V->(num->A)->W)`)) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[hopf_conv; RESTRICTION; o_THM] THEN
    MP_TAC(BETA_RULE(ISPECL
       [`r:A ring`; `s:(num->A) ring`; `s:(num->A) ring`; `w:W ring`;
        `h:A->num->A`; `h:A->num->A`; `u:A->W`;
        `(fi:V->(num->A)->W) x1`; `(fi:V->(num->A)->W) x2`;
        `c:(num->A)->num->A`; `\y:num->A. y`; `b:(num->A)->bool`]
       TENSOR_RING_LIFT_SUM_INL_INR)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_spanning; SUBSET];
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `b = IMAGE (k:num->num->A) {i | i < n}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `a:num->A` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(i:(num->A)->num->A) a` THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_INV] THEN
      MP_TAC(MATCH_MP GROUP_HOMOMORPHISM_INV (ASSUME
       `group_homomorphism
         (M,hopf_point_group (r,s,w) (h:A->num->A,u:A->W) (d,e,i))
         (fi:V->(num->A)->W)`)) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RESTRICTION; o_THM]);
      ASM_SMT_TAC[algebra_homomorphism; RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(fi:V->(num->A)->W) x = fi y` ASSUME_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `ring_carrier(s:(num->A) ring)` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_HOPF_POINTS]) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION = prove
 (`!w R O (M:V group) (m:(W->W)->V->V) S B (e:num->V->W) n.
        field w /\ R subring_of w /\ O subring_of w /\ R SUBSET O /\
        PID(subring_generated w R) /\
        (!y. y IN ring_carrier w /\
             (!g. g IN group_carrier
                        (galois_group(subring_generated w R,w) (\x. x))
                  ==> g y = y)
             ==> ?a b. a IN ring_carrier(subring_generated w R) /\
                       b IN ring_carrier(subring_generated w R) /\
                       ~(b = ring_0(subring_generated w R)) /\
                       ring_mul w b y = a) /\
        (!g. g IN group_carrier(galois_group(subring_generated w R,w) (\x. x))
             ==> group_homomorphism(M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        S subring_of product_ring (group_carrier M) (\x. w) /\
        (!a. a IN O ==> RESTRICTION (group_carrier M) (\x. a) IN S) /\
        (!f. f IN S
             ==> ?(N:num) f1 f2.
                   (!j. j < N ==> f1 j IN S /\ f2 j IN S) /\
                   !x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> f(group_mul M x y) =
                             ring_sum w {j:num | j < N}
                               (\j. ring_mul w (f1 j x) (f2 j y))) /\
        B subring_of product_ring (group_carrier M) (\x. w) /\
        finite_algebra
         (subring_generated w R,
          subring_generated (product_ring (group_carrier M) (\x. w)) B)
         (\a. RESTRICTION (group_carrier M) (\x. a)) /\
        B SUBSET S /\
        (!f g x. f IN B /\
                 g IN group_carrier
                       (galois_group(subring_generated w R,w) (\x. x)) /\
                 x IN group_carrier M
                 ==> f(m g x) = g(f x)) /\
        (!f. f IN S /\
             (!g x. g IN group_carrier
                          (galois_group(subring_generated w R,w) (\x. x)) /\
                    x IN group_carrier M
                    ==> f(m g x) = g(f x))
             ==> f IN B) /\
        (!i. i < n ==> e i IN B) /\
        (!f. f IN S
             ==> ?b c. b IN B /\ (!i. i < n ==> c i IN O) /\
                       !x. x IN group_carrier M
                           ==> f x = ring_add w (b x)
                                      (ring_sum w {i | i < n}
                                        (\i. ring_mul w (c i) (e i x))))
        ==> !f. f IN B
                ==> ?(N:num) f1 f2.
                      (!i. i < N ==> f1 i IN B /\ f2 i IN B) /\
                      !x y. x IN group_carrier M /\ y IN group_carrier M
                            ==> f(group_mul M x y) =
                                ring_sum w {i:num | i < N}
                                  (\i. ring_mul w (f1 i x) (f2 i y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = product_ring (group_carrier M) (\x:V. (w:W ring))` THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated w O) = (O:W->bool) /\
    ring_carrier(subring_generated w R) = (R:W->bool) /\
    ring_0(subring_generated w R) = ring_0 w /\
    (O:W->bool) SUBSET ring_carrier w /\ R SUBSET ring_carrier w`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN S /\ x IN group_carrier M ==> (f:V->W) x IN ring_carrier w`
  ASSUME_TAC THENL
   [UNDISCH_TAC `S subring_of (P:(V->W) ring)` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IN_CARTESIAN_PRODUCT] THEN
    SMT_TAC[IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated w (R:W->bool)`; `w:W ring`; `\x:W. x`;
                 `group_carrier(M:V group)`; `B:(V->W)->bool`]
    FUNCTION_ALGEBRA_BASIS_PID) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(V->W)->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "rindep") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!c. (!f. f IN b ==> c f IN ring_carrier w) /\
        (!x. x IN group_carrier M
             ==> ring_sum w b (\f. ring_mul w (c f) ((f:V->W) x)) = ring_0 w)
        ==> {f | f IN b /\ ~(c f = ring_0 w)} = {}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated w (R:W->bool)`; `w:W ring`; `\x:W. x`;
                   `group_carrier(galois_group(subring_generated w R,w)
                                              (\x:W. x))`;
                   `m:(W->W)->V->V`; `group_carrier(M:V group)`;
                   `\(i:V->W) (y:V). i y`; `b:(V->W)->bool`]
      EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN];
        REWRITE_TAC[IN_GALOIS_GROUP] THEN
        SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism];
        ASM_SMT_TAC[];
        ASM SET_TAC[];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN SMT_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "rindep" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> ?c. (!f. f IN b ==> c f IN O) /\
                !x. x IN group_carrier M
                    ==> (s:V->W) x =
                        ring_sum w b (\f. ring_mul w (c f) ((f:V->W) x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(s:V->W) IN S`) o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `e:num->V->W`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `b0:V->W` (X_CHOOSE_THEN `c0:num->W`
      STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(b0:V->W) IN B`) o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `b:(V->W)->bool`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:(V->W)->W` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?Z. !i. i < n
              ==> (!f. f IN b ==> (Z:num->(V->W)->W) i f IN R) /\
                  !x. x IN group_carrier M
                      ==> (e:num->V->W) i x =
                          ring_sum w b (\f. ring_mul w (Z i f) ((f:V->W) x))`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check
       (fun th -> is_forall(concl th) &&
          can (find_term ((=) `b:(V->W)->bool`)) (concl th))) THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    EXISTS_TAC
     `\f. ring_add w ((z0:(V->W)->W) f)
                     (ring_sum w {i | i < n}
                       (\i. ring_mul w ((c0:num->W) i)
                              ((Z:num->(V->W)->W) i f)))` THEN
    SUBGOAL_THEN
     `(!g. g IN b ==> (z0:(V->W)->W) g IN ring_carrier w) /\
      (!i. i < n ==> (c0:num->W) i IN ring_carrier w) /\
      (!i f. i < n /\ f IN b
             ==> (Z:num->(V->W)->W) i f IN ring_carrier w) /\
      (!f x. f IN b /\ x IN group_carrier M
             ==> (f:V->W) x IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      UNDISCH_TAC `(O:W->bool) subring_of w` THEN REWRITE_TAC[subring_of] THEN
      STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[]
       (ISPECL [`w:W ring`; `\x:W. x IN O`] RING_SUM_CLOSED)) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!i. i < n
            ==> (e:num->V->W) i x =
                ring_sum w b (\f. ring_mul w ((Z:num->(V->W)->W) i f)
                                             ((f:V->W) x))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_add w
         (ring_sum w b (\f. ring_mul w ((z0:(V->W)->W) f) ((f:V->W) x)))
         (ring_sum w {i | i < n}
           (\i. ring_mul w ((c0:num->W) i)
                 (ring_sum w b (\f. ring_mul w ((Z:num->(V->W)->W) i f)
                                               ((f:V->W) x)))))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sum w {i | i < n}
         (\i. ring_mul w ((c0:num->W) i)
               (ring_sum w b (\f. ring_mul w ((Z:num->(V->W)->W) i f)
                                             ((f:V->W) x)))) =
        ring_sum w b
         (\f. ring_mul w
                (ring_sum w {i | i < n} (\i. ring_mul w (c0 i) (Z i f)))
                (f x))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum w {i | i < n}
           (\i. ring_sum w b
                 (\f. ring_mul w ((c0:num->W) i)
                       (ring_mul w ((Z:num->(V->W)->W) i f)
                                   ((f:V->W) x))))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
          W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
            MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
            DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
          ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          BETA_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
          ASM_SIMP_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
          BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUM];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `f:V->W` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:V->W) IN S` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(f:V->W) IN S`) o check
   (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_mul")) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `s1:num->V->W`
    (X_CHOOSE_THEN `s2:num->V->W` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `?cf. !j. j < N
             ==> (!g. g IN b ==> (cf:num->(V->W)->W) j g IN O) /\
                 !x. x IN group_carrier M
                     ==> (s2:num->V->W) j x =
                         ring_sum w b (\g. ring_mul w (cf j g) ((g:V->W) x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `b:(V->W)->bool`)) (concl th) &&
        can (find_term ((=) `O:W->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `sg = subring_generated P (S:(V->W)->bool)` THEN
  SUBGOAL_THEN `ring_carrier sg = (S:(V->W)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> ring_homomorphism(sg,w) (\f:V->W. f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`\x:V. (w:W ring)`; `group_carrier(M:V group)`; `x:V`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j. j < N ==> (s1:num->V->W) j IN S /\ (s2:num->V->W) j IN S) /\
    (!j g. j < N /\ g IN b
           ==> (cf:num->(V->W)->W) j g IN ring_carrier w) /\
    (!j g. j < N /\ g IN b
           ==> RESTRICTION (group_carrier M)
                 (\x:V. (cf:num->(V->W)->W) j g) IN S) /\
    (!g:V->W. g IN b ==> g IN S)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `C = \g:V->W. ring_sum sg {j | j < N}
          (\j. ring_mul sg
                 (RESTRICTION (group_carrier M)
                   (\x:V. (cf:num->(V->W)->W) j g))
                 ((s1:num->V->W) j))` THEN
  SUBGOAL_THEN `!g. g IN b ==> (C:(V->W)->V->W) g IN S` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "C" THEN
    SUBGOAL_THEN `(S:(V->W)->bool) = ring_carrier sg` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN b /\ x IN group_carrier M
          ==> (C:(V->W)->V->W) g x =
              ring_sum w {j | j < N}
                (\j. ring_mul w ((cf:num->(V->W)->W) j g)
                                ((s1:num->V->W) j x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "C" THEN
    MP_TAC(ISPECL
     [`\j. ring_mul sg
             (RESTRICTION (group_carrier M)
               (\x:V. (cf:num->(V->W)->W) j g))
             ((s1:num->V->W) j)`; `{j:num | j < N}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (MATCH_MP (ASSUME `!x. x IN group_carrier M
                              ==> ring_homomorphism(sg,w) (\f:V->W. f x)`)
                 (ASSUME `(x:V) IN group_carrier M`)))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`RESTRICTION (group_carrier M)
                     (\x:V. (cf:num->(V->W)->W) j g)`;
                   `(s1:num->V->W) j`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP (ASSUME `!x. x IN group_carrier M
                              ==> ring_homomorphism(sg,w) (\f:V->W. f x)`)
                 (ASSUME `(x:V) IN group_carrier M`)))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> (f:V->W) (group_mul M x y) =
              ring_sum w b (\g. ring_mul w ((C:(V->W)->V->W) g x)
                                           ((g:V->W) y))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!j. j < N ==> (s1:num->V->W) j x IN ring_carrier w) /\
      (!g. g IN b ==> (g:V->W) y IN ring_carrier w)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum w {j | j < N}
       (\j. ring_sum w b
             (\g. ring_mul w ((s1:num->V->W) j x)
                   (ring_mul w ((cf:num->(V->W)->W) j g) ((g:V->W) y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->W` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(g:V->W) IN b`) (ASSUME `(x:V) IN group_carrier M`))]) o
      check (fun th -> can (find_term ((=) `C:(V->W)->V->W`)) (concl th) &&
                       is_forall(concl th))) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:W ring) a (ring_mul r c d) =
      ring_mul r (ring_mul r c a) d`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier(galois_group(subring_generated w R,w) (\x. x))
        ==> ring_homomorphism(w,w) (h:W->W)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN `!g. g IN b ==> (C:(V->W)->V->W) g IN B` ASSUME_TAC THENL
   [X_GEN_TAC `g0:V->W` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in
       is_imp b && rand b = `(f:V->W) IN B`))) THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`h:W->W`; `x:V`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`w:W ring`; `h:W->W`; `(m:(W->W)->V->V) h`;
                   `group_carrier(M:V group)`; `\(i:V->W) (y:V). i y`;
                   `b:(V->W)->bool`;
                   `\g:V->W. (C:(V->W)->V->W) g ((m:(W->W)->V->V) h x)`;
                   `\g:V->W. (C:(V->W)->V->W) g x`]
      EQUIVARIANT_FUNCTIONS_COEFFICIENTS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `g0:V->W`) THEN ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN `(m:(W->W)->V->V) h x IN group_carrier M` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_SMT_TAC[];
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[];
        REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
        X_GEN_TAC `c:(V->W)->W` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `c:(V->W)->W` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EMPTY")) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `x':V` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(m:(W->W)->V->V) h x' IN group_carrier M` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
          (ASSUME `(m:(W->W)->V->V) h x IN group_carrier M`)
          (ASSUME `(m:(W->W)->V->V) h x' IN group_carrier M`)))]) o check
          (fun th -> can (find_term ((=) `C:(V->W)->V->W`)) (concl th) &&
                     can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "group_mul")) (concl th))) THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
          (ASSUME `(x:V) IN group_carrier M`)
          (ASSUME `(x':V) IN group_carrier M`)))]) o check
          (fun th -> can (find_term ((=) `C:(V->W)->V->W`)) (concl th) &&
                     can (find_term (fun t -> is_const t &&
                            fst(dest_const t) = "group_mul")) (concl th))) THEN
        SUBGOAL_THEN `group_homomorphism(M,M) ((m:(W->W)->V->V) h)`
        ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul M ((m:(W->W)->V->V) h x) (m h x') =
          m h (group_mul M x x')`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          (let b = snd(strip_forall(concl th)) in
           is_imp b &&
           can (find_term ((=) `B:(V->W)->bool`)) (lhand b) &&
           is_eq(rand b)))) THEN
        ASM_SIMP_TAC[GROUP_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:(V->W)->bool`; `CARD(b:(V->W)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  ABBREV_TAC `n0 = CARD(b:(V->W)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->V->W` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`n0:num`; `\i. (C:(V->W)->V->W) ((k:num->V->W) i)`; `k:num->V->W`] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:num->V->W) i IN b` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `(x:V) IN group_carrier M`)
    (ASSUME `(y:V) IN group_carrier M`))]) o check
    (fun th -> can (find_term ((=) `C:(V->W)->V->W`)) (concl th) &&
               can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "group_mul")) (concl th))) THEN
  SUBGOAL_THEN `b = IMAGE (k:num->V->W) {i | i < n0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let RING_SUM_REEXPAND_HOMOMORPHISM = prove
 (`!k w (h:E->W) N (b:(V->E)->bool) (e:num->V->E) n Z a.
        ring_homomorphism(k,w) h /\ FINITE b /\
        (!i g. i < n /\ g IN b ==> Z i g IN ring_carrier k) /\
        (!i. i < n ==> a i IN ring_carrier w) /\
        (!g x. g IN b /\ x IN N ==> g x IN ring_carrier k) /\
        (!i x. i < n /\ x IN N
               ==> e i x = ring_sum k b (\g. ring_mul k (Z i g) (g x)))
        ==> !x. x IN N
                ==> ring_sum w {i | i < n} (\i. ring_mul w (a i) (h(e i x))) =
                    ring_sum w b
                     (\g. ring_mul w
                           (ring_sum w {i | i < n}
                              (\i. ring_mul w (a i) (h(Z i g))))
                           (h(g x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i g. (i:num) < n /\ g IN b ==> (h:E->W)(Z i g) IN ring_carrier w) /\
    (!g. g IN b ==> (h:E->W)((g:V->E) x) IN ring_carrier w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:E ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum w {i:num | i < n}
     (\i. ring_sum w b
           (\g. ring_mul w (a i)
                 (ring_mul w ((h:E->W)(Z i g)) (h((g:V->E) x)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`\g. ring_mul k (Z (i:num) g) ((g:V->E) x)`;
                   `b:(V->E)->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(k,w) (h:E->W)`))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:E ring` THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,w) (h:E->W)`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC]);;

let FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION_EMBEDDING = prove
 (`!k c (u:E->C) R O (M:V group) (m:(E->E)->V->V) S B (e:num->V->E) n.
        field k /\ field c /\ ring_monomorphism(k,c) u /\
        R subring_of k /\ O subring_of c /\ (!x. x IN R ==> u x IN O) /\
        PID(subring_generated k R) /\
        (!y. y IN ring_carrier k /\
             (!g. g IN group_carrier
                        (galois_group(subring_generated k R,k) (\x. x))
                  ==> g y = y)
             ==> ?a b. a IN ring_carrier(subring_generated k R) /\
                       b IN ring_carrier(subring_generated k R) /\
                       ~(b = ring_0(subring_generated k R)) /\
                       ring_mul k b y = a) /\
        (!g. g IN group_carrier(galois_group(subring_generated k R,k) (\x. x))
             ==> group_homomorphism(M,M) (m g) /\
                 IMAGE (m g) (group_carrier M) = group_carrier M) /\
        S subring_of product_ring (group_carrier M) (\x. c) /\
        (!a. a IN O ==> RESTRICTION (group_carrier M) (\x. a) IN S) /\
        (!f. f IN S
             ==> ?(N:num) f1 f2.
                   (!j. j < N ==> f1 j IN S /\ f2 j IN S) /\
                   !x y. x IN group_carrier M /\ y IN group_carrier M
                         ==> f(group_mul M x y) =
                             ring_sum c {j:num | j < N}
                               (\j. ring_mul c (f1 j x) (f2 j y))) /\
        B subring_of product_ring (group_carrier M) (\x. k) /\
        finite_algebra
         (subring_generated k R,
          subring_generated (product_ring (group_carrier M) (\x. k)) B)
         (\a. RESTRICTION (group_carrier M) (\x. a)) /\
        (!f. f IN B ==> RESTRICTION (group_carrier M) (\x. u(f x)) IN S) /\
        (!f g x. f IN B /\
                 g IN group_carrier
                       (galois_group(subring_generated k R,k) (\x. x)) /\
                 x IN group_carrier M
                 ==> f(m g x) = g(f x)) /\
        (!f. f IN ring_carrier(product_ring (group_carrier M) (\x. k)) /\
             RESTRICTION (group_carrier M) (\x. u(f x)) IN S /\
             (!g x. g IN group_carrier
                          (galois_group(subring_generated k R,k) (\x. x)) /\
                    x IN group_carrier M
                    ==> f(m g x) = g(f x))
             ==> f IN B) /\
        (!i. i < n ==> e i IN B) /\
        (!f. (!x. x IN group_carrier M ==> f x IN ring_carrier k)
             ==> ?a. (!i. i < n ==> a i IN ring_carrier k) /\
                     !x. x IN group_carrier M
                         ==> f x = ring_sum k {i | i < n}
                                     (\i. ring_mul k (a i) (e i x))) /\
        (!s. s IN S
             ==> ?b cq. b IN B /\ (!i. i < n ==> cq i IN O) /\
                        !x. x IN group_carrier M
                            ==> s x = ring_add c (u(b x))
                                       (ring_sum c {i | i < n}
                                         (\i. ring_mul c (cq i) (u(e i x)))))
        ==> !f. f IN B
                ==> ?(N:num) f1 f2.
                      (!i. i < N ==> f1 i IN B /\ f2 i IN B) /\
                      !x y. x IN group_carrier M /\ y IN group_carrier M
                            ==> f(group_mul M x y) =
                                ring_sum k {i:num | i < N}
                                  (\i. ring_mul k (f1 i x) (f2 i y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `P = product_ring (group_carrier M) (\x:V. (c:C ring))` THEN
  ABBREV_TAC `Pk = product_ring (group_carrier M) (\x:V. (k:E ring))` THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k R) = (R:E->bool) /\
    ring_0(subring_generated k R) = ring_0 k /\
    (O:C->bool) SUBSET ring_carrier c /\ R SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SMT_TAC[subring_of];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(!f x. f IN S /\ x IN group_carrier M ==> (f:V->C) x IN ring_carrier c) /\
    (!f x. f IN B /\ x IN group_carrier M ==> (f:V->E) x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `S subring_of (P:(V->C) ring)` THEN EXPAND_TAC "P";
      UNDISCH_TAC `B subring_of (Pk:(V->E) ring)` THEN EXPAND_TAC "Pk"] THEN
    REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IN_CARTESIAN_PRODUCT] THEN
    SMT_TAC[IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subring_generated k R,k) (\x. x))
        ==> ring_homomorphism(k,k) (g:E->E)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (R:E->bool)`; `k:E ring`; `\x:E. x`;
                 `group_carrier(M:V group)`; `B:(V->E)->bool`]
    FUNCTION_ALGEBRA_BASIS_PID) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(V->E)->bool` MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "rindep") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i x. i IN b /\ x IN group_carrier M ==> (i:V->E) x IN ring_carrier k`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:V->E`; `x:V`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ASSUME `!f x. f IN B /\ x IN group_carrier M
                               ==> (f:V->E) x IN ring_carrier k`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `(b:(V->E)->bool) SUBSET B`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (R:E->bool)`; `k:E ring`; `\x:E. x`;
                 `group_carrier(galois_group(subring_generated k R,k)
                                            (\x:E. x))`;
                 `m:(E->E)->V->V`; `group_carrier(M:V group)`;
                 `\(i:V->E) (y:V). i y`; `b:(V->E)->bool`]
    EQUIVARIANT_FUNCTIONS_INDEPENDENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PID_IMP_INTEGRAL_DOMAIN];
      X_GEN_TAC `g:E->E` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
        `g IN group_carrier(galois_group(subring_generated k R,k)
                                        (\x:E. x))`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "IMAGE")) (concl th))) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`i:V->E`; `g:E->E`; `x:V`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!f g x. f IN B /\
                g IN group_carrier
                      (galois_group(subring_generated k R,k) (\x. x)) /\
                x IN group_carrier M
                ==> (f:V->E) ((m:(E->E)->V->V) g x) = g(f x)`) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(b:(V->E)->bool) SUBSET B`)) THEN
      ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  REMOVE_THEN "rindep" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`k:E ring`; `c:C ring`; `u:E->C`; `b:(V->E)->bool`;
                 `group_carrier(M:V group)`; `\(i:V->E) (y:V). i y`]
    FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a. (!f. f IN b ==> a f IN ring_carrier k) /\
        (!x. x IN group_carrier M
             ==> ring_sum k b (\f. ring_mul k (a f) ((f:V->E) x)) = ring_0 k)
        ==> {f | f IN b /\ ~(a f = ring_0 k)} = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(V->E)->E` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:(V->E)->E` o check (fun th ->
      is_forall(concl th) &&
      (let bd = snd(dest_forall(concl th)) in
       is_imp bd && is_forall(rand bd)) &&
      can (find_term ((=) `ring_0(k:E ring)`)) (concl th) &&
      can (find_term ((=) `b:(V->E)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!f. f IN b ==> a f IN ring_carrier c) /\
        (!x. x IN group_carrier M
             ==> ring_sum c b (\f. ring_mul c (a f) ((u:E->C)((f:V->E) x))) =
                 ring_0 c)
        ==> {f | f IN b /\ ~(a f = ring_0 c)} = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:(V->E)->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:(V->E)->C` o check (fun th ->
      is_forall(concl th) &&
      (let bd = snd(dest_forall(concl th)) in
       is_imp bd && is_forall(rand bd)) &&
      can (find_term ((=) `ring_0(c:C ring)`)) (concl th) &&
      can (find_term ((=) `b:(V->E)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let bd = snd(dest_forall(concl th)) in
     is_imp bd && is_forall(rand bd)) &&
    (can (find_term ((=) `ring_0(k:E ring)`)) (concl th) ||
     can (find_term ((=) `ring_0(c:C ring)`)) (concl th)) &&
    can (find_term ((=) `b:(V->E)->bool`)) (concl th)))) THEN
  SUBGOAL_THEN
   `?Z. !i. i < n
            ==> (!g. g IN b ==> (Z:num->(V->E)->E) i g IN R) /\
                !x. x IN group_carrier M
                    ==> (e:num->V->E) i x =
                        ring_sum k b (\g. ring_mul k (Z i g) ((g:V->E) x))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `b:(V->E)->bool`)) (concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN(X_CHOOSE_THEN `Z:num->(V->E)->E` (STRIP_ASSUME_TAC o
      REWRITE_RULE[FORALL_AND_THM;
                   TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]))] THEN
  SUBGOAL_THEN
   `(!i g. i < n /\ g IN b ==> (Z:num->(V->E)->E) i g IN ring_carrier k) /\
    (!g. g IN b ==> (g:V->E) IN B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(R:E->bool) SUBSET ring_carrier k`)) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(b:(V->E)->bool) SUBSET B`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fn. (!x. x IN group_carrier M ==> fn x IN ring_carrier k)
         ==> ?a. (!g. g IN b ==> a g IN ring_carrier k) /\
                 !x. x IN group_carrier M
                     ==> fn x =
                         ring_sum k b (\g. ring_mul k (a g) ((g:V->E) x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `fn:V->E` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
      `!x. x IN group_carrier M ==> (fn:V->E) x IN ring_carrier k`) o
      check (fun th -> is_forall(concl th) &&
        (let bd = snd(dest_forall(concl th)) in
         is_imp bd && is_forall(lhand bd) && is_exists(rand bd)) &&
        can (find_term ((=) `e:num->V->E`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:num->E` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\g. ring_sum k {i | i < n}
           (\i. ring_mul k ((a0:num->E) i) ((Z:num->(V->E)->E) i g))` THEN
    REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k {i | i < n}
       (\i. ring_mul k ((a0:num->E) i) ((e:num->V->E) i x))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:E ring`; `k:E ring`; `\x:E. x`;
                   `group_carrier(M:V group)`; `b:(V->E)->bool`;
                   `e:num->V->E`; `n:num`; `Z:num->(V->E)->E`; `a0:num->E`]
      RING_SUM_REEXPAND_HOMOMORPHISM) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(MP_TAC o SPEC `x:V`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> ?cf. (!g. g IN b ==> cf g IN O) /\
                 !x. x IN group_carrier M
                     ==> (s:V->C) x =
                         ring_sum c b
                          (\g. ring_mul c (cf g) ((u:E->C)((g:V->E) x)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:V->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(s:V->C) IN S`) o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `e:num->V->E`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_add")) (concl th))) THEN
DISCH_THEN(X_CHOOSE_THEN `b0:V->E` (X_CHOOSE_THEN `c0:num->C`
      STRIP_ASSUME_TAC)) THEN
FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(b0:V->E) IN B`) o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `b:(V->E)->bool`)) (concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:(V->E)->E` STRIP_ASSUME_TAC) THEN
SUBGOAL_THEN
     `(!g. g IN b ==> (u:E->C)((z0:(V->E)->E) g) IN O) /\
      (!i g. i < n /\ g IN b ==> (u:E->C)((Z:num->(V->E)->E) i g) IN O) /\
      (!i. i < n ==> (c0:num->C) i IN ring_carrier c)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
          concl th = `(O:C->bool) SUBSET ring_carrier c`)) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
EXISTS_TAC
     `\g. ring_add c ((u:E->C)((z0:(V->E)->E) g))
                     (ring_sum c {i | i < n}
                       (\i. ring_mul c ((c0:num->C) i)
                              (u((Z:num->(V->E)->E) i g))))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
      UNDISCH_TAC `(O:C->bool) subring_of c` THEN REWRITE_TAC[subring_of] THEN
      STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
MATCH_MP_TAC(REWRITE_RULE[]
       (ISPECL [`c:C ring`; `\x:C. x IN O`] RING_SUM_CLOSED)) THEN
      ASM_SIMP_TAC[] THEN
REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
MP_TAC(ISPECL [`k:E ring`; `c:C ring`; `u:E->C`;
                   `group_carrier(M:V group)`; `b:(V->E)->bool`;
                   `e:num->V->E`; `n:num`; `Z:num->(V->E)->E`; `c0:num->C`]
      RING_SUM_REEXPAND_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[]] THEN
DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `!g. g IN b ==> (z0:(V->E)->E) g IN ring_carrier k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(R:E->bool) SUBSET ring_carrier k`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:E->C)(ring_sum k b (\g. ring_mul k ((z0:(V->E)->E) g) ((g:V->E) x))) =
      ring_sum c b (\g. ring_mul c (u(z0 g)) (u(g x)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`\g. ring_mul k ((z0:(V->E)->E) g) ((g:V->E) x)`;
                     `b:(V->E)->bool`]
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(k,c) (u:E->C)`))) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(k,c) (u:E->C)`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!g. g IN b ==> (u:E->C)((g:V->E) x) IN ring_carrier c) /\
      (!g. g IN b ==> (u:E->C)((z0:(V->E)->E) g) IN ring_carrier c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:E ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_SUM];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_ADD_RDISTRIB THEN ASM_SIMP_TAC[RING_SUM]];
    ALL_TAC] THEN
  X_GEN_TAC `f:V->E` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier M) (\x:V. (u:E->C)((f:V->E) x)) IN S`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
    `RESTRICTION (group_carrier M) (\x:V. (u:E->C)((f:V->E) x)) IN S`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_mul")) (concl th) &&
      can (find_term ((=) `S:(V->C)->bool`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `s1:num->V->C`
    (X_CHOOSE_THEN `s2:num->V->C` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `?cf. !j. j < N
             ==> (!g. g IN b ==> (cf:num->(V->E)->C) j g IN O) /\
                 !x. x IN group_carrier M
                     ==> (s2:num->V->C) j x =
                         ring_sum c b
                          (\g. ring_mul c (cf j g) ((u:E->C)((g:V->E) x)))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check
     (fun th -> is_forall(concl th) &&
        can (find_term ((=) `b:(V->E)->bool`)) (concl th) &&
        can (find_term ((=) `O:C->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN(X_CHOOSE_THEN `cf:num->(V->E)->C` (STRIP_ASSUME_TAC o
      REWRITE_RULE[FORALL_AND_THM;
                   TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]))] THEN
  ABBREV_TAC `sg = subring_generated P (S:(V->C)->bool)` THEN
  SUBGOAL_THEN `ring_carrier sg = (S:(V->C)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier M ==> ring_homomorphism(sg,c) (\f:V->C. f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`\x:V. (c:C ring)`; `group_carrier(M:V group)`; `x:V`]
      RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j g. j < N /\ g IN b
           ==> (cf:num->(V->E)->C) j g IN ring_carrier c) /\
    (!j g. j < N /\ g IN b
           ==> RESTRICTION (group_carrier M)
                 (\x:V. (cf:num->(V->E)->C) j g) IN S)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(O:C->bool) SUBSET ring_carrier c`)) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `O:C->bool`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "RESTRICTION")) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `C = \g:V->E. ring_sum sg {j | j < N}
          (\j. ring_mul sg
                 (RESTRICTION (group_carrier M)
                   (\x:V. (cf:num->(V->E)->C) j g))
                 ((s1:num->V->C) j))` THEN
  SUBGOAL_THEN `!g. g IN b ==> (C:(V->E)->V->C) g IN S` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "C" THEN
    SUBGOAL_THEN `(S:(V->C)->bool) = ring_carrier sg` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN b /\ x IN group_carrier M
          ==> (C:(V->E)->V->C) g x =
              ring_sum c {j | j < N}
                (\j. ring_mul c ((cf:num->(V->E)->C) j g)
                                ((s1:num->V->C) j x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "C" THEN
    MP_TAC(ISPECL
     [`\j. ring_mul sg
             (RESTRICTION (group_carrier M)
               (\x:V. (cf:num->(V->E)->C) j g))
             ((s1:num->V->C) j)`; `{j:num | j < N}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (MATCH_MP (ASSUME `!x. x IN group_carrier M
                              ==> ring_homomorphism(sg,c) (\f:V->C. f x)`)
                 (ASSUME `(x:V) IN group_carrier M`)))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`RESTRICTION (group_carrier M)
                     (\x:V. (cf:num->(V->E)->C) j g)`;
                   `(s1:num->V->C) j`]
     (MATCH_MP RING_HOMOMORPHISM_MUL
       (MATCH_MP (ASSUME `!x. x IN group_carrier M
                              ==> ring_homomorphism(sg,c) (\f:V->C. f x)`)
                 (ASSUME `(x:V) IN group_carrier M`)))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o BETA_RULE) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier M /\ y IN group_carrier M
          ==> (u:E->C)((f:V->E) (group_mul M x y)) =
              ring_sum c b (\g. ring_mul c ((C:(V->E)->V->C) g x)
                                           (u((g:V->E) y)))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!j. j < N ==> (s1:num->V->C) j x IN ring_carrier c) /\
      (!g. g IN b ==> (u:E->C)((g:V->E) y) IN ring_carrier c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(ASSUME `!f x. f IN S /\ x IN group_carrier M
                                   ==> (f:V->C) x IN ring_carrier c`) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:E ring` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `RESTRICTION (group_carrier M) (\x:V. (u:E->C)((f:V->E) x))
        (group_mul M x y)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[RESTRICTION; GROUP_MUL; ASSUME `(x:V) IN group_carrier M`;
               ASSUME `(y:V) IN group_carrier M`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum c {j | j < N}
       (\j. ring_sum c b
             (\g. ring_mul c ((s1:num->V->C) j x)
                   (ring_mul c ((cf:num->(V->E)->C) j g)
                               ((u:E->C)((g:V->E) y)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(g:V->E) IN b`) (ASSUME `(x:V) IN group_carrier M`))]) o
      check (fun th -> can (find_term ((=) `C:(V->E)->V->C`)) (concl th) &&
                       is_forall(concl th))) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (r:C ring) a (ring_mul r c d) =
      ring_mul r (ring_mul r c a) d`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?beta. !x. x IN group_carrier M
               ==> (!g. g IN b ==> (beta:V->(V->E)->E) x g IN ring_carrier k) /\
                   !y. y IN group_carrier M
                       ==> (f:V->E) (group_mul M x y) =
                           ring_sum k b
                             (\g. ring_mul k (beta x g) ((g:V->E) y))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        (let bd = snd(dest_forall(concl th)) in
         is_imp bd && is_forall(lhand bd) && is_exists(rand bd)) &&
        can (find_term ((=) `b:(V->E)->bool`)) (concl th))) THEN
    X_GEN_TAC `y:V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(ASSUME `!f x. f IN B /\ x IN group_carrier M
                             ==> (f:V->E) x IN ring_carrier k`) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    DISCH_THEN(X_CHOOSE_THEN `beta:V->(V->E)->E` (STRIP_ASSUME_TAC o
      REWRITE_RULE[FORALL_AND_THM;
                   TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`]))] THEN
  SUBGOAL_THEN
   `!x g. x IN group_carrier M /\ g IN b
          ==> (C:(V->E)->V->C) g x = (u:E->C)((beta:V->(V->E)->E) x g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN
    ASM_CASES_TAC `(x:V) IN group_carrier M` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(!g. g IN b ==> (C:(V->E)->V->C) g x IN ring_carrier c) /\
      (!g. g IN b
           ==> (u:E->C)((beta:V->(V->E)->E) x g) IN ring_carrier c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC(ASSUME `!f x. f IN S /\ x IN group_carrier M
                                   ==> (f:V->C) x IN ring_carrier c`) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:E ring` THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `\g:V->E. ring_sub c ((C:(V->E)->V->C) g x)
                          ((u:E->C)((beta:V->(V->E)->E) x g))` o
     check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `ring_0(c:C ring)`)) (concl th) &&
       can (find_term ((=) `b:(V->E)->bool`)) (concl th) &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "EMPTY")) (concl th))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!g. g IN b ==> (u:E->C)((g:V->E) y) IN ring_carrier c`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:E ring` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_sub c
         (ring_sum c b (\g. ring_mul c ((C:(V->E)->V->C) g x)
                                       ((u:E->C)((g:V->E) y))))
         (ring_sum c b (\g. ring_mul c (u((beta:V->(V->E)->E) x g))
                                       (u(g y))))` THEN
      CONJ_TAC THENL
       [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; RING_SUM];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (CONJ (ASSUME `(x:V) IN group_carrier M`)
              (ASSUME `(y:V) IN group_carrier M`)))]) o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `C:(V->E)->V->C`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "group_mul")) (concl th))) THEN
      SUBGOAL_THEN
       `ring_sum c b (\g. ring_mul c ((u:E->C)((beta:V->(V->E)->E) x g))
                                     (u((g:V->E) y))) =
        u((f:V->E)(group_mul M x y))`
      SUBST1_TAC THENL
       [FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP (MATCH_MP th
          (ASSUME `(x:V) IN group_carrier M`))
          (ASSUME `(y:V) IN group_carrier M`)]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term ((=) `beta:V->(V->E)->E`)) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "group_mul")) (concl th))) THEN
        MP_TAC(ISPECL [`\g. ring_mul k ((beta:V->(V->E)->E) x g)
                                        ((g:V->E) y)`;
                       `b:(V->E)->bool`]
         (MATCH_MP RING_HOMOMORPHISM_SUM
           (ASSUME `ring_homomorphism(k,c) (u:E->C)`))) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
          MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k,c) (u:E->C)`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUB_REFL THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:E ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ASSUME `!f x. f IN B /\ x IN group_carrier M
                               ==> (f:V->E) x IN ring_carrier k`) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:V->E` THEN
      ASM_CASES_TAC `(g:V->E) IN b` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN S ==> EXTENSIONAL (group_carrier M) (s:V->C)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `S subring_of (P:(V->C) ring)` THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `D = \g:V->E. RESTRICTION (group_carrier M)
                   (\x:V. (beta:V->(V->E)->E) x g)` THEN
  SUBGOAL_THEN `!g. g IN b ==> (D:(V->E)->V->E) g IN B` ASSUME_TAC THENL
   [X_GEN_TAC `g0:V->E` THEN DISCH_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      (let bd = snd(dest_forall(concl th)) in
       is_imp bd && is_conj(lhand bd) &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "RESTRICTION")) (lhand bd)))) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Pk" THEN EXPAND_TAC "D" THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M)
         (\x:V. (u:E->C)((D:(V->E)->V->E) g0 x)) =
        (C:(V->E)->V->C) g0`
      SUBST1_TAC THENL
       [REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "EXTENSIONAL")) (concl th))) THEN
          ASM_SIMP_TAC[];
          X_GEN_TAC `x:V` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
          ASM_REWRITE_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
          FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
            can (find_term ((=) `C:(V->E)->V->C`)) (concl th) &&
            can (find_term ((=) `beta:V->(V->E)->E`)) (concl th))) THEN
          ASM_REWRITE_TAC[]];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`h:E->E`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_homomorphism(M,M) ((m:(E->E)->V->V) h) /\
        IMAGE (m h) (group_carrier M) = group_carrier M`
      STRIP_ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "IMAGE")) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:(E->E)->V->V) h x IN group_carrier M` ASSUME_TAC THENL
       [UNDISCH_TAC `IMAGE ((m:(E->E)->V->V) h) (group_carrier M) =
                     group_carrier M` THEN
        UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "D" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MP_TAC(ISPECL [`k:E ring`; `h:E->E`; `(m:(E->E)->V->V) h`;
                     `group_carrier(M:V group)`; `\(i:V->E) (y:V). i y`;
                     `b:(V->E)->bool`;
                     `\g:V->E. (beta:V->(V->E)->E) ((m:(E->E)->V->V) h x) g`;
                     `\g:V->E. (beta:V->(V->E)->E) x g`]
        EQUIVARIANT_FUNCTIONS_COEFFICIENTS) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `g0:V->E`) THEN ASM_SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`i:V->E`; `y:V`] THEN STRIP_TAC THEN
        MATCH_MP_TAC(ASSUME
         `!f g x. f IN B /\
                  g IN group_carrier
                        (galois_group(subring_generated k R,k) (\x. x)) /\
                  x IN group_carrier M
                  ==> (f:V->E) ((m:(E->E)->V->V) g x) = g(f x)`) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `a:(V->E)->E` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `a:(V->E)->E` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_0(k:E ring)`)) (concl th) &&
          can (find_term ((=) `b:(V->E)->bool`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EMPTY")) (concl th))) THEN
        ASM_REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
        MESON_TAC[];
        ASM_SIMP_TAC[];
        X_GEN_TAC `y:V` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(m:(E->E)->V->V) h y IN group_carrier M`
        ASSUME_TAC THENL
         [UNDISCH_TAC `IMAGE ((m:(E->E)->V->V) h) (group_carrier M) =
                       group_carrier M` THEN
          UNDISCH_TAC `(y:V) IN group_carrier M` THEN SET_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP th
          (ASSUME `(m:(E->E)->V->V) h x IN group_carrier M`))
          (ASSUME `(m:(E->E)->V->V) h y IN group_carrier M`))]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term ((=) `beta:V->(V->E)->E`)) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "group_mul")) (concl th))) THEN
        FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP th
          (ASSUME `(x:V) IN group_carrier M`))
          (ASSUME `(y:V) IN group_carrier M`))]) o
          check (fun th -> is_forall(concl th) &&
            can (find_term ((=) `beta:V->(V->E)->E`)) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "group_mul")) (concl th))) THEN
        SUBGOAL_THEN
         `group_mul M ((m:(E->E)->V->V) h x) (m h y) =
          m h (group_mul M x y)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL o
            check (fun th -> concl th =
              `group_homomorphism(M,M) ((m:(E->E)->V->V) h)`)) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC(ASSUME
         `!f g x. f IN B /\
                  g IN group_carrier
                        (galois_group(subring_generated k R,k) (\x. x)) /\
                  x IN group_carrier M
                  ==> (f:V->E) ((m:(E->E)->V->V) g x) = g(f x)`) THEN
        ASM_SIMP_TAC[GROUP_MUL]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:(V->E)->bool`; `CARD(b:(V->E)->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  ABBREV_TAC `n0 = CARD(b:(V->E)->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:num->V->E` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "kku"))) THEN
  MAP_EVERY EXISTS_TAC
   [`n0:num`; `\i. (D:(V->E)->V->E) ((kk:num->V->E) i)`; `kk:num->V->E`] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(kk:num->V->E) i IN b` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:V`; `y:V`] THEN STRIP_TAC THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP (MATCH_MP th
    (ASSUME `(x:V) IN group_carrier M`))
    (ASSUME `(y:V) IN group_carrier M`)]) o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `beta:V->(V->E)->E`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_mul")) (concl th))) THEN
  SUBGOAL_THEN
   `ring_sum k b (\g. ring_mul k ((beta:V->(V->E)->E) x g) ((g:V->E) y)) =
    ring_sum k b (\g. ring_mul k ((D:(V->E)->V->E) g x) (g y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:V->E` THEN DISCH_TAC THEN
    EXPAND_TAC "D" THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `b = IMAGE (kk:num->V->E) {i | i < n0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:V->E` THEN EQ_TAC THENL
     [DISCH_TAC THEN REMOVE_THEN "kku" (MP_TAC o SPEC `g:V->E`) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "kku" (MP_TAC o SPEC `(kk:num->V->E) i`) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let FLAT_GALOIS_MODULE_DESCENT_EMBEDDING = prove
 (`!(k:A ring) (c:C ring) (e:A->C) R (rc:P ring) (uc:P->C)
    (L:(C->C)->A->A) pr (M:V group) (act:(A->A)->V->V).
        field k /\ field c /\ ring_monomorphism(k,c) e /\
        R subring_of k /\ PID(subring_generated k R) /\
        (!y. y IN ring_carrier k /\
             (!g. g IN group_carrier
                        (galois_group(subring_generated k R,k) (\x. x))
                  ==> g y = y)
             ==> ?a b. a IN ring_carrier(subring_generated k R) /\
                       b IN ring_carrier(subring_generated k R) /\
                       ~(b = ring_0(subring_generated k R)) /\
                       ring_mul k b y = a) /\
        integral_domain rc /\ ring_monomorphism(rc,c) uc /\
        (!y. y IN ring_carrier c /\
             (!t. t IN group_carrier(galois_group(rc,c) uc) ==> t y = y)
             ==> ?a b. a IN ring_carrier rc /\ b IN ring_carrier rc /\
                       ~(b = ring_0 rc) /\ ring_mul c (uc b) y = uc a) /\
        (!t. t IN group_carrier(galois_group(rc,c) uc)
             ==> L t IN group_carrier
                          (galois_group(subring_generated k R,k) (\x. x)) /\
                 !x. x IN ring_carrier k ==> e(L t x) = t(e x)) /\
        (!x. x IN R ==> e x IN IMAGE uc (ring_carrier rc)) /\
        (!y. y IN ring_carrier k /\
             (!g. g IN group_carrier
                        (galois_group(subring_generated k R,k) (\x. x))
                  ==> g y = y) /\
             integral_element (rc,c) uc (e y)
             ==> y IN R) /\
        pr IN R /\ ~(pr = ring_0 k) /\
        (!a. a IN ring_carrier rc /\ ~(a = ring_0 rc)
             ==> ?s d. d IN ring_carrier rc /\
                       ring_mul c (uc a) (uc d) = ring_pow c (e pr) s) /\
        (!n a. a IN ring_carrier rc
               ==> ?z d. z IN R /\ d IN ring_carrier rc /\
                         ring_sub c (uc a) (e z) =
                         ring_mul c (ring_pow c (e pr) n) (uc d)) /\
        abelian_group M /\ FINITE(group_carrier M) /\
        group_action (galois_group(subring_generated k R,k) (\x. x))
                     (group_carrier M) act /\
        (!g. g IN group_carrier
                   (galois_group(subring_generated k R,k) (\x. x))
             ==> group_homomorphism(M,M) (act g)) /\
        (!x g. x IN group_carrier M /\
               g IN group_carrier
                     (galois_group(subring_generated k R,k) (\x. x)) /\
               (!y. y IN fixed_field k
                          {f | f IN group_carrier
                                     (galois_group(subring_generated k R,k)
                                                  (\x. x)) /\
                               act f x = x}
                    ==> g y = y)
               ==> act g x = x) /\
        flat_galois_module (rc,c) uc M (\t. act(L t))
        ==> flat_galois_module (subring_generated k R,k) (\x. x) M act`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k R) = (R:A->bool) /\
    ring_0(subring_generated k R) = ring_0 k /\ R SUBSET ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN
    UNDISCH_TAC `(R:A->bool) subring_of k` THEN SIMP_TAC[subring_of];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(k:A ring,c:C ring) e`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(rc:P ring,c:C ring) uc`))
  THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(subring_generated k R,k) (\x. x))
        ==> ring_homomorphism(k:A ring,k) g /\ !z. z IN R ==> g z = z`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(rc,c) (uc:P->C))
        ==> ring_homomorphism(c:C ring,c) t`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GALOIS_GROUP] THEN
    SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C) pr IN ring_carrier c /\ ~(e pr = ring_0 c) /\
    pr IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(pr:A) IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(R:A->bool) SUBSET ring_carrier k`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `pr:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (uc:P->C) (ring_carrier rc) subring_of c` ASSUME_TAC
  THENL
   [MP_TAC(MATCH_MP SUBRING_RING_IMAGE
      (ASSUME `ring_homomorphism(rc,c) (uc:P->C)`)) THEN
    REWRITE_TAC[ring_image];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rc:P ring`; `c:C ring`; `uc:P->C`;
                 `M:V group`; `\t. (act:(A->A)->V->V) ((L:(C->C)->A->A) t)`]
    FLAT_GALOIS_MODULE_IMP_FUNCTION_ALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(V->C)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`subring_generated k (R:A->bool)`; `k:A ring`; `\x:A. x`;
                 `act:(A->A)->V->V`; `group_carrier(M:V group)`]
    EQUIVARIANT_FUNCTIONS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `n0 = CARD(group_carrier(M:V group))` THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:num->V->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!a. (!i. i < n0 ==> a i IN ring_carrier k) /\
        (!x. x IN group_carrier M
             ==> ring_sum k {i:num | i < n0}
                   (\i. ring_mul k (a i) ((ee:num->V->A) i x)) = ring_0 k)
        ==> {i:num | i < n0 /\ ~(a i = ring_0 k)} = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:num->A` o check (fun th ->
      is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in
       is_imp b && is_forall(rand b) &&
       (let c = snd(strip_forall(rand b)) in
        is_imp c && is_eq(rand c) && rand(rand c) = `ring_0 (k:A ring)`))))
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && is_forall(rand b) &&
     (let c = snd(strip_forall(rand b)) in
      is_imp c && is_eq(rand c) && rand(rand c) = `ring_0 (k:A ring)`)))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subring_generated k R,k) (\x:A. x))
        ==> IMAGE ((act:(A->A)->V->V) g) (group_carrier M) = group_carrier M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subring_generated k R,k) (\x:A. x)`;
      `group_carrier(M:V group)`; `act:(A->A)->V->V`; `g:A->A`]
     GROUP_ACTION_BIJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `group_action (galois_group(subring_generated k R,k) (\x:A. x))
                   (group_carrier M) (act:(A->A)->V->V)` THEN
    REWRITE_TAC[group_action] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rc:P ring`; `c:C ring`; `uc:P->C`;
                 `\t. (act:(A->A)->V->V) ((L:(C->C)->A->A) t)`;
                 `group_carrier(M:V group)`; `S:(V->C)->bool`;
                 `\i:num. RESTRICTION (group_carrier M)
                            (\x:V. (e:A->C)((ee:num->V->A) i x))`;
                 `n0:num`]
    EQUIVARIANT_FUNCTIONS_SUBRING_MULTIPLE_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "IMAGE")) (concl th) &&
        can (find_term ((=) `act:(A->A)->V->V`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`t:C->C`; `x:V`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `(L:(C->C)->A->A) t IN
          group_carrier(galois_group(subring_generated k R,k) (\x. x)) /\
          !y. y IN ring_carrier k ==> (e:A->C)(L t y) = t(e y)`
        STRIP_ASSUME_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(act:(A->A)->V->V) ((L:(C->C)->A->A) t) x IN group_carrier M`
        ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
           `(L:(C->C)->A->A) t IN
            group_carrier(galois_group(subring_generated k R,k) (\x. x))`)
           o check (fun th -> is_forall(concl th) &&
             can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "IMAGE")) (concl th) &&
             can (find_term ((=) `act:(A->A)->V->V`)) (concl th))) THEN
          UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[RESTRICTION] THEN
        TRANS_TAC EQ_TRANS
         `(e:A->C)((L:(C->C)->A->A) t ((ee:num->V->A) i x))` THEN
        CONJ_TAC THENL
         [AP_TERM_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `ee:num->V->A`)) (concl th) &&
            can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "galois_group")) (concl th))) THEN
          ASM_REWRITE_TAC[];
          FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]]];
    DISCH_THEN(X_CHOOSE_THEN `q:P` STRIP_ASSUME_TAC)] THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP
    (CONJ (ASSUME `(q:P) IN ring_carrier rc`)
          (ASSUME `~(q = ring_0 (rc:P ring))`)) o
    check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_pow")) (concl th) &&
      not (can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_sub")) (concl th)) &&
      can (find_term ((=) `uc:P->C`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `d0:P` STRIP_ASSUME_TAC))
  THEN
  ABBREV_TAC `ps = ring_pow k pr t0:A` THEN
  ABBREV_TAC
   `e2 = \i:num. RESTRICTION (group_carrier M)
                   (\x:V. ring_mul k ps ((ee:num->V->A) i x))` THEN
  SUBGOAL_THEN
   `ps IN ring_carrier k /\ ~(ps = ring_0 k) /\ (ps:A) IN R /\
    (e:A->C) ps = ring_pow c (e pr) t0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ps" THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; IN_SUBRING_POW] THEN
    EXPAND_TAC "ps" THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,c) (e:A->C)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN group_carrier M
          ==> (e2:num->V->A) i x = ring_mul k ps ((ee:num->V->A) i x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "e2" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n0
        ==> RESTRICTION (group_carrier M)
              (\x:V. (e:A->C)((e2:num->V->A) i x)) IN S`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier M) (\x:V. (e:A->C)((e2:num->V->A) i x)) =
      ring_mul (product_ring (group_carrier M) (\x:V. (c:C ring)))
        (RESTRICTION (group_carrier M) (\x:V. (uc:P->C) d0))
        (RESTRICTION (group_carrier M)
          (\x. ring_mul c (uc q)
                 (RESTRICTION (group_carrier M)
                   (\x. e((ee:num->V->A) i x)) x)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
      SUBGOAL_THEN
       `(ee:num->V->A) i x IN ring_carrier k /\
        (uc:P->C) q IN ring_carrier c /\ uc d0 IN ring_carrier c /\
        (e:A->C)(ee i x) IN ring_carrier c`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `rc:P ring` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `rc:P ring` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul c ((e:A->C) ps) (e((ee:num->V->A) i x))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k,c) (e:A->C)`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_mul c ((uc:P->C) q) (uc d0) =
                    ring_pow c ((e:A->C) pr) t0`)) THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:C ring) (ring_mul r a b) x =
        ring_mul r b (ring_mul r a x)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC
     `S subring_of product_ring (group_carrier M) (\x:V. (c:C ring))` THEN
    REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (product_ring (group_carrier M) (\x:V. (k:A ring)),
      product_ring (group_carrier M) (\x:V. (c:C ring)))
     (\f:V->A. RESTRICTION (group_carrier M) (\x. (e:A->C)(f x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `i:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\x:V. (k:A ring)`; `group_carrier(M:V group)`; `i:V`]
        RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `B = {f:V->A | f IN ring_carrier
                         (product_ring (group_carrier M) (\x:V. (k:A ring))) /\
                  (!g x. g IN group_carrier
                               (galois_group(subring_generated k R,k)
                                            (\x:A. x)) /\
                         x IN group_carrier M
                         ==> f((act:(A->A)->V->V) g x) = g(f x)) /\
                  RESTRICTION (group_carrier M) (\x:V. (e:A->C)(f x)) IN S}`
  THEN
  SUBGOAL_THEN
   `!f:V->A. f IN B <=>
             f IN ring_carrier
                    (product_ring (group_carrier M) (\x:V. (k:A ring))) /\
             (!g x. g IN group_carrier
                          (galois_group(subring_generated k R,k) (\x. x)) /\
                    x IN group_carrier M
                    ==> f((act:(A->A)->V->V) g x) = g(f x)) /\
             RESTRICTION (group_carrier M) (\x:V. (e:A->C)(f x)) IN S`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier
               (galois_group(subring_generated k R,k) (\x:A. x)) /\
          x IN group_carrier M
          ==> (act:(A->A)->V->V) g x IN group_carrier M`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
      `g IN group_carrier(galois_group(subring_generated k R,k) (\x:A. x))`)
      o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "IMAGE")) (concl th) &&
        can (find_term ((=) `act:(A->A)->V->V`)) (concl th))) THEN
    UNDISCH_TAC `(x:V) IN group_carrier M` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `B subring_of product_ring (group_carrier M) (\x:V. (k:A ring))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `B = {f | f IN ring_carrier
                     (product_ring (group_carrier M) (\x:V. (k:A ring))) /\
               !g x. g IN group_carrier
                            (galois_group(subring_generated k R,k)
                                         (\x:A. x)) /\
                     x IN group_carrier M
                     ==> f((act:(A->A)->V->V) g x) = g(f x)} INTER
          {f | f IN ring_carrier
                     (product_ring (group_carrier M) (\x:V. (k:A ring))) /\
               (\f:V->A. RESTRICTION (group_carrier M)
                           (\x. (e:A->C)(f x))) f IN S}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN SMT_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBRING_OF_INTER THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `product_ring (group_carrier M) (\x:V. (c:C ring))` THEN
      ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL] THEN
    REWRITE_TAC[PRODUCT_RING] THEN
    SUBGOAL_THEN
     `!f x. f IN cartesian_product (group_carrier M)
                   (\i:V. ring_carrier (k:A ring)) /\
            x IN group_carrier M ==> (f:V->A) x IN ring_carrier k`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
      `g IN group_carrier(galois_group(subring_generated k R,k) (\x:A. x))`)
      o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_homomorphism")) (concl th) &&
        can (find_term ((=) `R:A->bool`)) (concl th))) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[RESTRICTION] THEN CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
                  (ASSUME `ring_homomorphism(k:A ring,k) g`);
                 MATCH_MP RING_HOMOMORPHISM_1
                  (ASSUME `ring_homomorphism(k:A ring,k) g`);
                 MATCH_MP RING_HOMOMORPHISM_NEG
                  (ASSUME `ring_homomorphism(k:A ring,k) g`);
                 MATCH_MP RING_HOMOMORPHISM_ADD
                  (ASSUME `ring_homomorphism(k:A ring,k) g`);
                 MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(k:A ring,k) g`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f x. f IN B /\ x IN group_carrier M ==> (f:V->A) x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `(f:V->A) IN B` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN R ==> RESTRICTION (group_carrier M) (\x:V. (a:A)) IN B`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(R:A->bool) SUBSET ring_carrier k`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN ASM_MESON_TAC[];
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(a:A) IN R`) o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "IMAGE")) (concl th) &&
          can (find_term ((=) `uc:P->C`)) (concl th))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `a':P` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier M)
         (\x:V. (e:A->C)(RESTRICTION (group_carrier M) (\x:V. (a:A)) x)) =
        RESTRICTION (group_carrier M) (\x:V. (uc:P->C) a')`
      SUBST1_TAC THENL
       [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n0 ==> (e2:num->V->A) i IN B` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "e2" THEN
      REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SIMP_TAC[RESTRICTION; RING_MUL];
      MAP_EVERY X_GEN_TAC [`g:A->A`; `x:V`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(act:(A->A)->V->V) g x IN group_carrier M /\
        ring_homomorphism(k:A ring,k) g /\ g ps = ps`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(k:A ring,k) g`)];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < n0 /\ x IN group_carrier M
          ==> (ee:num->V->A) i x IN ring_carrier k /\
              (e2:num->V->A) i x IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < n0 ==> a i IN ring_carrier k) /\
        (!x. x IN group_carrier M
             ==> ring_sum k {i | i < n0}
                   (\i. ring_mul k (a i) ((e2:num->V->A) i x)) = ring_0 k)
        ==> {i | i < n0 /\ ~(a i = ring_0 k)} = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `\i. ring_mul k ((a:num->A) i) ps` o
      check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ee:num->V->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "EMPTY")) (concl th))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
       [SYM(MATCH_MP th (ASSUME `(x:V) IN group_carrier M`))]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul (r:A ring) (ring_mul r a p) e =
        ring_mul r a (ring_mul r p e)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `(i:num) < n0` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!x. x IN group_carrier M ==> f x IN ring_carrier k)
        ==> ?a. (!i. i < n0 ==> a i IN ring_carrier k) /\
                !x. x IN group_carrier M
                    ==> (f:V->A) x =
                        ring_sum k {i | i < n0}
                          (\i. ring_mul k (a i) ((e2:num->V->A) i x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:V->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `f:V->A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ee:num->V->A`)) (concl th) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. ring_mul k ((a:num->A) i) (ring_inv k ps)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:A ring) ip p = ring_1 r
      ==> ring_mul r a e = ring_mul r (ring_mul r a ip) (ring_mul r p e)`))
    THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f g x. f IN B /\
             g IN group_carrier
                   (galois_group(subring_generated k R,k) (\x:A. x)) /\
             x IN group_carrier M
             ==> (f:V->A)((act:(A->A)->V->V) g x) = g(f x)) /\
    (!f. f IN B
         ==> RESTRICTION (group_carrier M) (\x:V. (e:A->C)((f:V->A) x)) IN S)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [STRIP_TAC THEN UNDISCH_TAC `(f:V->A) IN B` THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f h. f IN B /\ h IN B
          ==> ring_sum k (group_carrier M)
                (\x. ring_mul k ((f:V->A) x) ((h:V->A) x)) IN R`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:V->A`; `h:V->A`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      (let bd = snd(dest_forall(concl th)) in is_imp bd &&
       can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "integral_element")) (lhand bd)))) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM];
      X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
       `g IN group_carrier(galois_group(subring_generated k R,k)
                                       (\x:A. x))`) o
       check (fun th -> is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
                fst(dest_const t) = "ring_homomorphism")) (concl th) &&
         can (find_term ((=) `R:A->bool`)) (concl th))) THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC RING_SUM_EQUIVARIANT_FIXED THEN
      EXISTS_TAC `(act:(A->A)->V->V) g` THEN ASM_SIMP_TAC[RING_MUL] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(k:A ring,k) g`); RING_MUL];
      SUBGOAL_THEN
       `(e:A->C)(ring_sum k (group_carrier M)
                  (\x. ring_mul k ((f:V->A) x) ((h:V->A) x))) =
        ring_sum c (group_carrier M)
         (\x. ring_mul c (e(f x)) (e(h x)))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`\x. ring_mul k ((f:V->A) x) ((h:V->A) x)`;
                       `group_carrier(M:V group)`]
         (MATCH_MP RING_HOMOMORPHISM_SUM
           (ASSUME `ring_homomorphism(k,c) (e:A->C)`))) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
        REWRITE_TAC[o_THM] THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k,c) (e:A->C)`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC(REWRITE_RULE[]
       (ISPECL [`c:C ring`; `integral_element (rc,c) (uc:P->C)`]
          RING_SUM_CLOSED)) THEN
      ASM_SIMP_TAC[INTEGRAL_ELEMENT_0; INTEGRAL_ELEMENT_ADD] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`rc:P ring`; `c:C ring`; `uc:P->C`;
                       `group_carrier(M:V group)`; `S:(V->C)->bool`;
                       `RESTRICTION (group_carrier M)
                          (\x:V. (e:A->C)((f:V->A) x))`; `x:V`]
          FUNCTION_ALGEBRA_VALUES_INTEGRAL);
        MP_TAC(ISPECL [`rc:P ring`; `c:C ring`; `uc:P->C`;
                       `group_carrier(M:V group)`; `S:(V->C)->bool`;
                       `RESTRICTION (group_carrier M)
                          (\x:V. (e:A->C)((h:V->A) x))`; `x:V`]
          FUNCTION_ALGEBRA_VALUES_INTEGRAL)] THEN
      ASM_SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (R:A->bool)`; `k:A ring`; `\x:A. x`;
                 `group_carrier(M:V group)`; `B:(V->A)->bool`;
                 `e2:num->V->A`; `n0:num`]
    FUNCTION_ALGEBRA_SPANNING_FINITE) THEN
  REWRITE_TAC[RING_MONOMORPHISM_INCLUSION; IMAGE_ID;
    ASSUME `ring_carrier(subring_generated k R) = (R:A->bool)`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (e:A->C) R subring_of c /\
    IMAGE (e:A->C) R SUBSET IMAGE (uc:P->C) (ring_carrier rc) /\
    (e:A->C) pr IN IMAGE e R /\
    (!n a. a IN ring_carrier rc
           ==> ?z d. z IN IMAGE (e:A->C) R /\ d IN ring_carrier rc /\
                     ring_sub c ((uc:P->C) a) z =
                     ring_mul c (ring_pow c (e pr) n) (uc d)) /\
    (!t. t IN group_carrier(galois_group(rc,c) (uc:P->C))
         ==> IMAGE ((act:(A->A)->V->V) ((L:(C->C)->A->A) t))
                   (group_carrier M) = group_carrier M)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `a:P`] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `a:P`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sub")) (concl th) &&
        can (find_term ((=) `uc:P->C`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `d:P`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`(e:A->C) z`; `d:P`] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "IMAGE")) (concl th) &&
        can (find_term ((=) `act:(A->A)->V->V`)) (concl th) &&
        not(can (find_term ((=) `L:(C->C)->A->A`)) (concl th)))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i g x. i < n0 /\ g IN group_carrier(galois_group(rc,c) (uc:P->C)) /\
            x IN group_carrier M
            ==> RESTRICTION (group_carrier M)
                  (\x:V. (e:A->C)((e2:num->V->A) i x))
                  ((act:(A->A)->V->V) ((L:(C->C)->A->A) g) x) =
                g (RESTRICTION (group_carrier M) (\x. e(e2 i x)) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(L:(C->C)->A->A) g IN
      group_carrier(galois_group(subring_generated k R,k) (\x. x)) /\
      !y. y IN ring_carrier k ==> (e:A->C)(L g y) = g(e y)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(act:(A->A)->V->V) ((L:(C->C)->A->A) g) x IN group_carrier M`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `(e:A->C)((L:(C->C)->A->A) g ((e2:num->V->A) i x))` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN
      MATCH_MP_TAC(ASSUME
       `!f g x. f IN B /\
                g IN group_carrier
                      (galois_group(subring_generated k R,k) (\x:A. x)) /\
                x IN group_carrier M
                ==> (f:V->A)((act:(A->A)->V->V) g x) = g(f x)`) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!i. i < n0 ==> a i IN ring_carrier c) /\
        (!x. x IN group_carrier M
             ==> ring_sum c {i:num | i < n0}
                  (\i. ring_mul c (a i)
                        (RESTRICTION (group_carrier M)
                          (\x:V. (e:A->C)((e2:num->V->A) i x)) x)) =
                 ring_0 c)
        ==> !i. i < n0 ==> a i = ring_0 c`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `{i:num | i < n0}`;
                   `group_carrier(M:V group)`;
                   `\(i:num) (x:V). (e2:num->V->A) i x`]
      FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[IN_ELIM_THM; FINITE_NUMSEG_LT] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`i:num`; `x:V`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `x:V`] o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ee:num->V->A`)) (concl th) &&
          can (find_term ((=) `e2:num->V->A`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_carrier")) (concl th) &&
          not (can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_sum")) (concl th)))) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `b:num->A` THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `b:num->A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `e2:num->V->A`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "EMPTY")) (concl th))) THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN MESON_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:V` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:V`) THEN ASM_REWRITE_TAC[RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. (!x. x IN group_carrier M ==> f x IN ring_carrier c)
        ==> ?a. (!i. i < n0 ==> a i IN ring_carrier c) /\
                !x. x IN group_carrier M
                    ==> (f:V->C) x =
                        ring_sum c {i:num | i < n0}
                         (\i. ring_mul c (a i)
                               (RESTRICTION (group_carrier M)
                                 (\x:V. (e:A->C)((e2:num->V->A) i x)) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`c:C ring`;
      `\i:num. RESTRICTION (group_carrier M)
                 (\x:V. (e:A->C)((e2:num->V->A) i x))`;
      `group_carrier(M:V group)`] FUNCTIONS_INDEPENDENT_SPAN) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`i:num`; `x:V`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rc:P ring`; `c:C ring`; `uc:P->C`; `IMAGE (e:A->C) R`;
                 `(e:A->C) pr`;
                 `\t. (act:(A->A)->V->V) ((L:(C->C)->A->A) t)`;
                 `group_carrier(M:V group)`; `S:(V->C)->bool`;
                 `\i:num. RESTRICTION (group_carrier M)
                            (\x:V. (e:A->C)((e2:num->V->A) i x))`;
                 `n0:num`]
    EQUIVARIANT_FUNCTION_ALGEBRA_LATTICE_FRACTIONS) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    (let bd = snd(dest_forall(concl th)) in
     is_imp bd && is_forall(rand bd) &&
     (let cc = snd(strip_forall(rand bd)) in
      is_imp cc && is_eq(rand cc) &&
      rand(rand cc) = `ring_0 (c:C ring)`)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!s. s IN S ==> EXTENSIONAL (group_carrier M) (s:V->C)) /\
    (!f x. f IN S /\ x IN group_carrier M ==> (f:V->C) x IN ring_carrier c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `S subring_of product_ring (group_carrier M) (\x:V. (c:C ring))` THEN
    REWRITE_TAC[subring_of; PRODUCT_RING; SUBSET; IN_CARTESIAN_PRODUCT] THEN
    SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN S
        ==> ?b cq. b IN B /\
                   (!i. i < n0
                        ==> cq i IN IMAGE (uc:P->C) (ring_carrier rc)) /\
                   !x. x IN group_carrier M
                       ==> (s:V->C) x =
                           ring_add c ((e:A->C)(b x))
                            (ring_sum c {i:num | i < n0}
                              (\i. ring_mul c (cq i)
                                     (e((e2:num->V->A) i x))))`
  ASSUME_TAC THENL
 [X_GEN_TAC `s:V->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(s:V->C) IN S`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_pow")) (concl th) &&
        can (find_term ((=) `IMAGE (e:A->C) R`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `b':V->C` (X_CHOOSE_THEN `cq:num->C`
      (X_CHOOSE_THEN `t:num` (X_CHOOSE_THEN `z:num->C`
        STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `?z'. !i. i < n0 ==> (z':num->A) i IN R /\ (e:A->C)(z' i) = z i`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n0`) o SPEC `i:num` o
        check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `z:num->C`)) (concl th) &&
        can (find_term ((=) `IMAGE (e:A->C) R`)) (concl th))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `pt = ring_pow k pr t:A` THEN
    ABBREV_TAC `pinv = ring_inv k (pt:A)` THEN
    SUBGOAL_THEN
     `pt IN ring_carrier k /\ ~(pt = ring_0 k) /\ (pt:A) IN R /\
      pinv IN ring_carrier k /\
      ring_mul c ((e:A->C) pinv) (ring_pow c (e pr) t) = ring_1 c`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `pt IN ring_carrier k /\ ~(pt = ring_0 k) /\ (pt:A) IN R`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "pt" THEN
        ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN; IN_SUBRING_POW];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXPAND_TAC "pinv" THEN ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow c ((e:A->C) pr) t = e pt` SUBST1_TAC THENL
       [EXPAND_TAC "pt" THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(k,c) (e:A->C)`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:A->C)(ring_mul k pinv pt)` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k,c) (e:A->C)`)) THEN
        EXPAND_TAC "pinv" THEN ASM_SIMP_TAC[RING_INV];
        EXPAND_TAC "pinv" THEN ASM_SIMP_TAC[FIELD_MUL_LINV] THEN
        MATCH_ACCEPT_TAC(MATCH_MP RING_HOMOMORPHISM_1
          (ASSUME `ring_homomorphism(k,c) (e:A->C)`))];
      ALL_TAC] THEN
ABBREV_TAC
   `bq = RESTRICTION (group_carrier M)
          (\x:V. ring_sum k {i:num | i < n0}
                  (\i. ring_mul k (ring_mul k ((z':num->A) i) pinv)
                                  ((e2:num->V->A) i x)))` THEN
  SUBGOAL_THEN
   `(!i. i < n0 ==> (z':num->A) i IN ring_carrier k) /\
    (!i. i < n0 ==> (z:num->C) i IN ring_carrier c) /\
    (e:A->C) pinv IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(R:A->bool) SUBSET ring_carrier k`)) THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n0`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `z':num->A`)) (concl th))) THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        concl th = `(R:A->bool) SUBSET ring_carrier k`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
SUBGOAL_THEN
 `!x. x IN group_carrier M ==> (e:A->C)((bq:V->A) x) = (b':V->C) x`
 ASSUME_TAC THENL
 [X_GEN_TAC `x:V` THEN DISCH_TAC THEN EXPAND_TAC "bq" THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
SUBGOAL_THEN
     `(!i. i < n0 ==> (e2:num->V->A) i x IN ring_carrier k) /\
      (!i. i < n0 ==> (e:A->C)(e2 i x) IN ring_carrier c) /\
      (b':V->C) x IN ring_carrier c`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(ASSUME `!f x. f IN S /\ x IN group_carrier M
                                   ==> (f:V->C) x IN ring_carrier c`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
MP_TAC(ISPECL
     [`\i. ring_mul k (ring_mul k ((z':num->A) i) pinv)
                      ((e2:num->V->A) i x)`; `{i:num | i < n0}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (ASSUME `ring_homomorphism(k,c) (e:A->C)`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
TRANS_TAC EQ_TRANS
     `ring_sum c {i:num | i < n0}
       (\i. ring_mul c ((e:A->C) pinv)
              (ring_mul c ((z:num->C) i) (e((e2:num->V->A) i x))))` THEN
    CONJ_TAC THENL
 [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n0`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `z':num->A`)) (concl th) &&
        can (find_term ((=) `z:num->C`)) (concl th))) THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(z:num->C) i`)) THEN
SUBGOAL_THEN `(z':num->A) i IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      concl th = `(R:A->bool) SUBSET ring_carrier k`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e2:num->V->A) i x IN ring_carrier k` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_mul k ((z':num->A) i) pinv`; `(e2:num->V->A) i x`]
    (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,c) (e:A->C)`))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`(z':num->A) i`; `pinv:A`]
    (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k,c) (e:A->C)`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul (r:C ring) (ring_mul r a p) y =
    ring_mul r p (ring_mul r a y)`) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
 W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `b':V->C`)) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_pow")) (concl th))) THEN
    REWRITE_TAC[RESTRICTION; ASSUME `(x:V) IN group_carrier M`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:C ring) p q = ring_1 r
      ==> ring_mul r p (ring_mul r q b) = b`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]];
 ALL_TAC] THEN
MAP_EVERY EXISTS_TAC [`bq:V->A`; `cq:num->C`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:V` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `b':V->C`)) (concl th) &&
      can (find_term ((=) `s:V->C`)) (concl th))) THEN
    REWRITE_TAC[RESTRICTION; ASSUME `(x:V) IN group_carrier M`] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "bq" THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION; ASSUME `(x:V) IN group_carrier M`; RING_SUM];
    (MAP_EVERY X_GEN_TAC [`g:A->A`; `x:V`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
    `g IN group_carrier(galois_group(subring_generated k R,k) (\x:A. x))`) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_homomorphism")) (concl th) &&
      can (find_term ((=) `R:A->bool`)) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_homomorphism")) (concl th) &&
    can (find_term ((=) `R:A->bool`)) (concl th) &&
    can (find_term ((=) `galois_group(subring_generated k R,k) (\x:A. x)`))
        (concl th))) THEN
  SUBGOAL_THEN `(act:(A->A)->V->V) g x IN group_carrier M` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `act:(A->A)->V->V`)) (concl th) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "IMAGE")) (concl th)) &&
      not(can (find_term ((=) `B:(V->A)->bool`)) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "fixed_field")) (concl th)) &&
      not(can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "group_homomorphism")) (concl th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->A) pinv = pinv` ASSUME_TAC THENL
   [MP_TAC(SPEC `pt:A` (MATCH_MP FIELD_HOMOMORPHISM_INV
      (CONJ (ASSUME `field(k:A ring)`)
            (ASSUME `ring_homomorphism(k:A ring,k) g`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "pinv" THEN AP_TERM_TAC THEN
    REMOVE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
EXPAND_TAC "bq" THEN
  REWRITE_TAC[RESTRICTION; ASSUME `(x:V) IN group_carrier M`;
              ASSUME `(act:(A->A)->V->V) g x IN group_carrier M`] THEN
MP_TAC(ISPECL
   [`\i. ring_mul k (ring_mul k ((z':num->A) i) pinv)
                    ((e2:num->V->A) i x)`; `{i:num | i < n0}`]
   (MATCH_MP RING_HOMOMORPHISM_SUM
     (ASSUME `ring_homomorphism(k:A ring,k) g`))) THEN
 ANTS_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `z':num->A`)) (concl th) &&
        not(can (find_term ((=) `z:num->C`)) (concl th)))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `x:V`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ee:num->V->A`)) (concl th) &&
        can (find_term ((=) `e2:num->V->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_carrier")) (concl th) &&
        not (can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th)))) THEN
      ASM_SIMP_TAC[]]; ALL_TAC] THEN
DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(z':num->A) i IN ring_carrier k /\ (g:A->A)(z' i) = z' i /\
    (e2:num->V->A) i x IN ring_carrier k /\
    e2 i ((act:(A->A)->V->V) g x) = g(e2 i x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `z':num->A`)) (concl th) &&
        not(can (find_term ((=) `z:num->C`)) (concl th)))) THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(i:num) < n0`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `z':num->A`)) (concl th) &&
        can (find_term ((=) `z:num->C`)) (concl th))) THEN
      STRIP_TAC THEN REMOVE_THEN "fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `x:V`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ee:num->V->A`)) (concl th) &&
        can (find_term ((=) `e2:num->V->A`)) (concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_carrier")) (concl th) &&
        not (can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th)))) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC(ASSUME
       `!f g x. f IN B /\
                g IN group_carrier
                      (galois_group(subring_generated k R,k) (\x:A. x)) /\
                x IN group_carrier M
                ==> (f:V->A)((act:(A->A)->V->V) g x) = g(f x)`) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `e2:num->V->A`)) (concl th) &&
        can (find_term ((=) `B:(V->A)->bool`)) (concl th) &&
        not(can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ring_sum")) (concl th)))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_mul k ((z':num->A) i) pinv`; `(e2:num->V->A) i x`]
    (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k:A ring,k) g`))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN TRY(MATCH_MP_TAC RING_MUL) THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`(z':num->A) i`; `pinv:A`]
    (MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(k:A ring,k) g`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);
    SUBGOAL_THEN
     `RESTRICTION (group_carrier M) (\x:V. (e:A->C)((bq:V->A) x)) = b'`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_UNIQUE] THEN CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ASM_REWRITE_TAC[]]];
 ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g. g IN group_carrier(galois_group(subring_generated k R,k) (\x:A. x))
         ==> group_homomorphism(M,M) ((act:(A->A)->V->V) g) /\
             IMAGE (act g) (group_carrier M) = group_carrier M) /\
    (!a. a IN IMAGE (uc:P->C) (ring_carrier rc)
         ==> RESTRICTION (group_carrier M) (\x:V. a) IN S) /\
    (!f. f IN ring_carrier(product_ring (group_carrier M) (\x:V. (k:A ring))) /\
         RESTRICTION (group_carrier M) (\x. (e:A->C)(f x)) IN S /\
         (!g x. g IN group_carrier
                      (galois_group(subring_generated k R,k) (\x. x)) /\
                x IN group_carrier M
                ==> f((act:(A->A)->V->V) g x) = g(f x))
         ==> f IN B)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN CONJ_TAC THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:V->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `R:A->bool`;
                 `IMAGE (uc:P->C) (ring_carrier rc)`; `M:V group`;
                 `act:(A->A)->V->V`; `S:(V->C)->bool`; `B:(V->A)->bool`;
                 `e2:num->V->A`; `n0:num`]
    FUNCTION_ALGEBRA_INVARIANT_COMULTIPLICATION_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ring_homomorphism")) (concl th) &&
    can (find_term ((=) `R:A->bool`)) (concl th) &&
    can (find_term ((=) `galois_group(subring_generated k R,k) (\x:A. x)`))
        (concl th))) THEN
  MP_TAC(ISPECL [`subring_generated k (R:A->bool)`; `k:A ring`; `\x:A. x`;
                 `M:V group`; `act:(A->A)->V->V`; `B:(V->A)->bool`]
    FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    REWRITE_TAC[RING_MONOMORPHISM_INCLUSION];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    REWRITE_TAC[ASSUME `ring_carrier(subring_generated k R) = (R:A->bool)`]
    THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    (X_GEN_TAC `f:V->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:V->A) IN ring_carrier
                 (product_ring (group_carrier M) (\x:V. (k:A ring))) /\
    RESTRICTION (group_carrier M) (\x:V. (e:A->C)(f x)) IN S`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(f:V->A) IN B` THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in is_iff b &&
     rand(lhand b) = `B:(V->A)->bool`))) THEN
 CONJ_TAC THENL
 [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION; ASSUME `(x:V) IN group_carrier M`] THEN
MATCH_MP_TAC(ASSUME `!f x. f IN B /\ x IN group_carrier M
                           ==> (f:V->A) x IN ring_carrier k`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
 CONJ_TAC THENL
 [MAP_EVERY X_GEN_TAC [`g:A->A`; `x:V`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:(A->A)->V->V) g x IN group_carrier M /\
      group_inv M x IN group_carrier M /\
      group_homomorphism(M,M) ((act:(A->A)->V->V) g)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
REWRITE_TAC[RESTRICTION] THEN
    REWRITE_TAC[ASSUME `(act:(A->A)->V->V) g x IN group_carrier M`;
                ASSUME `(x:V) IN group_carrier M`] THEN
    REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_INV
      (ASSUME `group_homomorphism(M,M) ((act:(A->A)->V->V) g)`))
      (ASSUME `(x:V) IN group_carrier M`))] THEN
    MATCH_MP_TAC(ASSUME
     `!f g x. f IN B /\
              g IN group_carrier
                    (galois_group(subring_generated k R,k) (\x:A. x)) /\
              x IN group_carrier M
              ==> (f:V->A)((act:(A->A)->V->V) g x) = g(f x)`) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
 SUBGOAL_THEN
     `RESTRICTION (group_carrier M)
       (\x:V. (e:A->C)(RESTRICTION (group_carrier M)
                         (\x. (f:V->A)(group_inv M x)) x)) =
      RESTRICTION (group_carrier M)
       (\x. RESTRICTION (group_carrier M) (\x. e(f x)) (group_inv M x))`
    SUBST1_TAC THENL
 [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:V` THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `group_inv M (x:V) IN group_carrier M` ASSUME_TAC THENL
       [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[RESTRICTION; ASSUME `(x:V) IN group_carrier M`;
                  ASSUME `group_inv M (x:V) IN group_carrier M`];
 FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME
    `RESTRICTION (group_carrier M) (\x:V. (e:A->C)((f:V->A) x)) IN S`) o
    check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "group_inv")) (concl th) &&
        can (find_term ((=) `S:(V->C)->bool`)) (concl th))) THEN
  REWRITE_TAC[]]]]);
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Unramified modules.                                                       *)
(* Let k be Galois over its prime field k0, of characteristic 0, p a prime,  *)
(* and M a finite abelian group on which the Galois group G of Z_(p) acts by *)
(* automorphisms at finite level, with the inertia group at every place over *)
(* p acting trivially (the condition of galrep.ml's                          *)
(* galois_rep_unramified_at). Then M is a flat Galois module over Z_(p)      *)
(* (FLAT_GALOIS_MODULE_UNRAMIFIED). Let B be the set of G-equivariant        *)
(* functions M -> k with values in every place over p. It is a subring       *)
(* containing Z_(p) and closed under f(x^-1)                                 *)
(* (UNRAMIFIED_FUNCTION_ALGEBRA_SUBRING), and the sum over M of such a       *)
(* function is G-fixed and in every place over p, so in Z_(p)                *)
(* (UNRAMIFIED_FUNCTION_ALGEBRA_SUM). For an equivariant basis e of the      *)
(* functions M -> k, a nonzero integer multiple of all its values is an      *)
(* algebraic integer (QBAR_INTEGRAL_MULTIPLE and                             *)
(* QBAR_INTEGRAL_MULTIPLE_FINITE, with RING_OF_INTEGERS_RING_OF_INT_MUL), so *)
(* lies in every place, and the multiples of the e_i lie in B. So B is       *)
(* finite over Z_(p) and separates points                                    *)
(* (FUNCTION_ALGEBRA_SPANNING_FINITE), and it has a free basis that is also  *)
(* a basis of all functions M -> k (FUNCTION_ALGEBRA_FREE_BASIS_PID,         *)
(* finflat.ml's EQUIVARIANT_FUNCTIONS_INDEPENDENT). The fibre B/pB is        *)
(* reduced: if f^n = p h with f and h in B, at each place (v,m) over p each  *)
(* value y = f(x) is fixed by the inertia group, which acts trivially on M,  *)
(* so qbar.ml's QBAR_INERTIA_GROUP_FIXED_DVR gives a DVR in v with           *)
(* uniformizer p containing y and h(x), where y^n = p h(x) makes p divide y  *)
(* (QBAR_INERTIA_FIXED_POWER_DIVIDES;                                        *)
(* QBAR_INERTIA_GROUP_INTEGERS_SUBSET_VALUATION compares the inertia groups  *)
(* of O_k and of v); so f/p is in B (UNRAMIFIED_FUNCTION_ALGEBRA_DIVIDE). A  *)
(* free algebra over a local ring with maximal ideal (q), finite residue     *)
(* field and reduced fibre has a unit discriminant                           *)
(* (BASIS_DISCRIMINANT_UNIT_REDUCED_FIBRE, by finflat.ml's                   *)
(* BASIS_DISCRIMINANT_QUOTIENT_RING_SING and ANT/finite_field_trace.ml's     *)
(* BASIS_DISCRIMINANT_EQ_0_FINITE: over a finite field a free algebra has    *)
(* nonzero discriminant exactly when it is reduced). So the basis of B has a *)
(* dual basis for sum_x f(x) g(x) (finflat.ml's FREE_BASIS_TRACE_DUAL with   *)
(* FUNCTION_ALGEBRA_TRACE_SUM). The pairings sum_y d_l(y) sum_x d_j(x) f(xy) *)
(* of the dual basis with f in B are G-fixed (finflat.ml's                   *)
(* EQUIVARIANT_CONVOLUTION_SUM) and in every place over p, so in Z_(p), and  *)
(* B is closed under the comultiplication                                    *)
(* (FUNCTION_ALGEBRA_COMULTIPLICATION_DUAL).                                 *)
(* FLAT_GALOIS_MODULE_FUNCTION_ALGEBRA then applies.                         *)
(* ------------------------------------------------------------------------- *)

let BASIS_DISCRIMINANT_UNIT_REDUCED_FIBRE = prove
 (`!(r:A ring) (s:B ring) h n w q.
        local_ring r /\ maximal_ideal r (ideal_generated r {q}) /\
        q IN ring_carrier r /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {q}))) /\
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
        (!x m. x IN ring_carrier s /\
               ring_pow s x m IN ideal_generated s {h q}
               ==> x IN ideal_generated s {h q})
        ==> ring_unit r (basis_discriminant (r,s) h n w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) q IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `I0 = ideal_generated r {q:A}` THEN
  ABBREV_TAC `J = ideal_generated s {(h:A->B) q}` THEN
  SUBGOAL_THEN `ring_ideal r (I0:A->bool) /\ ring_ideal s (J:B->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["I0"; "J"] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `I0:A->bool`;
                 `J:B->bool`] QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN MAP_EVERY EXPAND_TAC ["I0"; "J"] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
    REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL];
    DISCH_THEN(X_CHOOSE_THEN `g:(A->bool)->(B->bool)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:num`; `w:num->B`;
                 `q:A`; `g:(A->bool)->(B->bool)`]
    BASIS_DISCRIMINANT_QUOTIENT_RING_SING) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `n:num`; `w:num->B`;
                 `q:A`; `g:(A->bool)->(B->bool)`]
    FREE_BASIS_QUOTIENT_RING_SING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`quotient_ring r (I0:A->bool)`; `quotient_ring s (J:B->bool)`;
                 `g:(A->bool)->(B->bool)`; `n:num`;
                 `\i. ring_coset s (J:B->bool) ((w:num->B) i)`]
    BASIS_DISCRIMINANT_EQ_0_FINITE) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  MATCH_MP_TAC(TAUT `~q /\ (~p ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    REWRITE_TAC[ring_nilpotent; IMP_CONJ] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_pow (quotient_ring s J) (ring_coset s J y) m =
                  ring_coset s (J:B->bool) (ring_pow s y m)`
    SUBST_ALL_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW (MATCH_MP
        RING_HOMOMORPHISM_RING_COSET (ASSUME `ring_ideal s (J:B->bool)`)))
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `ring_pow s (y:B) m`]
      RING_COSET_EQ_IDEAL) THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `y:B`] RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[RING_POW] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
  SUBGOAL_THEN `basis_discriminant (r,s) (h:A->B) n w IN ring_carrier r`
  ASSUME_TAC THENL [REWRITE_TAC[basis_discriminant; RING_DET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `I0:A->bool`;
                 `basis_discriminant (r,s) (h:A->B) n w`]
    RING_COSET_EQ_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `maximal_ideal r (I0:A->bool)` THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Flat Galois representations. galois_rep_flat_at (k,l) h a j r p, in the   *)
(* argument order with p last as in galois_rep_det_cyclotomic: a/j is        *)
(* finite, and at every level J with a/J finite, (a/J)^N with matrix_action  *)
(* of the reduction of r is a flat Galois module over Z_(p) =                *)
(* subring_generated l (rat_localized_at l p) with u = \x. x. Its Galois     *)
(* group consists of all automorphisms of l fixing Z_(p), that is all        *)
(* automorphisms of l, which is galois_group(k,l) h exactly when h(k) is the *)
(* prime field. galois_rep_flat_at_place (k,l) h a j r (v,m) is the same     *)
(* over O = v INTER fixed_field l D, D the decomposition group of m (the     *)
(* local form L1). When l is Galois over its prime field and (v,m) is over   *)
(* p, Z_(p) SUBSET O, so global flatness gives flatness at each place over p *)
(* (GALOIS_REP_FLAT_AT_IMP_PLACE, by finflat.ml's                            *)
(* FLAT_GALOIS_MODULE_BASE_CHANGE). For (k,h) = (k0,I), and an adic          *)
(* representation r over a local Noetherian ring a with j proper, the        *)
(* converse holds (GALOIS_REP_FLAT_AT_PLACE_IFF): an ideal J of a with a/J   *)
(* finite contains a power of j (IDEAL_POW_SUBSET_FINITE_QUOTIENT: the       *)
(* powers of an x in j repeat mod J, and 1 - x^d is a unit, so x lies in the *)
(* radical of J), so the reduction of r mod J is at finite level             *)
(* (GALOIS_REP_ADIC_FINITE_LEVEL_QUOTIENT), and FLAT_GALOIS_MODULE_OF_PLACE  *)
(* applies to the level module (a/J)^N. Flatness passes along a coefficient  *)
(* map f: a -> b with b/j' finite, when r is a matrix over a on the Galois   *)
(* group (GALOIS_REP_FLAT_AT_BASE_CHANGE): at a level J of b, a/I with I the *)
(* preimage of J embeds in b/J, and the level module of b is pushed forward  *)
(* from that of a. It descends to c along jointly injective maps fa, fb into *)
(* finite rings a and b (GALOIS_REP_FLAT_AT_JOINT): (c/0)^N embeds           *)
(* equivariantly in (a/0)^N x (b/0)^N, a preimage of a flat module, and      *)
(* (c/J)^N is pushed forward from it. Unramified representations are flat    *)
(* (F3f). For a representation rho over a finite ring b at finite level and  *)
(* unramified at p, b^N with matrix_action is a flat Galois module over      *)
(* Z_(p) (FLAT_GALOIS_MODULE_MATRIX_ACTION_UNRAMIFIED, by                    *)
(* FLAT_GALOIS_MODULE_UNRAMIFIED). So a representation over a with a/j       *)
(* finite, at finite level and unramified at p, is flat at p                 *)
(* (GALOIS_REP_FLAT_AT_UNRAMIFIED), in particular a residual representation  *)
(* over a finite field with j = {0}                                          *)
(* (GALOIS_REP_FLAT_AT_RESIDUAL_UNRAMIFIED), and so is an adic               *)
(* representation over a local Noetherian ring                               *)
(* (GALOIS_REP_FLAT_AT_UNRAMIFIED_ADIC, by                                   *)
(* GALOIS_REP_ADIC_FINITE_LEVEL_QUOTIENT).                                   *)
(* ------------------------------------------------------------------------- *)

let galois_rep_flat_at = new_definition
 `galois_rep_flat_at (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                     (r:(B->B)->R^N^N) p <=>
        FINITE(ring_carrier(quotient_ring a j)) /\
        !J. ring_ideal a J /\ FINITE(ring_carrier(quotient_ring a J))
            ==> flat_galois_module
                  (subring_generated l (rat_localized_at l p),l) (\x. x)
                  (FST(free_module (quotient_ring a J)
                                   {i | i < dimindex(:N)}))
                  (matrix_action (quotient_ring a J)
                     (\g. ring_matrix_map (ring_coset a J) (r g)))`;;

let GALOIS_REP_FLAT_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) h (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^N^N) p.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        ring_homomorphism(a,b) f /\ FINITE(ring_carrier(quotient_ring b j')) /\
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated l (rat_localized_at l p),l) (\x. x))
             ==> ring_matrix a (r g)) /\
        galois_rep_flat_at (k,l) h a j r p
        ==> galois_rep_flat_at (k,l) h b j' (\g. ring_matrix_map f (r g)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_flat_at] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `J:S->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  ABBREV_TAC `Ia = {x | x IN ring_carrier a /\ (f:R->S) x IN J}` THEN
  SUBGOAL_THEN `ring_ideal (a:R ring) Ia` ASSUME_TAC THENL
   [EXPAND_TAC "Ia" THEN MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `b:S ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`; `Ia:R->bool`;
                 `J:S->bool`; `r:(B->B)->R^N^N`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Ia" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `fb = ring_quotient_lift (a:R ring) Ia (ring_coset (b:S ring) J o f)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!c d. c IN ring_carrier(quotient_ring (a:R ring) Ia) /\
          d IN ring_carrier(quotient_ring a Ia) /\
          (fb:(R->bool)->S->bool) c = fb d
          ==> c = d`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                 FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:R` THEN DISCH_TAC THEN X_GEN_TAC `y:R` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:R->S) x IN ring_carrier b /\ f y IN ring_carrier b`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ] THEN EXPAND_TAC "Ia" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
      check (fun th -> concl th = `ring_homomorphism(a:R ring,b:S ring) f`));
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (a:R ring) Ia))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`fb:(R->bool)->S->bool`;
                   `ring_carrier(quotient_ring (a:R ring) Ia)`]
      FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ring_carrier(quotient_ring (b:S ring) J)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `c:R->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `quotient_ring (a:R ring) Ia` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Ia:R->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "flat_galois_module")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`; `dimindex(:N)`; `quotient_ring (a:R ring) Ia`;
    `quotient_ring (b:S ring) J`; `fb:(R->bool)->S->bool`;
    `matrix_action (quotient_ring (a:R ring) Ia)
       (\g. ring_matrix_map (ring_coset a Ia) ((r:(B->B)->R^N^N) g))`;
    `matrix_action (quotient_ring (b:S ring) J)
       (\g. ring_matrix_map (ring_coset b J)
              (ring_matrix_map (f:R->S) ((r:(B->B)->R^N^N) g)))`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  CONJ_TAC THEN X_GEN_TAC `g:B->B` THENL
   [DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN EXISTS_TAC `b:S ring` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN EXISTS_TAC `a:R ring` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `x:R` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN SET_TAC[]];
    X_GEN_TAC `v:num->R->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let GALOIS_REP_FLAT_AT_JOINT = prove
 (`!(k:A ring) (l:B ring) h (c:R ring) jc (a:S ring) ja (b:U ring) jb
    (fa:R->S) (fb:R->U) (r:(B->B)->R^N^N) p.
        ring_char l = 0 /\
        galois_extension(subfield_generated l {},l) I /\ prime p /\
        ring_homomorphism(c,a) fa /\ ring_homomorphism(c,b) fb /\
        FINITE(ring_carrier a) /\ FINITE(ring_carrier b) /\
        (!x. x IN ring_carrier c /\ fa x = ring_0 a /\ fb x = ring_0 b
             ==> x = ring_0 c) /\
        FINITE(ring_carrier(quotient_ring c jc)) /\
        (!g. g IN group_carrier
                   (galois_group
                     (subring_generated l (rat_localized_at l p),l) (\x. x))
             ==> ring_matrix c (r g)) /\
        galois_rep_flat_at (k,l) h a ja (\g. ring_matrix_map fa (r g)) p /\
        galois_rep_flat_at (k,l) h b jb (\g. ring_matrix_map fb (r g)) p
        ==> galois_rep_flat_at (k,l) h c jc r p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_flat_at] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `J:R->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION;
                  ALGEBRAIC_IMP_FIELD_EXTENSION; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DVR) THEN
  MP_TAC(ISPECL [`l:B ring`; `p:num`] RAT_LOCALIZED_AT_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{ring_0(a:S ring)}` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:S->bool`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{ring_0(b:U ring)}` o check (fun th ->
    is_forall(concl th) &&
    type_of(fst(dest_forall(concl th))) = `:U->bool`)) THEN
  ASM_SIMP_TAC[RING_IDEAL_0; QUOTIENT_RING_CARRIER; SIMPLE_IMAGE;
               FINITE_IMAGE] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`c:R ring`; `a:S ring`; `fa:R->S`; `{ring_0(c:R ring)}`;
                 `{ring_0(a:S ring)}`; `r:(B->B)->R^N^N`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  MP_TAC(ISPECL [`c:R ring`; `b:U ring`; `fb:R->U`; `{ring_0(c:R ring)}`;
                 `{ring_0(b:U ring)}`; `r:(B->B)->R^N^N`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  MP_TAC(ISPECL [`c:R ring`; `c:R ring`; `\x:R. x`; `{ring_0(c:R ring)}`;
                 `J:R->bool`; `r:(B->B)->R^N^N`]
    MATRIX_ACTION_QUOTIENT_MAP) THEN
  ASM_SIMP_TAC[RING_IDEAL_0; IN_SING; NOT_IN_EMPTY; RING_HOMOMORPHISM_ID;
               RING_MATRIX_MAP_ID;
               MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(c:R ring,a:S ring) fa`);
               MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(c:R ring,b:U ring) fb`)] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_0; ring_ideal; SUBSET; IN_SING; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY ABBREV_TAC
   [`fj = ring_quotient_lift (c:R ring) {ring_0 c} (ring_coset c J o (\x. x))`;
    `fa0 = ring_quotient_lift (c:R ring) {ring_0 c}
             (ring_coset (a:S ring) {ring_0 a} o fa)`;
    `fb0 = ring_quotient_lift (c:R ring) {ring_0 c}
             (ring_coset (b:U ring) {ring_0 b} o fb)`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier(quotient_ring (c:R ring) {ring_0 c}) /\
          y IN ring_carrier(quotient_ring c {ring_0 c}) /\
          (fa0:(R->bool)->S->bool) x = fa0 y /\
          (fb0:(R->bool)->U->bool) x = fb0 y
          ==> x = y`
  ASSUME_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_0; IMP_CONJ;
             RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:R` THEN DISCH_TAC THEN X_GEN_TAC `y:R` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(fa:R->S) x IN ring_carrier a /\ fa y IN ring_carrier a /\
      (fb:R->U) x IN ring_carrier b /\ fb y IN ring_carrier b`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_0; IN_SING; NOT_IN_EMPTY;
                 RING_SUB_EQ_0;
                 RING_SUB] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:R ring`; `x:R`; `y:R`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_REFL;
                 MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(c:R ring,a:S ring) fa`);
                 MATCH_MP RING_HOMOMORPHISM_SUB
                  (ASSUME `ring_homomorphism(c:R ring,b:U ring) fb`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `flat_galois_module (subring_generated l (rat_localized_at l p),l) (\x:B. x)
      (FST(free_module (quotient_ring (c:R ring) {ring_0 c})
                       {i | i < dimindex(:N)}))
      (matrix_action (quotient_ring c {ring_0 c})
         (\g. ring_matrix_map (ring_coset c {ring_0 c})
                ((r:(B->B)->R^N^N) g)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
      `\x:B. x`;
      `prod_group
        (FST(free_module (quotient_ring (a:S ring) {ring_0 a})
                         {i | i < dimindex(:N)}))
        (FST(free_module (quotient_ring (b:U ring) {ring_0 b})
                         {i | i < dimindex(:N)}))`;
      `\g (x,y). matrix_action (quotient_ring (a:S ring) {ring_0 a})
                   (\g. ring_matrix_map (ring_coset a {ring_0 a})
                          (ring_matrix_map (fa:R->S)
                                           ((r:(B->B)->R^N^N) g)))
                   g x,
                 matrix_action (quotient_ring (b:U ring) {ring_0 b})
                   (\g. ring_matrix_map (ring_coset b {ring_0 b})
                          (ring_matrix_map (fb:R->U) (r g)))
                   g y`;
      `FST(free_module (quotient_ring (c:R ring) {ring_0 c})
                       {i | i < dimindex(:N)})`;
      `matrix_action (quotient_ring (c:R ring) {ring_0 c})
         (\g. ring_matrix_map (ring_coset c {ring_0 c})
                ((r:(B->B)->R^N^N) g))`;
      `\v. residue_vector (dimindex(:N)) (fa0:(R->bool)->S->bool) v,
           residue_vector (dimindex(:N)) (fb0:(R->bool)->U->bool) v`]
     FLAT_GALOIS_MODULE_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FLAT_GALOIS_MODULE_PROD THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION];
      REWRITE_TAC[group_monomorphism; GROUP_HOMOMORPHISM_PAIRWISE; o_DEF;
                  FST; SND; ETA_AX] THEN
      CONJ_TAC THENL
       [CONJ_TAC THEN
        FIRST_ASSUM((fun th ->
          MP_TAC(CONJUNCT1(MATCH_MP
           (ISPEC `dimindex(:N)` RESIDUE_VECTOR_RING_HOMOMORPHISM) th)) THEN
          SIMP_TAC[MODULE_HOMOMORPHISM_GEN; FST] THEN NO_TAC) o
          check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
            fst(dest_const(fst(strip_comb(concl th)))) =
            "ring_homomorphism"));
        MAP_EVERY X_GEN_TAC [`x:num->R->bool`; `y:num->R->bool`] THEN
        REWRITE_TAC[PAIR_EQ; CARRIER_FREE_MODULE; IN_ELIM_THM;
                    residue_vector; RESTRICTION_EXTENSION; o_THM] THEN
        STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
        EXISTS_TAC `{i:num | i < dimindex(:N)}` THEN
        ASM_REWRITE_TAC[MESON[IN]
         `!s (f:num->R->bool). f IN EXTENSIONAL s <=> EXTENSIONAL s f`] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_var t && fst(dest_var t) = "fb0"))
            (concl th) &&
          can (find_term (fun t -> is_var t && fst(dest_var t) = "fa0"))
            (concl th))) THEN
        ASM_SIMP_TAC[]];
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        let c = concl th in
        is_forall c &&
        (let b = snd(strip_forall c) in
         is_imp b && is_eq(rand b) && is_var(lhs(rand b)))))) THEN
      MAP_EVERY X_GEN_TAC [`g:B->B`; `x:num->R->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix (c:R ring) ((r:(B->B)->R^N^N) g)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[PAIR_EQ] THEN
      MP_TAC(ISPECL
       [`quotient_ring (c:R ring) {ring_0 c}`;
        `\g. ring_matrix_map (ring_coset (c:R ring) {ring_0 c})
               ((r:(B->B)->R^N^N) g)`; `g:B->B`]
        MODULE_HOMOMORPHISM_MATRIX_ACTION) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
        EXISTS_TAC `c:R ring` THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_0] THEN SET_TAC[];
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    let c = concl th in
    is_forall c &&
    (let b = snd(strip_forall c) in
     is_imp b && is_eq(rand b) && is_var(lhs(rand b)))))) THEN
  MATCH_MP_TAC(ISPECL
   [`subring_generated l (rat_localized_at l p:B->bool)`; `l:B ring`;
    `\x:B. x`; `dimindex(:N)`; `quotient_ring (c:R ring) {ring_0 c}`;
    `quotient_ring (c:R ring) J`; `fj:(R->bool)->R->bool`;
    `matrix_action (quotient_ring (c:R ring) {ring_0 c})
       (\g. ring_matrix_map (ring_coset c {ring_0 c}) ((r:(B->B)->R^N^N) g))`;
    `matrix_action (quotient_ring (c:R ring) J)
       (\g. ring_matrix_map (ring_coset c J) ((r:(B->B)->R^N^N) g))`]
   FLAT_GALOIS_MODULE_FREE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_INCLUSION] THEN
  CONJ_TAC THEN X_GEN_TAC `g:B->B` THENL
   [DISCH_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_MATRIX_ACTION THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `c:R ring` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN SET_TAC[];
    X_GEN_TAC `v:num->R->bool` THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;
