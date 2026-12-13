(* ========================================================================= *)
(* Strictly ordinary deformations of 2-dimensional representations.          *)
(* Fix subsets D and N of the group (a decomposition group and its inertia   *)
(* subgroup) and psi with values in l (the cyclotomic character). A lift     *)
(* rho to an Artinian local l-algebra (a,h,p) is strictly ordinary           *)
(* (strict_ordinary_condition D N psi) if there is a u in a^2 with a unit    *)
(* coordinate such that each g in D maps u to (h(psi g) z) u and every v to  *)
(* z v + c u, for some z and c in a, and each g in N maps every v to         *)
(* v + c u: the line a u is stable under D, which acts on it by h(psi g) z   *)
(* and on a^2/a u by z, and N acts trivially on a^2/a u. This is a           *)
(* refinement of Mazur's I-ordinary representations                          *)
(* (Cornell-Silverman-Stevens, Mazur's chapter, Section 30, Proposition 1,   *)
(* pp. 304-305).                                                             *)
(*                                                                           *)
(* The condition has the four closure properties of defcondbase.ml:          *)
(* invariance under strict equivalence (STRICT_ORDINARY_CONDITION_STRICT),   *)
(* stability under pushforward (STRICT_ORDINARY_CONDITION_PUSHFORWARD),      *)
(* validity over copies of the residue field when rb is strictly ordinary    *)
(* (STRICT_ORDINARY_CONDITION_RESIDUE_FIELD), and detection along jointly    *)
(* injective pairs when some s in both D and N has pl(psi s) <> 1            *)
(* (STRICT_ORDINARY_CONDITION_JOINT; Mazur, Section 30, Proposition 3,       *)
(* p. 306, for I-ordinary representations).                                  *)
(* With continuity, its                                                      *)
(* tangent cocycles form a subgroup between the principal and the continuous *)
(* crossed homomorphisms (STRICT_ORDINARY_CONDITION_COCYCLES): the           *)
(* hypotheses that detlocal.ml's Selmer theorems take at a place. The        *)
(* tangent cocycles themselves are those cohomologous to a cocycle whose     *)
(* values c(g) o rb(g) have the residual shape                               *)
(* (STRICT_ORDINARY_CONDITION_TANGENT;                                       *)
(* STRICT_ORDINARY_CONDITION_TANGENT_LINE fixes the line when some s in D    *)
(* and N has pl(psi s) <> 1).                                                *)
(*                                                                           *)
(* The proofs use coordinates on a^2 = free_module a {i | i < 2}: an         *)
(* endomorphism M maps every v to z v + c u exactly when two polynomial      *)
(* identities in u, z and the entries of M hold                              *)
(* (FREE_MODULE_2_LINE_CONDITION), so stable lines pass along ring           *)
(* homomorphisms (FREE_MODULE_2_LINE_CONDITION_HOMOMORPHIC) and are detected *)
(* by jointly injective pairs (FREE_MODULE_2_JOINT_LINE).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 44 theorems of this file are kept.  *)

needs "ANT/algmisc.ml";;
needs "FLT/contlocal.ml";;

(* ------------------------------------------------------------------------- *)
(* Ring identities with arbitrary atoms. RING_ATOMS_TAC proves a goal built  *)
(* from ring equations by RING_RULE, after abstracting the subterms that are *)
(* not ring operations; RING_ASM_ATOMS_TAC first adds the equations among    *)
(* the assumptions whose atoms occur in the goal.                            *)
(* RING_HOMOMORPHISMS_FACTS_TAC adds the operation and carrier facts of each *)
(* ring homomorphism among the assumptions.                                  *)
(* ------------------------------------------------------------------------- *)

let RING_ATOMS_TAC : tactic =
  let ring_fns = ["ring_add"; "ring_sub"; "ring_mul"] in
  let rec atoms tm acc =
    let h,args = strip_comb tm in
    match h with
      Const(c,_) when mem c ring_fns && length args = 3 ->
        atoms (el 1 args) (atoms (el 2 args) acc)
    | Const("ring_neg",_) when length args = 2 -> atoms (el 1 args) acc
    | Const("ring_pow",_) when length args = 3 && is_numeral(el 2 args) ->
        atoms (el 1 args) acc
    | Const(("ring_0" | "ring_1"),_) when length args = 1 -> acc
    | Const(("ring_of_num" | "ring_of_int"),_) when length args = 2 -> acc
    | _ -> if exists (aconv tm) acc then acc else tm::acc in
  let rec fatoms tm acc =
    if is_neg tm then fatoms (rand tm) acc
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
      fatoms (lhand tm) (fatoms (rand tm) acc)
    else if is_eq tm then atoms (lhs tm) (atoms (rhs tm) acc)
    else if tm = `T` || tm = `F` then acc
    else failwith "RING_ATOMS_TAC: unhandled formula" in
  fun (asl,w as g) ->
    let ats = fatoms w [] in
    let vs = map (fun t -> genvar(type_of t)) ats in
    let w' = subst (zip vs ats) w in
    let th = RING_RULE (list_mk_forall(vs,w')) in
    MATCH_MP_TAC (ISPECL ats th) g;;

let RING_ASM_ATOMS_TAC : tactic =
  let ring_fns = ["ring_add"; "ring_sub"; "ring_mul"] in
  let rec atoms tm acc =
    let h,args = strip_comb tm in
    match h with
      Const(c,_) when mem c ring_fns && length args = 3 ->
        atoms (el 1 args) (atoms (el 2 args) acc)
    | Const("ring_neg",_) when length args = 2 -> atoms (el 1 args) acc
    | Const("ring_pow",_) when length args = 3 && is_numeral(el 2 args) ->
        atoms (el 1 args) acc
    | Const(("ring_0" | "ring_1"),_) when length args = 1 -> acc
    | Const(("ring_of_num" | "ring_of_int"),_) when length args = 2 -> acc
    | _ -> if exists (aconv tm) acc then acc else tm::acc in
  let rec fatoms tm acc =
    if is_neg tm then fatoms (rand tm) acc
    else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
      fatoms (lhand tm) (fatoms (rand tm) acc)
    else if is_eq tm then atoms (lhs tm) (atoms (rhs tm) acc)
    else acc in
  fun (asl,w as g) ->
    let rec goal_eqtys tm =
      if is_neg tm then goal_eqtys (rand tm)
      else if is_conj tm || is_disj tm || is_imp tm || is_iff tm then
        union (goal_eqtys (lhand tm)) (goal_eqtys (rand tm))
      else if is_eq tm then [type_of (lhs tm)] else [] in
    let tys = goal_eqtys w in
    let gats = fatoms w [] in
    let ok th =
      let c = concl th in
      is_eq c && mem (type_of (lhs c)) tys &&
      not(is_var(lhs c) && is_var(rhs c)) &&
      forall (fun t -> is_var t || exists (aconv t) gats ||
                       (is_comb t && is_var(rator t) && is_numeral(rand t)))
             (fatoms c []) in
    (MAP_EVERY (fun (_,th) -> if ok th then MP_TAC th else ALL_TAC) asl THEN
     RING_ATOMS_TAC) g;;

let RING_HOMOMORPHISMS_FACTS_TAC : tactic =
  fun (asl,w as g) ->
    let ok th =
      let h,args = strip_comb(concl th) in
      is_const h && fst(dest_const h) = "ring_homomorphism" &&
      length args = 2 in
    let ths = filter ok (map snd asl) in
    MAP_EVERY (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
       [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
        RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
        REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER]) ths g;;

(* ------------------------------------------------------------------------- *)
(* Coordinates in a^2. Elements and operations of free_module a {i | i < 2}  *)
(* in coordinates (FREE_MODULE_2_IN_CARRIER, FREE_MODULE_2_CLOSED,           *)
(* FREE_MODULE_2_OPERATIONS), an endomorphism by its entries M(e_j) i        *)
(* (FREE_MODULE_2_ENDOMORPHISM_APPLY, FREE_MODULE_2_ENDOMORPHISM_ENTRIES),   *)
(* and the line a u through a vector u with a unit coordinate: w is in it    *)
(* iff u0 w1 = u1 w0 (FREE_MODULE_2_LINE), and c u determines c              *)
(* (FREE_MODULE_2_SMUL_UNIMODULAR_EQ).                                       *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_IN_CARRIER = prove
 (`!(a:A ring) x.
        x IN group_carrier(FST(free_module a {i:num | i < 2}))
        ==> x 0 IN ring_carrier a /\ x 1 IN ring_carrier a`,
  SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; ARITH]);;

let FREE_MODULE_2_CLOSED = prove
 (`!(a:A ring).
        (!c x. c IN ring_carrier a /\
               x IN group_carrier(FST(free_module a {i:num | i < 2}))
               ==> SND(free_module a {i | i < 2}) c x IN
                   group_carrier(FST(free_module a {i | i < 2}))) /\
        (!x y. x IN group_carrier(FST(free_module a {i:num | i < 2})) /\
               y IN group_carrier(FST(free_module a {i | i < 2}))
               ==> group_mul (FST(free_module a {i | i < 2})) x y IN
                   group_carrier(FST(free_module a {i | i < 2}))) /\
        (!x y. x IN group_carrier(FST(free_module a {i:num | i < 2})) /\
               y IN group_carrier(FST(free_module a {i | i < 2}))
               ==> group_div (FST(free_module a {i | i < 2})) x y IN
                   group_carrier(FST(free_module a {i | i < 2}))) /\
        (!j. j < 2
             ==> free_module_basis a {i:num | i < 2} j IN
                 group_carrier(FST(free_module a {i | i < 2})))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `FST(free_module (a:A ring) {i:num | i < 2})`;
                   `SND(free_module (a:A ring) {i:num | i < 2})`]
      MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    SIMP_TAC[GROUP_MUL];
    SIMP_TAC[GROUP_DIV];
    SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM]]);;

let FREE_MODULE_2_OPERATIONS = prove
 (`!(a:A ring) c x y.
        free_module_basis a {i:num | i < 2} 0 0 = ring_1 a /\
        free_module_basis a {i:num | i < 2} 0 1 = ring_0 a /\
        free_module_basis a {i:num | i < 2} 1 0 = ring_0 a /\
        free_module_basis a {i:num | i < 2} 1 1 = ring_1 a /\
        SND(free_module a {i:num | i < 2}) c x 0 = ring_mul a c (x 0) /\
        SND(free_module a {i:num | i < 2}) c x 1 = ring_mul a c (x 1) /\
        group_mul (FST(free_module a {i:num | i < 2})) x y 0 =
        ring_add a (x 0) (y 0) /\
        group_mul (FST(free_module a {i:num | i < 2})) x y 1 =
        ring_add a (x 1) (y 1) /\
        group_div (FST(free_module a {i:num | i < 2})) x y 0 =
        ring_sub a (x 0) (y 0) /\
        group_div (FST(free_module a {i:num | i < 2})) x y 1 =
        ring_sub a (x 1) (y 1)`,
  SIMP_TAC[FREE_MODULE_2_COORDINATES; FREE_MODULE_OPERATIONS; RESTRICTION;
           IN_ELIM_THM; ARITH]);;

let FREE_MODULE_2_ENDOMORPHISM_APPLY = prove
 (`!(a:A ring) M v j.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        v IN group_carrier(FST(free_module a {i:num | i < 2})) /\ j < 2
        ==> M (free_module_basis a {i | i < 2} j) IN
            group_carrier(FST(free_module a {i | i < 2})) /\
            M (free_module_basis a {i | i < 2} 0) j IN ring_carrier a /\
            M (free_module_basis a {i | i < 2} 1) j IN ring_carrier a /\
            M v j =
            ring_add a
              (ring_mul a (v 0) (M (free_module_basis a {i | i < 2} 0) j))
              (ring_mul a (v 1) (M (free_module_basis a {i | i < 2} 1) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> (M:(num->A)->num->A) (free_module_basis a {i:num | i < 2} i)
            IN group_carrier(FST(free_module a {i | i < 2}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> (M:(num->A)->num->A) (free_module_basis a {i:num | i < 2} i) j
            IN ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN
  MP_TAC(ISPECL [`a:A ring`; `{i:num | i < 2}`; `M:(num->A)->num->A`;
                 `v:num->A`; `j:num`] FREE_MODULE_ENDOMORPHISM_COORDINATE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LT_2 o lhand o snd) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `v:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_MUL; ARITH]);;

let FREE_MODULE_2_ENDOMORPHISM_ENTRIES = prove
 (`!(a:A ring) M i j.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        i < 2 /\ j < 2
        ==> M (free_module_basis a {i | i < 2} j) i IN ring_carrier a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(M:(num->A)->num->A) (free_module_basis a {i:num | i < 2} j) IN
    group_carrier(FST(free_module a {i | i < 2}))`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let FREE_MODULE_2_LINE = prove
 (`!(a:A ring) u w.
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        w IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1))
        ==> ((?c. c IN ring_carrier a /\
                  w = SND(free_module a {i | i < 2}) c u) <=>
             ring_mul a (u 0) (w 1) = ring_mul a (u 1) (w 0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  MP_TAC(ISPECL [`a:A ring`; `w:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [EXISTS_TAC `ring_mul a (ring_inv a ((u:num->A) 0)) ((w:num->A) 0)`;
    EXISTS_TAC `ring_mul a (ring_inv a ((u:num->A) 1)) ((w:num->A) 1)`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
    snd) THEN
  (ANTS_TAC THENL
    [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_MUL; RING_INV];
     DISCH_THEN SUBST1_TAC]) THEN REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV) THEN
  UNDISCH_TAC `ring_mul a ((u:num->A) 0) ((w:num->A) 1) = ring_mul a
               (u 1) (w 0)` THEN
  RING_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV]);;

let FREE_MODULE_2_SMUL_UNIMODULAR_EQ = prove
 (`!(a:A ring) u y y'.
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
        y IN ring_carrier a /\ y' IN ring_carrier a
        ==> (SND(free_module a {i | i < 2}) y u =
             SND(free_module a {i | i < 2}) y' u <=> y = y')`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV) THEN
  RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV]);;

(* ------------------------------------------------------------------------- *)
(* Stable lines. M maps every v to z v + c u iff u0 M(e0)1 = u1 (M(e0)0 - z) *)
(* and u0 (M(e1)1 - z) = u1 M(e1)0 (FREE_MODULE_2_LINE_CONDITION;            *)
(* FREE_MODULE_2_LINE_1 for z = 1). An eigenvector u with eigenvalue y gives *)
(* the condition with z = tr M - y (FREE_MODULE_2_LINE_STABLE), and then     *)
(* tr M = y + z and det M = y z (FREE_MODULE_2_LINE_TRACE_DET); with both z  *)
(* and 1 as quotients, y = x z forces tr M = x + 1 and det M = x             *)
(* (FREE_MODULE_2_LINE_DISTINGUISHED). If x - z is a unit, an eigenvector    *)
(* for x lies on the line (FREE_MODULE_2_EIGENVECTOR_LINE), and over a local *)
(* ring with tr M = x + z and det M = x z there is such a line               *)
(* (FREE_MODULE_2_EIGENLINE).                                                *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_LINE_CONDITION = prove
 (`!(a:A ring) M u z.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1)) /\ z IN ring_carrier a
        ==> ((!v. v IN group_carrier(FST(free_module a {i | i < 2}))
                  ==> ?c. c IN ring_carrier a /\
                          M v = group_mul (FST(free_module a {i | i < 2}))
                                  (SND(free_module a {i | i < 2}) z v)
                                  (SND(free_module a {i | i < 2}) c u)) <=>
             ring_mul a (u 0) (M (free_module_basis a {i | i < 2} 0) 1) =
             ring_mul a (u 1)
               (ring_sub a (M (free_module_basis a {i | i < 2} 0) 0) z) /\
             ring_mul a (u 0)
               (ring_sub a (M (free_module_basis a {i | i < 2} 1) 1) z) =
             ring_mul a (u 1) (M (free_module_basis a {i | i < 2} 1) 0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `0`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `1`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REPEAT(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM((fun th ->
      MP_TAC(SPEC `free_module_basis (a:A ring) {i:num | i < 2} 1` th) THEN
      MP_TAC(SPEC `free_module_basis (a:A ring) {i:num | i < 2} 0` th)) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "SND")) (concl th))) THEN
    SIMP_TAC[FREE_MODULE_2_CLOSED; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)))) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN DISCH_TAC THEN DISCH_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` (CONJUNCTS_THEN2 ASSUME_TAC
      (fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)))) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN REPEAT DISCH_TAC THEN
    RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!j. j < 2
        ==> ?c. c IN ring_carrier a /\
                group_div (FST(free_module a {i:num | i < 2}))
                  ((M:(num->A)->num->A) (free_module_basis a {i | i < 2} j))
                  (SND(free_module a {i | i < 2}) z
                     (free_module_basis a {i | i < 2} j)) =
                SND(free_module a {i | i < 2}) c u`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_2_LINE o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `j:num`]
        FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
      ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
      (ARITH_RULE `j < 2 ==> j = 0 \/ j = 1`)) THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP th (ARITH_RULE `1 < 2`)) THEN
    MP_TAC(MATCH_MP th (ARITH_RULE `0 < 2`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)))) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)))) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `v:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `ring_add a (ring_mul a ((v:num->A) 0) c0)
                         (ring_mul a (v 1) c1):A` THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
    snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> can (find_term ((=) `M:(num->A)->num->A`))
                             (concl th))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `a:A ring`
                                       FREE_MODULE_2_CLOSED))) THEN
      CONJ_TAC THEN
      MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `v:num->A`; `0`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `v:num->A`; `1`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  REPEAT(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  ASM_REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_0; RING_1]);;

let FREE_MODULE_2_LINE_1 = prove
 (`!(a:A ring) (M:(num->A)->num->A) u.
        (!v. v IN group_carrier(FST(free_module a {i:num | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2})) v
                             (SND(free_module a {i | i < 2}) c u)) <=>
        (!v. v IN group_carrier(FST(free_module a {i:num | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2}))
                             (SND(free_module a {i | i < 2}) (ring_1 a) v)
                             (SND(free_module a {i | i < 2}) c u))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < 2}`]
    MODULE_1_SMUL_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN SIMP_TAC[]);;

let FREE_MODULE_2_LINE_STABLE = prove
 (`!(a:A ring) M u y.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1)) /\ y IN ring_carrier a /\
        M u = SND(free_module a {i | i < 2}) y u
        ==> !v. v IN group_carrier(FST(free_module a {i | i < 2}))
                ==> ?c. c IN ring_carrier a /\
                        M v = group_mul (FST(free_module a {i | i < 2}))
                                (SND(free_module a {i | i < 2})
                                   (ring_sub a
                                      (ring_add a
                                         (M (free_module_basis a
                                             {i | i < 2} 0) 0)
                                         (M (free_module_basis a
                                             {i | i < 2} 1) 1))
                                      y) v)
                                (SND(free_module a {i | i < 2}) c u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `0`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `1`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_REWRITE_TAC[ARITH; FREE_MODULE_2_OPERATIONS] THEN
  REPEAT(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`;
    `ring_sub (a:A ring)
       (ring_add a ((M:(num->A)->num->A)
                      (free_module_basis a {i:num | i < 2} 0) 0)
                   (M (free_module_basis a {i | i < 2} 1) 1)) (y:A)`]
    FREE_MODULE_2_LINE_CONDITION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  RING_ASM_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_LINE_TRACE_DET = prove
 (`!(a:A ring) M u y z.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
        y IN ring_carrier a /\ z IN ring_carrier a /\
        M u = SND(free_module a {i | i < 2}) y u /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2}))
                             (SND(free_module a {i | i < 2}) z v)
                             (SND(free_module a {i | i < 2}) c u))
        ==> ring_add a (M (free_module_basis a {i | i < 2} 0) 0)
                       (M (free_module_basis a {i | i < 2} 1) 1) =
            ring_add a y z /\
            ring_sub a
              (ring_mul a (M (free_module_basis a {i | i < 2} 0) 0)
                          (M (free_module_basis a {i | i < 2} 1) 1))
              (ring_mul a (M (free_module_basis a {i | i < 2} 1) 0)
                          (M (free_module_basis a {i | i < 2} 0) 1)) =
            ring_mul a y z`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `0`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `1`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_REWRITE_TAC[ARITH; FREE_MODULE_2_OPERATIONS] THEN
  REPEAT(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `z:A`]
    FREE_MODULE_2_LINE_CONDITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV) THEN
  RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV]);;

let FREE_MODULE_2_LINE_DISTINGUISHED = prove
 (`!(a:A ring) M u x z.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
        x IN ring_carrier a /\ z IN ring_carrier a /\
        M u = SND(free_module a {i | i < 2}) (ring_mul a x z) u /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2}))
                             (SND(free_module a {i | i < 2}) z v)
                             (SND(free_module a {i | i < 2}) c u)) /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2})) v
                             (SND(free_module a {i | i < 2}) c u))
        ==> ring_add a (M (free_module_basis a {i | i < 2} 0) 0)
                       (M (free_module_basis a {i | i < 2} 1) 1) =
            ring_add a x (ring_1 a) /\
            ring_sub a
              (ring_mul a (M (free_module_basis a {i | i < 2} 0) 0)
                          (M (free_module_basis a {i | i < 2} 1) 1))
              (ring_mul a (M (free_module_basis a {i | i < 2} 1) 0)
                          (M (free_module_basis a {i | i < 2} 0) 1)) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FREE_MODULE_2_LINE_1] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`;
                 `ring_mul a x z:A`; `z:A`] FREE_MODULE_2_LINE_TRACE_DET) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`;
                 `ring_mul a x z:A`; `ring_1 a:A`]
    FREE_MODULE_2_LINE_TRACE_DET) THEN
  ASM_SIMP_TAC[RING_MUL; RING_1] THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_EIGENVECTOR_SMUL = prove
 (`!(a:A ring) M u x c.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        x IN ring_carrier a /\ c IN ring_carrier a /\
        M u = SND(free_module a {i | i < 2}) x u
        ==> M(SND(free_module a {i | i < 2}) c u) =
            SND(free_module a {i | i < 2}) x
              (SND(free_module a {i | i < 2}) c u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < 2}`;
                 `free_module (a:A ring) {i:num | i < 2}`;
                 `M:(num->A)->num->A`] MODULE_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`c:A`; `u:num->A`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
    snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_LINE_1_EIGENVECTOR = prove
 (`!(a:A ring) (M:(num->A)->num->A) u.
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (!v. v IN group_carrier(FST(free_module a {i:num | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2})) v
                             (SND(free_module a {i | i < 2}) c u))
        ==> ?x. x IN ring_carrier a /\ M u =
          SND(free_module a {i | i < 2}) x u`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:num->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add a (ring_1 a) c:A` THEN
  ASM_SIMP_TAC[RING_ADD; RING_1] THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
    snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `a:A ring`
                                       FREE_MODULE_2_CLOSED))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
      ASM_SIMP_TAC[RING_ADD; RING_1]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  CONJ_TAC THEN RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_MODULE_2_EIGENVECTOR_LINE = prove
 (`!(a:A ring) M u x z w.
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        x IN ring_carrier a /\ z IN ring_carrier a /\
        ring_unit a (ring_sub a x z) /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2}))
                             (SND(free_module a {i | i < 2}) z v)
                             (SND(free_module a {i | i < 2}) c u)) /\
        w IN group_carrier(FST(free_module a {i | i < 2})) /\
        M w = SND(free_module a {i | i < 2}) x w
        ==> ?c. c IN ring_carrier a /\ w = SND(free_module a {i | i < 2}) c u`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  MP_TAC(ISPECL [`a:A ring`; `w:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num->A` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (fun th -> MP_TAC(AP_THM th `0`) THEN MP_TAC(AP_THM th `1`)))) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN DISCH_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `ring_mul a (ring_inv a (ring_sub a x z)) c:A` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
    snd) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
     ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUB];
     DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV o check (fun th ->
    can (find_term ((=) `ring_sub a x z:A`)) (concl th))) THEN
  RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_INV; RING_SUB]);;

let FREE_MODULE_2_EIGENLINE = prove
 (`!(a:A ring) (k:K ring) p M x z.
        residue_map (a,k) p /\
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        x IN ring_carrier a /\ z IN ring_carrier a /\
        ring_unit a (ring_sub a x z) /\
        ring_add a (M (free_module_basis a {i | i < 2} 0) 0)
                   (M (free_module_basis a {i | i < 2} 1) 1) =
        ring_add a x z /\
        ring_sub a
          (ring_mul a (M (free_module_basis a {i | i < 2} 0) 0)
                      (M (free_module_basis a {i | i < 2} 1) 1))
          (ring_mul a (M (free_module_basis a {i | i < 2} 1) 0)
                      (M (free_module_basis a {i | i < 2} 0) 1)) =
        ring_mul a x z
        ==> ?u. u IN group_carrier(FST(free_module a {i | i < 2})) /\
                (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
                M u = SND(free_module a {i | i < 2}) x u /\
                !v. v IN group_carrier(FST(free_module a {i | i < 2}))
                    ==> ?c. c IN ring_carrier a /\
                            M v = group_mul (FST(free_module a {i | i < 2}))
                                    (SND(free_module a {i | i < 2}) z v)
                                    (SND(free_module a {i | i < 2}) c u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`;
                 `free_module_basis (a:A ring) {i:num | i < 2} 0`; `0`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`;
                 `free_module_basis (a:A ring) {i:num | i < 2} 0`; `1`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; ARITH] THEN
  REPEAT(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `!j. j < 2 /\
        (ring_unit a
          (group_div (FST(free_module a {i:num | i < 2}))
             ((M:(num->A)->num->A) (free_module_basis a {i | i < 2} j))
             (SND(free_module a {i | i < 2}) z
                (free_module_basis a {i | i < 2} j)) 0) \/
         ring_unit a
          (group_div (FST(free_module a {i:num | i < 2}))
             ((M:(num->A)->num->A) (free_module_basis a {i | i < 2} j))
             (SND(free_module a {i | i < 2}) z
                (free_module_basis a {i | i < 2} j)) 1))
        ==> ?u. u IN group_carrier(FST(free_module a {i | i < 2})) /\
                (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
                M u = SND(free_module a {i | i < 2}) x u /\
                !v. v IN group_carrier(FST(free_module a {i | i < 2}))
                    ==> ?c. c IN ring_carrier a /\
                            M v = group_mul (FST(free_module a {i | i < 2}))
                                    (SND(free_module a {i | i < 2}) z v)
                                    (SND(free_module a {i | i < 2}) c u)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ABBREV_TAC
     `w = group_div (FST(free_module a {i:num | i < 2}))
            ((M:(num->A)->num->A) (free_module_basis a {i | i < 2} j))
            (SND(free_module a {i | i < 2}) z
               (free_module_basis a {i | i < 2} j))` THEN
    DISCH_TAC THEN
    (SUBGOAL_THEN `(w:num->A) IN
                   group_carrier(FST(free_module a {i:num | i < 2}))`
    ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `a:A ring`
        FREE_MODULE_2_CLOSED)))) THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
          check (fun th -> can (find_term ((=) `M:(num->A)->num->A`))
                               (concl th))) THEN
        ASM_SIMP_TAC[FREE_MODULE_2_CLOSED];
        MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
        ASM_SIMP_TAC[FREE_MODULE_2_CLOSED]];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
     `(M:(num->A)->num->A) w = SND(free_module a {i:num | i < 2}) x w`
    ASSUME_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `a:A ring` FREE_MODULE_2_EQ) o
        snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
            check (fun th -> can (find_term ((=) `M:(num->A)->num->A`))
                                 (concl th))) THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP
        (ARITH_RULE `j < 2 ==> j = 0 \/ j = 1`)) THEN
      MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `w:num->A`; `0`]
        FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
      MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `w:num->A`; `1`]
        FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
      ASM_REWRITE_TAC[ARITH] THEN
      REPEAT(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
      ASM_REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      EXPAND_TAC "w" THEN REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_0; RING_1];
      ALL_TAC]) THEN
    EXISTS_TAC `w:num->A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `w:num->A`; `x:A`]
      FREE_MODULE_2_LINE_STABLE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub a (ring_add a x z) x = z:A` SUBST1_TAC THENL
     [RING_ATOMS_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `0` th)) o
    check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "group_div"))
          (concl th))) THEN
  REWRITE_TAC[ARITH; FREE_MODULE_2_OPERATIONS] THEN
  MATCH_MP_TAC(TAUT
   `(p0 \/ q1) ==> ((p0 \/ q0) ==> r) ==> ((p1 \/ q1) ==> r) ==> r`) THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  SUBGOAL_THEN
   `ring_sub a x z =
    ring_add a
      (ring_sub a ((M:(num->A)->num->A)
                   (free_module_basis a {i:num | i < 2} 0) 0)
                  (ring_mul a z (ring_1 a)))
      (ring_sub a (M (free_module_basis a {i | i < 2} 1) 1)
                  (ring_mul a z (ring_1 a))):A`
  ASSUME_TAC THENL
   [RING_ASM_ATOMS_TAC THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a ((M:(num->A)->num->A) (free_module_basis a {i:num | i < 2} 0) 0)
             (ring_mul a z (ring_1 a)) IN ring_carrier a /\
    ring_sub a (M (free_module_basis a {i | i < 2} 1) 1)
             (ring_mul a z (ring_1 a)) IN ring_carrier a /\
    ring_sub a x z IN ring_carrier a`
  STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`; t]
                        RESIDUE_MAP_UNIT))
   [`ring_sub a ((M:(num->A)->num->A) (free_module_basis a {i:num | i < 2} 0) 0)
              (ring_mul a z (ring_1 a)):A`;
    `ring_sub a ((M:(num->A)->num->A) (free_module_basis a {i:num | i < 2} 1) 1)
              (ring_mul a z (ring_1 a)):A`;
    `ring_sub a x z:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_0"))
        (concl th) &&
    not(can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_unit"))
           (concl th)))) THEN
  ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Change of rings. For a ring homomorphism f : a -> b, residue_vector 2 f   *)
(* is semilinear and keeps a unit coordinate (RESIDUE_VECTOR_2), the         *)
(* pushforward of M has entries f(M(e_j) i) (PUSHFORWARD_MAP_2), and so      *)
(* stable lines, traces and determinants pass from M to any M' with those    *)
(* entries (FREE_MODULE_2_LINE_CONDITION_HOMOMORPHIC,                        *)
(* FREE_MODULE_2_TRACE_DET_HOMOMORPHIC).                                     *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_VECTOR_2 = prove
 (`!(a:A ring) (b:B ring) f.
        ring_homomorphism(a,b) f
        ==> (!v. residue_vector 2 f v 0 = f(v 0) /\
                 residue_vector 2 f v 1 = f(v 1)) /\
            (!v. v IN group_carrier(FST(free_module a {i:num | i < 2}))
                 ==> residue_vector 2 f v IN
                     group_carrier(FST(free_module b {i:num | i < 2}))) /\
            (!v. v IN group_carrier(FST(free_module a {i:num | i < 2})) /\
                 (ring_unit a (v 0) \/ ring_unit a (v 1))
                 ==> ring_unit b (residue_vector 2 f v 0) \/
                     ring_unit b (residue_vector 2 f v 1)) /\
            (!c v. c IN ring_carrier a /\
                   v IN group_carrier(FST(free_module a {i:num | i < 2}))
                   ==> residue_vector 2 f (SND(free_module a {i | i < 2}) c v) =
                       SND(free_module b {i | i < 2}) (f c)
                         (residue_vector 2 f v)) /\
            (!v w. v IN group_carrier(FST(free_module a {i:num | i < 2})) /\
                   w IN group_carrier(FST(free_module a {i | i < 2}))
                   ==> residue_vector 2 f
                         (group_mul (FST(free_module a {i | i < 2})) v w) =
                       group_mul (FST(free_module b {i | i < 2}))
                         (residue_vector 2 f v) (residue_vector 2 f w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v. residue_vector 2 (f:A->B) v 0 = f(v 0) /\
        residue_vector 2 f v 1 = f(v 1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[residue_vector; RESTRICTION; IN_ELIM_THM; o_THM; ARITH];
    ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o SPEC `2` o
    MATCH_MP RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; FST; SND] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]);;

let PUSHFORWARD_MAP_2 = prove
 (`!(a:A ring) (b:B ring) f M.
        ring_homomorphism(a,b) f /\
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M
        ==> module_homomorphism b
              (free_module b {i:num | i < 2},free_module b {i | i < 2})
              (pushforward_map 2 a b f M) /\
            (!i j. i < 2 /\ j < 2
                   ==> pushforward_map 2 a b f M
                         (free_module_basis b {i | i < 2} j) i =
                       f(M (free_module_basis a {i | i < 2} j) i)) /\
            (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
                 ==> pushforward_map 2 a b f M (residue_vector 2 f v) =
                     residue_vector 2 f (M v))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PUSHFORWARD_MAP) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[residue_vector; RESTRICTION; IN_ELIM_THM; o_THM] THEN
  SIMP_TAC[]);;

let FREE_MODULE_2_LINE_CONDITION_HOMOMORPHIC = prove
 (`!(a:A ring) (b:B ring) f M M' u z.
        ring_homomorphism(a,b) f /\
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        module_homomorphism b
          (free_module b {i:num | i < 2},free_module b {i | i < 2}) M' /\
        (!i j. i < 2 /\ j < 2
               ==> M' (free_module_basis b {i | i < 2} j) i =
                   f(M (free_module_basis a {i | i < 2} j) i)) /\
        u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (u 0) \/ ring_unit a (u 1)) /\ z IN ring_carrier a /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     M v = group_mul (FST(free_module a {i | i < 2}))
                             (SND(free_module a {i | i < 2}) z v)
                             (SND(free_module a {i | i < 2}) c u))
        ==> !w. w IN group_carrier(FST(free_module b {i | i < 2}))
                ==> ?c. c IN ring_carrier b /\
                        M' w = group_mul (FST(free_module b {i | i < 2}))
                                 (SND(free_module b {i | i < 2}) (f z) w)
                                 (SND(free_module b {i | i < 2}) c
                                    (residue_vector 2 f u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RESIDUE_VECTOR_2) THEN
  MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; `u:num->A`; `z:A`]
    FREE_MODULE_2_LINE_CONDITION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`b:B ring`; `M':(num->B)->num->B`;
                 `residue_vector 2 (f:A->B) u`; `(f:A->B) z`]
    FREE_MODULE_2_LINE_CONDITION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_HOMOMORPHIC_IMAGE];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o AP_TERM `f:A->B` o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:A`))) THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; ARITH]);;

let FREE_MODULE_2_TRACE_DET_HOMOMORPHIC = prove
 (`!(a:A ring) (b:B ring) f M M'.
        ring_homomorphism(a,b) f /\
        module_homomorphism a
          (free_module a {i:num | i < 2},free_module a {i | i < 2}) M /\
        (!i j. i < 2 /\ j < 2
               ==> M' (free_module_basis b {i | i < 2} j) i =
                   f(M (free_module_basis a {i | i < 2} j) i))
        ==> ring_add b (M' (free_module_basis b {i | i < 2} 0) 0)
                       (M' (free_module_basis b {i | i < 2} 1) 1) =
            f(ring_add a (M (free_module_basis a {i | i < 2} 0) 0)
                         (M (free_module_basis a {i | i < 2} 1) 1)) /\
            ring_sub b
              (ring_mul b (M' (free_module_basis b {i | i < 2} 0) 0)
                          (M' (free_module_basis b {i | i < 2} 1) 1))
              (ring_mul b (M' (free_module_basis b {i | i < 2} 1) 0)
                          (M' (free_module_basis b {i | i < 2} 0) 1)) =
            f(ring_sub a
               (ring_mul a (M (free_module_basis a {i | i < 2} 0) 0)
                           (M (free_module_basis a {i | i < 2} 1) 1))
               (ring_mul a (M (free_module_basis a {i | i < 2} 1) 0)
                           (M (free_module_basis a {i | i < 2} 0) 1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`a:A ring`; `M:(num->A)->num->A`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_SUB; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* Jointly injective pairs. Let fa : r -> a and fb : r -> b be ring          *)
(* homomorphisms with fa x = fa y and fb x = fb y only for x = y, and M an   *)
(* endomorphism of r^2. If the images of u in a^2 and b^2 are eigenvectors   *)
(* of the pushforwards of M, so is u (FREE_MODULE_2_JOINT_EIGENVECTOR),      *)
(* since u0 (M u)1 - u1 (M u)0 vanishes under both maps. If the images of u  *)
(* lie on lines stable under the pushforwards, then a u is stable under M,   *)
(* with eigenvalue and quotient mapping to theirs                            *)
(* (FREE_MODULE_2_JOINT_LINE), so the strictly ordinary and the unipotent    *)
(* shapes descend to r (FREE_MODULE_2_JOINT_LINE_STRICT,                     *)
(* FREE_MODULE_2_JOINT_LINE_UNIPOTENT). If the pushforwards act on their     *)
(* lines by the images of x times their quotients and trivially on the       *)
(* quotients, with pr(x) <> 1, then tr M = x + 1 and det M = x, and an       *)
(* x-eigenline of M over r maps into both lines                              *)
(* (FREE_MODULE_2_JOINT_DISTINGUISHED).                                      *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_JOINT_EIGENVECTOR = prove
 (`!(r:C ring) (a:A ring) (b:B ring) fa fb M u xa xb.
        ring_homomorphism(r,a) fa /\ ring_homomorphism(r,b) fb /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               fa x = fa y /\ fb x = fb y ==> x = y) /\
        module_homomorphism r
          (free_module r {i:num | i < 2},free_module r {i | i < 2}) M /\
        u IN group_carrier(FST(free_module r {i:num | i < 2})) /\
        (ring_unit r (u 0) \/ ring_unit r (u 1)) /\
        xa IN ring_carrier a /\ xb IN ring_carrier b /\
        pushforward_map 2 r a fa M (residue_vector 2 fa u) =
        SND(free_module a {i:num | i < 2}) xa (residue_vector 2 fa u) /\
        pushforward_map 2 r b fb M (residue_vector 2 fb u) =
        SND(free_module b {i:num | i < 2}) xb (residue_vector 2 fb u)
        ==> ?y. y IN ring_carrier r /\
                M u = SND(free_module r {i | i < 2}) y u /\
                fa y = xa /\ fb y = xb`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN
   `(M:(num->C)->num->C) u IN group_carrier(FST(free_module r {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`; `M:(num->C)->num->C`]
    PUSHFORWARD_MAP_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:num->C` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`; `M:(num->C)->num->C`]
    PUSHFORWARD_MAP_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:num->C` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i < 2
        ==> (fa:C->A)((M:(num->C)->num->C) u i) = ring_mul a xa (fa(u i)) /\
            (fb:C->B)(M u i) = ring_mul b xb (fb(u i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o C AP_THM `i:num` o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) = `:num->A` &&
        not(can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "pushforward_map")) (concl th))));
      FIRST_ASSUM(MP_TAC o C AP_THM `i:num` o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) = `:num->B` &&
        not(can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "pushforward_map")) (concl th))))] THEN
    ASM_SIMP_TAC[FREE_MODULE_2_COORDINATES; residue_vector; RESTRICTION;
                 IN_ELIM_THM; o_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `u:num->C`] FREE_MODULE_2_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:C ring`; `(M:(num->C)->num->C) u`]
    FREE_MODULE_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  SUBGOAL_THEN
   `ring_mul r ((u:num->C) 0) ((M:(num->C)->num->C) u 1) =
    ring_mul r (u 1) (M u 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && is_imp bod && is_eq(rand bod) &&
      type_of(lhs(rand bod)) = `:C`)) THEN
    ASM_SIMP_TAC[RING_MUL; ARITH] THEN CONJ_TAC THEN
    RING_ATOMS_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `u:num->C`; `(M:(num->C)->num->C) u`]
    FREE_MODULE_2_LINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `residue_vector 2 (fa:C->A) u`; `(fa:C->A) y`;
                   `xa:A`] FREE_MODULE_2_SMUL_UNIMODULAR_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RESIDUE_VECTOR_2; RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`] RESIDUE_VECTOR_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`b:B ring`; `residue_vector 2 (fb:C->B) u`; `(fb:C->B) y`;
                   `xb:B`] FREE_MODULE_2_SMUL_UNIMODULAR_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RESIDUE_VECTOR_2; RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`] RESIDUE_VECTOR_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let FREE_MODULE_2_JOINT_LINE = prove
 (`!(r:C ring) (a:A ring) (b:B ring) fa fb M u ua ub ca cb xa xb za zb.
        ring_homomorphism(r,a) fa /\ ring_homomorphism(r,b) fb /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               fa x = fa y /\ fb x = fb y ==> x = y) /\
        module_homomorphism r
          (free_module r {i:num | i < 2},free_module r {i | i < 2}) M /\
        u IN group_carrier(FST(free_module r {i:num | i < 2})) /\
        (ring_unit r (u 0) \/ ring_unit r (u 1)) /\
        ua IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (ua 0) \/ ring_unit a (ua 1)) /\
        ub IN group_carrier(FST(free_module b {i:num | i < 2})) /\
        (ring_unit b (ub 0) \/ ring_unit b (ub 1)) /\
        ca IN ring_carrier a /\ cb IN ring_carrier b /\
        residue_vector 2 fa u = SND(free_module a {i | i < 2}) ca ua /\
        residue_vector 2 fb u = SND(free_module b {i | i < 2}) cb ub /\
        xa IN ring_carrier a /\ za IN ring_carrier a /\
        xb IN ring_carrier b /\ zb IN ring_carrier b /\
        pushforward_map 2 r a fa M ua = SND(free_module a {i | i < 2}) xa ua /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     pushforward_map 2 r a fa M v =
                     group_mul (FST(free_module a {i | i < 2}))
                       (SND(free_module a {i | i < 2}) za v)
                       (SND(free_module a {i | i < 2}) c ua)) /\
        pushforward_map 2 r b fb M ub = SND(free_module b {i | i < 2}) xb ub /\
        (!v. v IN group_carrier(FST(free_module b {i | i < 2}))
             ==> ?c. c IN ring_carrier b /\
                     pushforward_map 2 r b fb M v =
                     group_mul (FST(free_module b {i | i < 2}))
                       (SND(free_module b {i | i < 2}) zb v)
                       (SND(free_module b {i | i < 2}) c ub))
        ==> ?y. y IN ring_carrier r /\
                M u = SND(free_module r {i | i < 2}) y u /\
                fa y = xa /\ fb y = xb /\
                fa(ring_sub r
                     (ring_add r (M (free_module_basis r {i | i < 2} 0) 0)
                                 (M (free_module_basis r {i | i < 2} 1) 1)) y) =
                za /\
                fb(ring_sub r
                     (ring_add r (M (free_module_basis r {i | i < 2} 0) 0)
                                 (M (free_module_basis r {i | i < 2} 1) 1)) y) =
                zb /\
                !v. v IN group_carrier(FST(free_module r {i | i < 2}))
                    ==> ?c. c IN ring_carrier r /\
                            M v = group_mul (FST(free_module r {i | i < 2}))
                                    (SND(free_module r {i | i < 2})
                                      (ring_sub r
                                        (ring_add r
                                          (M (free_module_basis r {i | i < 2}
                                                0) 0)
                                          (M (free_module_basis r {i | i < 2}
                                                1) 1))
                                        y) v)
                                    (SND(free_module r {i | i < 2}) c u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`; `M:(num->C)->num->C`]
    PUSHFORWARD_MAP_2) THEN
  MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`; `M:(num->C)->num->C`]
    PUSHFORWARD_MAP_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `b:B ring`; `fa:C->A`; `fb:C->B`;
                 `M:(num->C)->num->C`; `u:num->C`; `xa:A`; `xb:B`]
    FREE_MODULE_2_JOINT_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC FREE_MODULE_2_EIGENVECTOR_SMUL THEN ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`a:A ring`; `pushforward_map 2 (r:C ring) (a:A ring) fa M`;
                 `ua:num->A`; `xa:A`; `za:A`] FREE_MODULE_2_LINE_TRACE_DET) THEN
  MP_TAC(ISPECL [`b:B ring`; `pushforward_map 2 (r:C ring) (b:B ring) fb M`;
                 `ub:num->B`; `xb:B`; `zb:B`] FREE_MODULE_2_LINE_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`; `M:(num->C)->num->C`;
                 `pushforward_map 2 (r:C ring) (a:A ring) fa M`]
    FREE_MODULE_2_TRACE_DET_HOMOMORPHIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`; `M:(num->C)->num->C`;
                 `pushforward_map 2 (r:C ring) (b:B ring) fb M`]
    FREE_MODULE_2_TRACE_DET_HOMOMORPHIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `(fa:C->A)(ring_add r ((M:(num->C)->num->C)
                (free_module_basis r {i:num | i < 2} 0) 0)
              (M (free_module_basis r {i | i < 2} 1) 1)) = ring_add a xa za /\
    (fb:C->B)(ring_add r (M (free_module_basis r {i:num | i < 2} 0) 0)
              (M (free_module_basis r {i | i < 2} 1) 1)) = ring_add b xb zb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r ((M:(num->C)->num->C)
                (free_module_basis r {i:num | i < 2} 0) 0)
              (M (free_module_basis r {i | i < 2} 1) 1) IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`]
           RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_add r ((M:(num->C)->num->C)
         (free_module_basis r {i:num | i < 2} 0) 0)
         (M (free_module_basis r {i | i < 2} 1) 1)`; `y:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`]
           RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_add r ((M:(num->C)->num->C)
         (free_module_basis r {i:num | i < 2} 0) 0)
         (M (free_module_basis r {i | i < 2} 1) 1)`; `y:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    RING_ATOMS_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FREE_MODULE_2_LINE_STABLE THEN ASM_REWRITE_TAC[]]);;

let FREE_MODULE_2_JOINT_LINE_STRICT = prove
 (`!(r:C ring) (a:A ring) (b:B ring) fa fb M u ua ub ca cb x za zb.
        ring_homomorphism(r,a) fa /\ ring_homomorphism(r,b) fb /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               fa x = fa y /\ fb x = fb y ==> x = y) /\
        module_homomorphism r
          (free_module r {i:num | i < 2},free_module r {i | i < 2}) M /\
        u IN group_carrier(FST(free_module r {i:num | i < 2})) /\
        (ring_unit r (u 0) \/ ring_unit r (u 1)) /\
        ua IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (ua 0) \/ ring_unit a (ua 1)) /\
        ub IN group_carrier(FST(free_module b {i:num | i < 2})) /\
        (ring_unit b (ub 0) \/ ring_unit b (ub 1)) /\
        ca IN ring_carrier a /\ cb IN ring_carrier b /\
        residue_vector 2 fa u = SND(free_module a {i | i < 2}) ca ua /\
        residue_vector 2 fb u = SND(free_module b {i | i < 2}) cb ub /\
        x IN ring_carrier r /\ za IN ring_carrier a /\ zb IN ring_carrier b /\
        pushforward_map 2 r a fa M ua =
        SND(free_module a {i | i < 2}) (ring_mul a (fa x) za) ua /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     pushforward_map 2 r a fa M v =
                     group_mul (FST(free_module a {i | i < 2}))
                       (SND(free_module a {i | i < 2}) za v)
                       (SND(free_module a {i | i < 2}) c ua)) /\
        pushforward_map 2 r b fb M ub =
        SND(free_module b {i | i < 2}) (ring_mul b (fb x) zb) ub /\
        (!v. v IN group_carrier(FST(free_module b {i | i < 2}))
             ==> ?c. c IN ring_carrier b /\
                     pushforward_map 2 r b fb M v =
                     group_mul (FST(free_module b {i | i < 2}))
                       (SND(free_module b {i | i < 2}) zb v)
                       (SND(free_module b {i | i < 2}) c ub))
        ==> ?z. z IN ring_carrier r /\
                M u = SND(free_module r {i | i < 2}) (ring_mul r x z) u /\
                !v. v IN group_carrier(FST(free_module r {i | i < 2}))
                    ==> ?c. c IN ring_carrier r /\
                            M v = group_mul (FST(free_module r {i | i < 2}))
                                    (SND(free_module r {i | i < 2}) z v)
                                    (SND(free_module r {i | i < 2}) c u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `b:B ring`; `fa:C->A`; `fb:C->B`;
                 `M:(num->C)->num->C`; `u:num->C`; `ua:num->A`; `ub:num->B`;
                 `ca:A`; `cb:B`; `ring_mul a ((fa:C->A) x) za`;
                 `ring_mul b ((fb:C->B) x) zb`; `za:A`; `zb:B`]
    FREE_MODULE_2_JOINT_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub r (ring_add r ((M:(num->C)->num->C)
                  (free_module_basis r {i:num | i < 2} 0) 0)
                (M (free_module_basis r {i | i < 2} 1) 1)) y IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ABBREV_TAC
   `zr = ring_sub r (ring_add r ((M:(num->C)->num->C)
                  (free_module_basis r {i:num | i < 2} 0) 0)
                (M (free_module_basis r {i | i < 2} 1) 1)) y` THEN
  EXISTS_TAC `zr:C` THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
    let vs,bod = strip_forall(concl th) in
    length vs = 2 && is_imp bod && is_eq(rand bod) &&
    is_var(lhs(rand bod)) && type_of(lhs(rand bod)) = `:C`)) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let FREE_MODULE_2_JOINT_LINE_UNIPOTENT = prove
 (`!(r:C ring) (a:A ring) (b:B ring) fa fb M u ua ub ca cb.
        ring_homomorphism(r,a) fa /\ ring_homomorphism(r,b) fb /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               fa x = fa y /\ fb x = fb y ==> x = y) /\
        module_homomorphism r
          (free_module r {i:num | i < 2},free_module r {i | i < 2}) M /\
        u IN group_carrier(FST(free_module r {i:num | i < 2})) /\
        (ring_unit r (u 0) \/ ring_unit r (u 1)) /\
        ua IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (ua 0) \/ ring_unit a (ua 1)) /\
        ub IN group_carrier(FST(free_module b {i:num | i < 2})) /\
        (ring_unit b (ub 0) \/ ring_unit b (ub 1)) /\
        ca IN ring_carrier a /\ cb IN ring_carrier b /\
        residue_vector 2 fa u = SND(free_module a {i | i < 2}) ca ua /\
        residue_vector 2 fb u = SND(free_module b {i | i < 2}) cb ub /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     pushforward_map 2 r a fa M v =
                     group_mul (FST(free_module a {i | i < 2})) v
                       (SND(free_module a {i | i < 2}) c ua)) /\
        (!v. v IN group_carrier(FST(free_module b {i | i < 2}))
             ==> ?c. c IN ring_carrier b /\
                     pushforward_map 2 r b fb M v =
                     group_mul (FST(free_module b {i | i < 2})) v
                       (SND(free_module b {i | i < 2}) c ub))
        ==> !v. v IN group_carrier(FST(free_module r {i | i < 2}))
                ==> ?c. c IN ring_carrier r /\
                        M v = group_mul (FST(free_module r {i | i < 2})) v
                                (SND(free_module r {i | i < 2}) c u)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `pushforward_map 2 (r:C ring) (a:A ring) fa M`;
                 `ua:num->A`] FREE_MODULE_2_LINE_1_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `xa:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:B ring`; `pushforward_map 2 (r:C ring) (b:B ring) fb M`;
                 `ub:num->B`] FREE_MODULE_2_LINE_1_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `xb:B` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_MODULE_2_LINE_1]) THEN
  REWRITE_TAC[FREE_MODULE_2_LINE_1] THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `b:B ring`; `fa:C->A`; `fb:C->B`;
                 `M:(num->C)->num->C`; `u:num->C`; `ua:num->A`; `ub:num->B`;
                 `ca:A`; `cb:B`; `xa:A`; `xb:B`; `ring_1 a:A`; `ring_1 b:B`]
    FREE_MODULE_2_JOINT_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_sub r (ring_add r ((M:(num->C)->num->C)
                  (free_module_basis r {i:num | i < 2} 0) 0)
                (M (free_module_basis r {i | i < 2} 1) 1)) y IN ring_carrier r`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC FREE_MODULE_2_ENDOMORPHISM_ENTRIES THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ABBREV_TAC
   `zr = ring_sub r (ring_add r ((M:(num->C)->num->C)
                  (free_module_basis r {i:num | i < 2} 0) 0)
                (M (free_module_basis r {i | i < 2} 1) 1)) y` THEN
  SUBGOAL_THEN `zr = ring_1 (r:C ring)` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && is_imp bod && is_eq(rand bod) &&
      is_var(lhs(rand bod)) && type_of(lhs(rand bod)) = `:C`)) THEN
    ASM_SIMP_TAC[RING_1];
    ASM_REWRITE_TAC[]]);;

let FREE_MODULE_2_JOINT_DISTINGUISHED = prove
 (`!(r:C ring) (a:A ring) (b:B ring) (k:K ring) pr fa fb M ua ub x za zb.
        residue_map (r,k) pr /\
        ring_homomorphism(r,a) fa /\ ring_homomorphism(r,b) fb /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
               fa x = fa y /\ fb x = fb y ==> x = y) /\
        module_homomorphism r
          (free_module r {i:num | i < 2},free_module r {i | i < 2}) M /\
        x IN ring_carrier r /\ ~(pr x = ring_1 k) /\
        ua IN group_carrier(FST(free_module a {i:num | i < 2})) /\
        (ring_unit a (ua 0) \/ ring_unit a (ua 1)) /\ za IN ring_carrier a /\
        pushforward_map 2 r a fa M ua =
        SND(free_module a {i | i < 2}) (ring_mul a (fa x) za) ua /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     pushforward_map 2 r a fa M v =
                     group_mul (FST(free_module a {i | i < 2}))
                       (SND(free_module a {i | i < 2}) za v)
                       (SND(free_module a {i | i < 2}) c ua)) /\
        (!v. v IN group_carrier(FST(free_module a {i | i < 2}))
             ==> ?c. c IN ring_carrier a /\
                     pushforward_map 2 r a fa M v =
                     group_mul (FST(free_module a {i | i < 2})) v
                       (SND(free_module a {i | i < 2}) c ua)) /\
        ub IN group_carrier(FST(free_module b {i:num | i < 2})) /\
        (ring_unit b (ub 0) \/ ring_unit b (ub 1)) /\ zb IN ring_carrier b /\
        pushforward_map 2 r b fb M ub =
        SND(free_module b {i | i < 2}) (ring_mul b (fb x) zb) ub /\
        (!v. v IN group_carrier(FST(free_module b {i | i < 2}))
             ==> ?c. c IN ring_carrier b /\
                     pushforward_map 2 r b fb M v =
                     group_mul (FST(free_module b {i | i < 2}))
                       (SND(free_module b {i | i < 2}) zb v)
                       (SND(free_module b {i | i < 2}) c ub)) /\
        (!v. v IN group_carrier(FST(free_module b {i | i < 2}))
             ==> ?c. c IN ring_carrier b /\
                     pushforward_map 2 r b fb M v =
                     group_mul (FST(free_module b {i | i < 2})) v
                       (SND(free_module b {i | i < 2}) c ub))
        ==> ?u. u IN group_carrier(FST(free_module r {i | i < 2})) /\
                (ring_unit r (u 0) \/ ring_unit r (u 1)) /\
                (?ca. ca IN ring_carrier a /\
                      residue_vector 2 fa u =
                      SND(free_module a {i | i < 2}) ca ua) /\
                (?cb. cb IN ring_carrier b /\
                      residue_vector 2 fb u =
                      SND(free_module b {i | i < 2}) cb ub)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_EPIMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map]) THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `pushforward_map 2 (r:C ring) (a:A ring) fa M`;
                 `ua:num->A`; `(fa:C->A) x`; `za:A`]
    FREE_MODULE_2_LINE_DISTINGUISHED) THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`; `M:(num->C)->num->C`]
    PUSHFORWARD_MAP_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`b:B ring`; `pushforward_map 2 (r:C ring) (b:B ring) fb M`;
                 `ub:num->B`; `(fb:C->B) x`; `zb:B`]
    FREE_MODULE_2_LINE_DISTINGUISHED) THEN
  MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`; `M:(num->C)->num->C`]
    PUSHFORWARD_MAP_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`; `M:(num->C)->num->C`;
                 `pushforward_map 2 (r:C ring) (a:A ring) fa M`]
    FREE_MODULE_2_TRACE_DET_HOMOMORPHIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`; `M:(num->C)->num->C`;
                 `pushforward_map 2 (r:C ring) (b:B ring) fb M`]
    FREE_MODULE_2_TRACE_DET_HOMOMORPHIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o GSYM) THEN
  MAP_EVERY (fun (i,j) ->
    MP_TAC(ISPECL [`r:C ring`; `M:(num->C)->num->C`; i; j]
      FREE_MODULE_2_ENDOMORPHISM_ENTRIES) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC)
   [`0`,`0`; `0`,`1`; `1`,`0`; `1`,`1`] THEN
  SUBGOAL_THEN
   `ring_add r ((M:(num->C)->num->C) (free_module_basis r {i:num | i < 2} 0) 0)
               (M (free_module_basis r {i | i < 2} 1) 1) =
    ring_add r x (ring_1 r) /\
    ring_sub r
      (ring_mul r (M (free_module_basis r {i | i < 2} 0) 0)
                  (M (free_module_basis r {i | i < 2} 1) 1))
      (ring_mul r (M (free_module_basis r {i | i < 2} 1) 0)
                  (M (free_module_basis r {i | i < 2} 0) 1)) = x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && is_imp bod && is_eq(rand bod) &&
      is_var(lhs(rand bod)) && type_of(lhs(rand bod)) = `:C`)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (ring_sub r x (ring_1 r):C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:C ring`; `k:K ring`; `pr:C->K`;
                   `ring_sub r x (ring_1 r):C`] RESIDUE_MAP_UNIT) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_SUB_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:C ring`; `k:K ring`; `pr:C->K`; `M:(num->C)->num->C`;
                 `x:C`; `ring_1 r:C`] FREE_MODULE_2_EIGENLINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_MUL_RID]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->C` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  EXISTS_TAC `u:num->C` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FREE_MODULE_2_LINE_1]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FREE_MODULE_2_EIGENVECTOR_LINE THEN
    MAP_EVERY EXISTS_TAC
     [`pushforward_map 2 (r:C ring) (a:A ring) fa M`; `(fa:C->A) x`;
      `ring_1 a:A`] THEN
    MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `fa:C->A`] RESIDUE_VECTOR_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit a (ring_sub a ((fa:C->A) x) (ring_1 a))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_sub a ((fa:C->A) x) (ring_1 a) =
                    fa(ring_sub r x (ring_1 r))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `r:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1];
    MATCH_MP_TAC FREE_MODULE_2_EIGENVECTOR_LINE THEN
    MAP_EVERY EXISTS_TAC
     [`pushforward_map 2 (r:C ring) (b:B ring) fb M`; `(fb:C->B) x`;
      `ring_1 b:B`] THEN
    MP_TAC(ISPECL [`r:C ring`; `b:B ring`; `fb:C->B`] RESIDUE_VECTOR_2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit b (ring_sub b ((fb:C->B) x) (ring_1 b))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_sub b ((fb:C->B) x) (ring_1 b) =
                    fb(ring_sub r x (ring_1 r))` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_1]; ALL_TAC] THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `r:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The strictly ordinary condition and its closure properties. The residue   *)
(* field case transports the line of rb along the inverse of p, the joint    *)
(* case takes u from the distinguished element s and applies                 *)
(* FREE_MODULE_2_JOINT_LINE_STRICT on D and                                  *)
(* FREE_MODULE_2_JOINT_LINE_UNIPOTENT on N, and with continuity              *)
(* contlocal.ml's CONDITION_COCYCLES_CONTINUOUS_SUBGROUP gives the tangent   *)
(* cocycles.                                                                 *)
(* ------------------------------------------------------------------------- *)

let strict_ordinary_condition = new_definition
 `strict_ordinary_condition (D:E->bool) (N:E->bool) (psi:E->L)
     (a:A ring,h:L->A,p:A->K) (rho:E->(num->A)->num->A) <=>
        ?u. u IN group_carrier(FST(free_module a {i:num | i < 2})) /\
            (ring_unit a (u 0) \/ ring_unit a (u 1)) /\
            (!g. g IN D
                 ==> ?z. z IN ring_carrier a /\
                         rho g u =
                         SND(free_module a {i | i < 2})
                            (ring_mul a (h(psi g)) z) u /\
                         !v. v IN group_carrier(FST(free_module a {i | i < 2}))
                             ==> ?c. c IN ring_carrier a /\
                                     rho g v =
                                     group_mul (FST(free_module a {i | i < 2}))
                                       (SND(free_module a {i | i < 2}) z v)
                                       (SND(free_module a {i | i < 2}) c u)) /\
            (!g v. g IN N /\
                   v IN group_carrier(FST(free_module a {i | i < 2}))
                   ==> ?c. c IN ring_carrier a /\
                           rho g v =
                           group_mul (FST(free_module a {i | i < 2})) v
                             (SND(free_module a {i | i < 2}) c u))`;;

let STRICT_ORDINARY_CONDITION_STRICT = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L).
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l)
        ==> lift_condition_strict G 2 k rb (l,pl)
              (strict_ordinary_condition D N psi:
                 A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_strict; SUBSET] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A ring`; `h:L->A`; `p:A->K`;
                       `rho:E->(num->A)->num->A`;
                       `rho':E->(num->A)->num->A`] THEN
  REWRITE_TAC[strictly_equivalent_lifts] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `f:(num->A)->num->A` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < 2}`;
                 `free_module (a:A ring) {i:num | i < 2}`; `f:(num->A)->num->A`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':(num->A)->num->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> can (find_term ((=) `f:(num->A)->num->A`)) (concl th) &&
                     not(can (find_term ((=) `f':(num->A)->num->A`))
                         (concl th)))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] th)) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> can (find_term ((=) `f':(num->A)->num->A`)) (concl th) &&
                     is_comb(concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                     "module_isomorphism")) THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(f:(num->A)->num->A) u IN
                group_carrier(FST(free_module a {i:num | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_homomorphism" &&
        rand(concl th) = `f:(num->A)->num->A`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(f:(num->A)->num->A) u` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [artinian_local_algebra]) THEN
    SUBGOAL_THEN
     `!i. i < 2 ==> (p:A->K) ((f:(num->A)->num->A) u i) = p (u i)`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `u:num->A` o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "residue_vector")) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[];
                      DISCH_THEN(MP_TAC o C AP_THM `i:num`)] THEN
      REWRITE_TAC[residue_vector; RESTRICTION; IN_ELIM_THM; o_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`; `u:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
    MP_TAC(ISPECL [`a:A ring`; `(f:(num->A)->num->A) u`]
      FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[RESIDUE_MAP_UNIT; ARITH] THEN
    ASM_MESON_TAC[RESIDUE_MAP_UNIT; ARITH_RULE `0 < 2 /\ 1 < 2`];
    X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `psi:E->L`)) (concl th) &&
      can (find_term ((=) `rho:E->(num->A)->num->A`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul a ((h:L->A) (psi(g:E))) z IN ring_carrier a`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:L ring` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[artinian_local_algebra];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
      `(f:(num->A)->num->A) ((rho:E->(num->A)->num->A) g u)` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(rho':E->(num->A)->num->A) g v =
        (f:(num->A)->num->A) (rho g ((f':(num->A)->num->A) v))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(f':(num->A)->num->A) v` o check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 1 &&
        can (find_term ((=) `rho:E->(num->A)->num->A`)) bod)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `SND(free_module a {i:num | i < 2}) (z:A) ((f':(num->A)->num->A) v) IN
        group_carrier(FST(free_module a {i:num | i < 2})) /\
        SND(free_module a {i:num | i < 2}) (c:A) (u:num->A) IN
        group_carrier(FST(free_module a {i:num | i < 2}))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`g:E`; `v:num->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(rho':E->(num->A)->num->A) g v =
      (f:(num->A)->num->A) (rho g ((f':(num->A)->num->A) v))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:E`; `(f':(num->A)->num->A) v`] o
      check (fun th -> is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `N:E->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `SND(free_module a {i:num | i < 2}) (c:A) (u:num->A) IN
      group_carrier(FST(free_module a {i:num | i < 2}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;

let STRICT_ORDINARY_CONDITION_PUSHFORWARD = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L).
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l)
        ==> lift_condition_pushforward G 2 k rb (l,pl)
              (strict_ordinary_condition D N psi:
                 A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool)
              (strict_ordinary_condition D N psi:
                 B ring#(L->B)#(B->K)->(E->(num->B)->num->B)->bool)`,
  REWRITE_TAC[lift_condition_pushforward; SUBSET] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:A ring`; `h:L->A`; `p:A->K`; `b:B ring`;
                       `h':L->B`; `p':B->K`; `f:A->B`;
                       `rho:E->(num->A)->num->A`] THEN
  REWRITE_TAC[strict_ordinary_condition; pushforward_lift] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism a
              (free_module a {i:num | i < 2},free_module a {i | i < 2})
              ((rho:E->(num->A)->num->A) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [deformation_lift] o
      check (fun th -> let hd,_ = strip_comb(concl th) in
                       is_const hd && fst(dest_const hd) =
                         "deformation_lift")) THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  ASSUM_LIST(MAP_EVERY (fun th ->
    try STRIP_ASSUME_TAC(MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS th)
    with Failure _ -> ALL_TAC)) THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`] RESIDUE_VECTOR_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `residue_vector 2 (f:A->B) u` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G /\ (psi:E->L) g IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 1 &&
      can (find_term ((=) `psi:E->L`)) bod &&
      can (find_term ((=) `rho:E->(num->A)->num->A`)) bod)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(f:A->B) z` THEN
    MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `(rho:E->(num->A)->num->A) g`] PUSHFORWARD_MAP_2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC FREE_MODULE_2_LINE_CONDITION_HOMOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [`a:A ring`; `(rho:E->(num->A)->num->A) g`] THEN
      ASM_SIMP_TAC[ETA_AX]];
    X_GEN_TAC `g:E` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && can (find_term ((=) `N:E->bool`)) bod)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[FREE_MODULE_2_LINE_1] THEN
    DISCH_TAC THEN REWRITE_TAC[FREE_MODULE_2_LINE_1] THEN
    SUBGOAL_THEN `ring_1 b = (f:A->B)(ring_1 a)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FREE_MODULE_2_LINE_CONDITION_HOMOMORPHIC THEN
    MAP_EVERY EXISTS_TAC [`a:A ring`; `(rho:E->(num->A)->num->A) g`] THEN
    MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `(rho:E->(num->A)->num->A) g`] PUSHFORWARD_MAP_2) THEN
    ASM_SIMP_TAC[RING_1; ETA_AX]]);;

let STRICT_ORDINARY_CONDITION_RESIDUE_FIELD = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L).
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l) /\
        strict_ordinary_condition D N psi (k,pl,(I:K->K)) rb
        ==> lift_condition_residue_field G 2 k rb (l,pl)
              (strict_ordinary_condition D N psi:
                 A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool)`,
  let rv_inj th =
    let vs,bod = strip_forall(concl th) in
    length vs = 2 && is_imp bod && is_eq(rand bod) &&
    is_var(lhs(rand bod)) && is_var(rhs(rand bod)) &&
    type_of(lhs(rand bod)) = `:num->A` in
  REWRITE_TAC[lift_condition_residue_field; SUBSET] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->K` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  MAP_EVERY X_GEN_TAC [`a:A ring`; `h:L->A`; `p:A->K`;
                       `rho:E->(num->A)->num->A`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [deformation_lift] o
    check (fun th -> let hd,_ = strip_comb(concl th) in
                     is_const hd && fst(dest_const hd) =
                       "deformation_lift")) THEN
  SUBGOAL_THEN
   `!g v. g IN group_carrier G /\
          v IN group_carrier(FST(free_module a {i:num | i < 2}))
          ==> (rho:E->(num->A)->num->A) g v IN
              group_carrier(FST(free_module a {i | i < 2}))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
      let hd,_ = strip_comb(concl th) in
      is_const hd && fst(dest_const hd) = "group_module")) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier l ==> (p:A->K)((h:L->A) x) = pl x`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [artinian_local_algebra]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
  SUBGOAL_THEN `ring_isomorphism(a:A ring,k:K ring) p` MP_TAC THENL
   [REWRITE_TAC[RING_ISOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [artinian_local_algebra]) THEN
    SIMP_TAC[residue_map; ring_epimorphism];
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:K->A` STRIP_ASSUME_TAC)] THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `a:A ring`; `q:K->A`] RESIDUE_VECTOR_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`] RESIDUE_VECTOR_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 2 ==> (w:num->K) i IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(w:num->K) IN group_carrier(FST(free_module k {i:num | i < 2}))` THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `residue_vector 2 (p:A->K) (residue_vector 2 q w) = w`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `residue_vector 2 (I:K->K) w` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RESIDUE_VECTOR_RESIDUE_VECTOR THEN ASM_SIMP_TAC[I_THM];
      MATCH_MP_TAC(ISPECL [`2`; `k:K ring`] RESIDUE_VECTOR_I) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(free_module a {i:num | i < 2})) /\
          y IN group_carrier(FST(free_module a {i:num | i < 2})) /\
          residue_vector 2 (p:A->K) x = residue_vector 2 p y
          ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `x:num->A`; `y:num->A`] FREE_MODULE_2_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `residue_vector 2 (p:A->K) x = residue_vector 2 p y`)) THEN
    REWRITE_TAC[RESIDUE_VECTOR_EQ] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
    REWRITE_TAC[ARITH] THEN
    MP_TAC(ISPECL [`a:A ring`; `x:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
    MP_TAC(ISPECL [`a:A ring`; `y:num->A`] FREE_MODULE_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 2 && is_imp bod && is_eq(rand bod) &&
      is_var(lhs(rand bod)) && type_of(lhs(rand bod)) = `:A`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `residue_vector 2 (q:K->A) w` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G /\ (psi:E->L) g IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      let vs,bod = strip_forall(concl th) in
      length vs = 1 &&
      can (find_term ((=) `psi:E->L`)) bod &&
      can (find_term ((=) `rb:E->(num->K)->num->K`)) bod)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(q:K->A) z` THEN
    SUBGOAL_THEN
     `(q:K->A) z IN ring_carrier a /\ (h:L->A)(psi(g:E)) IN ring_carrier a`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check rv_inj) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[RING_MUL]];
      X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `residue_vector 2 (p:A->K) v` o
        check (fun th ->
          let vs,bod = strip_forall(concl th) in
          length vs = 1 &&
          can (find_term ((=) `rb:E->(num->K)->num->K`)) bod)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC)] THEN
      EXISTS_TAC `(q:K->A) c` THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `SND(free_module a {i:num | i < 2}) ((q:K->A) z) v IN
        group_carrier(FST(free_module a {i | i < 2})) /\
        SND(free_module a {i:num | i < 2}) ((q:K->A) c)
          (residue_vector 2 q w) IN
        group_carrier(FST(free_module a {i | i < 2}))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check rv_inj) THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `a:A ring`
          FREE_MODULE_2_CLOSED))) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    MAP_EVERY X_GEN_TAC [`g:E`; `v:num->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:E`; `residue_vector 2 (p:A->K) v`] o
      check (fun th ->
        let vs,bod = strip_forall(concl th) in
        length vs = 2 && can (find_term ((=) `N:E->bool`)) bod)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_THEN `c:K` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `(q:K->A) c` THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `SND(free_module a {i:num | i < 2}) ((q:K->A) c)
        (residue_vector 2 q w) IN
      group_carrier(FST(free_module a {i | i < 2}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(SPEC `a:A ring` FREE_MODULE_2_CLOSED)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check rv_inj) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `a:A ring`
        FREE_MODULE_2_CLOSED))) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;

let STRICT_ORDINARY_CONDITION_JOINT = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L) s.
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l) /\
        s IN D /\ s IN N /\ ~(pl(psi s) = ring_1 k)
        ==> lift_condition_joint G 2 k rb (l,pl)
              (strict_ordinary_condition D N psi:
                 C ring#(L->C)#(C->K)->(E->(num->C)->num->C)->bool)
              (strict_ordinary_condition D N psi:
                 A ring#(L->A)#(A->K)->(E->(num->A)->num->A)->bool)
              (strict_ordinary_condition D N psi:
                 B ring#(L->B)#(B->K)->(E->(num->B)->num->B)->bool)`,
  let is_app_of s tm =
    let hd,_ = strip_comb tm in is_const hd && fst(dest_const hd) = s in
  let dclause f th =
    let vs,bod = strip_forall(concl th) in
    length vs = 1 && can (find_term ((=) `psi:E->L`)) bod &&
    can (find_term ((=) f)) bod
  and nclause f th =
    let vs,bod = strip_forall(concl th) in
    length vs = 2 && can (find_term ((=) `N:E->bool`)) bod &&
    can (find_term ((=) f)) bod in
  REWRITE_TAC[lift_condition_joint; SUBSET] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`r:C ring`; `hr:L->C`; `pr:C->K`; `a:A ring`; `ha:L->A`; `pa:A->K`;
    `b:B ring`; `hb:L->B`; `pb:B->K`; `fa:C->A`; `fb:C->B`;
    `rho:E->(num->C)->num->C`] THEN
  REWRITE_TAC[pushforward_lift] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_app_of "strict_ordinary_condition" (concl th) &&
    can (find_term ((=) `pa:A->K`)) (concl th))) THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  DISCH_THEN(X_CHOOSE_THEN `ua:num->A` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_app_of "strict_ordinary_condition" (concl th) &&
    can (find_term ((=) `pb:B->K`)) (concl th))) THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  DISCH_THEN(X_CHOOSE_THEN `ub:num->B` (MAP_EVERY ASSUME_TAC o CONJUNCTS)) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism r
              (free_module r {i:num | i < 2},free_module r {i | i < 2})
              ((rho:E->(num->C)->num->C) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [deformation_lift] o
      check (is_app_of "deformation_lift" o concl)) THEN
    SIMP_TAC[group_module];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[FORALL_AND_THM;
                 TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `hr:L->C`)) (concl th) &&
                     can (find_term ((=) `fa:C->A`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [artinian_local_algebra] o
    check (fun th -> is_app_of "artinian_local_algebra" (concl th) &&
                     can (find_term ((=) `hr:L->C`)) (concl th))) THEN
  RING_HOMOMORPHISMS_FACTS_TAC THEN
  SUBGOAL_THEN `(s:E) IN group_carrier G /\ (psi:E->L) s IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(s:E) IN D`) o SPEC `s:E` o
    check (dclause `fa:C->A`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `zas:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(s:E) IN D`) o SPEC `s:E` o
    check (dclause `fb:C->B`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `zbs:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `(s:E) IN N`) o
    REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM] o SPEC `s:E` o
    check (nclause `fa:C->A`)) THEN
  FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `(s:E) IN N`) o
    REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM] o SPEC `s:E` o
    check (nclause `fb:C->B`)) THEN
  MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `b:B ring`; `k:K ring`; `pr:C->K`;
                 `fa:C->A`; `fb:C->B`; `(rho:E->(num->C)->num->C) s`;
                 `ua:num->A`; `ub:num->B`; `(hr:L->C)(psi(s:E))`;
                 `zas:A`; `zbs:B`] FREE_MODULE_2_JOINT_DISTINGUISHED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `u:num->C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `ca:A` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `cb:B` STRIP_ASSUME_TAC)))))] THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  EXISTS_TAC `u:num->C` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G /\ (psi:E->L) g IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
      check (dclause `fa:C->A`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `za:A` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
      check (dclause `fb:C->B`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `zb:B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `b:B ring`; `fa:C->A`; `fb:C->B`;
                   `(rho:E->(num->C)->num->C) g`; `u:num->C`; `ua:num->A`;
                   `ub:num->B`; `ca:A`; `cb:B`; `(hr:L->C)(psi(g:E))`;
                   `za:A`; `zb:B`] FREE_MODULE_2_JOINT_LINE_STRICT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; REWRITE_TAC[]];
    X_GEN_TAC `g:E` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `(g:E) IN N`) o
      REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM] o SPEC `g:E` o
      check (nclause `fa:C->A`)) THEN
    FIRST_ASSUM(ASSUME_TAC o C MATCH_MP (ASSUME `(g:E) IN N`) o
      REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM] o SPEC `g:E` o
      check (nclause `fb:C->B`)) THEN
    MP_TAC(ISPECL [`r:C ring`; `a:A ring`; `b:B ring`; `fa:C->A`; `fb:C->B`;
                   `(rho:E->(num->C)->num->C) g`; `u:num->C`; `ua:num->A`;
                   `ub:num->B`; `ca:A`; `cb:B`]
      FREE_MODULE_2_JOINT_LINE_UNIPOTENT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; REWRITE_TAC[]]]);;

let STRICT_ORDINARY_CONDITION_COCYCLES = prove
 (`!G (top:E topology) (k:K ring) rb l (pl:L->K) D N (psi:E->L) s.
        topological_group G top /\
        discrete_group_module k G top (free_module k {i:num | i < 2}) rb /\
        residue_map (l,k) pl /\
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l) /\
        s IN D /\ s IN N /\ ~(pl(psi s) = ring_1 k) /\
        strict_ordinary_condition D N psi (k,pl,(I:K->K)) rb
        ==> lift_condition_strict G 2 k rb (l,pl)
              (\(x:(K#K)ring#(L->K#K)#(K#K->K))
                (rho:E->(num->K#K)->num->K#K).
                  strict_ordinary_condition D N psi x rho /\
                  kernel_condition G 2
                    {h | h subgroup_of G /\ open_in top h} x rho) /\
            condition_cocycles G 2 k rb pl
              (\x rho. strict_ordinary_condition D N psi x rho /\
                       kernel_condition G 2
                         {h | h subgroup_of G /\ open_in top h} x rho)
            subgroup_of
            FST(product_module (group_carrier G)
                  (\g. hom_module k (free_module k {i | i < 2},
                                     free_module k {i | i < 2}))) /\
            principal_crossed_homomorphisms G
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action G (free_module k {i | i < 2}) rb rb)
            SUBSET
            condition_cocycles G 2 k rb pl
              (\x rho. strict_ordinary_condition D N psi x rho /\
                       kernel_condition G 2
                         {h | h subgroup_of G /\ open_in top h} x rho) /\
            condition_cocycles G 2 k rb pl
              (\x rho. strict_ordinary_condition D N psi x rho /\
                       kernel_condition G 2
                         {h | h subgroup_of G /\ open_in top h} x rho)
            SUBSET
            continuous_crossed_homomorphisms G top
              (hom_module k (free_module k {i | i < 2},
                             free_module k {i | i < 2}))
              (hom_module_action G (free_module k {i | i < 2}) rb rb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_CONDITION_STRICT_CONJ THEN
    ASM_SIMP_TAC[ETA_AX; STRICT_ORDINARY_CONDITION_STRICT;
                 KERNEL_CONDITION_STRICT];
    MP_TAC(ISPECL
     [`G:E group`; `top:E topology`; `2`; `k:K ring`;
      `rb:E->(num->K)->num->K`; `l:L ring`; `pl:L->K`;
      `strict_ordinary_condition D N (psi:E->L):
         (K#K)ring#(L->K#K)#(K#K->K)->(E->(num->K#K)->num->K#K)->bool`;
      `strict_ordinary_condition D N (psi:E->L):
         (K#(num->K))ring#(L->K#(num->K))#(K#(num->K)->K)->
         (E->(num->K#(num->K))->num->K#(num->K))->bool`]
      CONDITION_COCYCLES_CONTINUOUS_SUBGROUP) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_SIMP_TAC[STRICT_ORDINARY_CONDITION_STRICT;
                 STRICT_ORDINARY_CONDITION_RESIDUE_FIELD;
                 STRICT_ORDINARY_CONDITION_PUSHFORWARD] THEN
    MATCH_MP_TAC STRICT_ORDINARY_CONDITION_JOINT THEN
    EXISTS_TAC `s:E` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tangent space. Over the dual numbers the tangent lift (1 + eps c) rb  *)
(* is strictly ordinary exactly when, after a coboundary, B(g) = c(g) o      *)
(* rb(g) has the residual shape with the same line u: for g in D, B(g) u =   *)
(* (pl(psi g) y) u and B(g) v = y v + (.) u, and for g in N, B(g) v lies in  *)
(* k u. With the witness line u + eps 0 the shape gives the condition        *)
(* (TANGENT_LIFT_STRICT_ORDINARY_LINE). Conversely, from a witness u + eps   *)
(* u1 and any linear X with X u = u1 (HOM_MODULE_FREE_MODULE_2_UNIMODULAR),  *)
(* the cohomologous cocycle c + g.X - X has the shape                        *)
(* (TANGENT_LIFT_STRICT_ORDINARY_SHAPE). With                                *)
(* STRICTLY_EQUIVALENT_TANGENT_LIFTS and STRICT_ORDINARY_CONDITION_STRICT    *)
(* this describes the tangent cocycles (STRICT_ORDINARY_CONDITION_TANGENT):  *)
(* L^{str-ord} consists of the classes [c] with (c - dX)(D) in b_0(u) and (c *)
(* - dX)(N) in n_1(u), where b_0(u) is the upper triangular maps with equal  *)
(* diagonal entries and n_1(u) the maps into the line. When some s in D and  *)
(* N has pl(psi s) <> 1 the residual line is unique up to a unit             *)
(* (FREE_MODULE_2_LINE_DISTINGUISHED_UNIQUE), so the line can be fixed       *)
(* (STRICT_ORDINARY_CONDITION_TANGENT_LINE).                                 *)
(*                                                                           *)
(* FREE_MODULE_2_CARRIER_TAC proves carrier membership by backward chaining  *)
(* through the closure lemmas, the coordinates and the membership            *)
(* implications among the assumptions; the simplifier fails on nested goals  *)
(* such as x + c g (a u) IN carrier.                                         *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_2_CARRIER_TAC : tactic =
  let is_mem_goal tm =
    match tm with Comb(Comb(Const("IN",_),x),_) -> not(is_var x) | _ -> false in
  let coords = map (fun i -> GEN_ALL(DISCH_ALL(i(UNDISCH(SPEC_ALL
                  FREE_MODULE_2_IN_CARRIER))))) [CONJUNCT1; CONJUNCT2] in
  let coord_tac (asl,w as g) =
    match w with
      Comb(Comb(Const("IN",_),Comb(f,n)),Comb(Const("ring_carrier",_),r))
        when n = `0` || n = `1` ->
        let th = if n = `0` then el 0 coords else el 1 coords in
        MATCH_MP_TAC(ISPECL [f; r] th) g
    | _ -> failwith "coord_tac" in
  let base = CONJUNCTS(SPEC_ALL FREE_MODULE_2_CLOSED) @
             [RING_MUL; RING_ADD; RING_SUB; RING_0; RING_1; RING_NEG; RING_INV;
              GROUP_ID] in
  let imps = filter (fun th -> is_imp(snd(strip_forall(concl th)))) base
  and facts = filter
    (fun th -> not(is_imp(snd(strip_forall(concl th))))) base in
  let rec tac depth (asl,w as g) =
    if depth > 12 then NO_TAC g else
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     FIRST (map MATCH_ACCEPT_TAC facts) ORELSE
     (if not (is_mem_goal w) then ARITH_TAC else
      (coord_tac THEN tac (depth + 1)) ORELSE
      FIRST (map (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[ETA_AX] THEN
                            REPEAT CONJ_TAC THEN
                            tac (depth + 1)) imps) ORELSE
      FIRST_ASSUM(fun th ->
        let c = snd(strip_forall(concl th)) in
        if is_imp c && is_mem_goal (rand c)
        then MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN tac (depth + 1)
        else NO_TAC))) g in
  tac 0;;

let HOM_MODULE_FREE_MODULE_2_UNIMODULAR = prove
 (`!(k:K ring) u v.
        field k /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        v IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> ?X. X IN group_carrier(FST(hom_module k
                       (free_module k {i | i < 2},free_module k {i | i < 2})))
                /\ X u = v`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `?j. j < 2 /\ ring_unit k ((u:num->K) j)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [EXISTS_TAC `0`; EXISTS_TAC `1`] THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < 2 ==> (u:num->K) i IN ring_carrier k` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
     (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
    ASM_SIMP_TAC[FREE_MODULE_2_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`k:K ring`; `{i:num | i < 2}`;
    `FST(free_module (k:K ring) {i:num | i < 2})`;
    `SND(free_module (k:K ring) {i:num | i < 2})`;
    `\i:num. if i = j then SND(free_module (k:K ring) {i:num | i < 2})
                             (ring_inv k ((u:num->K) j)) v
             else group_id(FST(free_module k {i:num | i < 2}))`]
   FREE_MODULE_UNIVERSAL)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_FREE_MODULE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN FREE_MODULE_2_CARRIER_TAC;
    DISCH_THEN(X_CHOOSE_THEN `h:(num->K)->num->K` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))))] THEN
  EXISTS_TAC `RESTRICTION (group_carrier(FST(free_module (k:K ring)
                {i:num | i < 2}))) (h:(num->K)->num->K)` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN; MODULE_FREE_MODULE;
               RESTRICTION] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
    snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> is_comb(concl th) &&
        rand(concl th) = `h:(num->K)->num->K`)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `h:(num->K)->num->K`; `u:num->K`]
    FREE_MODULE_2_ENDOMORPHISM_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th)) THEN
  REWRITE_TAC[ARITH] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
                (ARITH_RULE `j < 2 ==> j = 0 \/ j = 1`))
  THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[ARITH; FREE_MODULE_2_IN_CARRIER; IN_ELIM_THM] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS; FREE_MODULE_OPERATIONS; RESTRICTION;
              IN_ELIM_THM; ARITH] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_RINV o check (fun th ->
    can (find_term ((=) `ring_unit:K ring->K->bool`)) (concl th))) THEN
  RING_ATOMS_TAC THEN ASM_SIMP_TAC[FREE_MODULE_2_IN_CARRIER; RING_INV]);;

let FREE_MODULE_2_LINE_DISTINGUISHED_UNIQUE = prove
 (`!(k:K ring) M u w x z z'.
        field k /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) M /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        w IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (w 0) \/ ring_unit k (w 1)) /\
        x IN ring_carrier k /\ z IN ring_carrier k /\ z' IN ring_carrier k /\
        ~(x = ring_1 k) /\
        M u = SND(free_module k {i | i < 2}) (ring_mul k x z) u /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     M v = group_mul (FST(free_module k {i | i < 2}))
                             (SND(free_module k {i | i < 2}) z v)
                             (SND(free_module k {i | i < 2}) c u)) /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     M v = group_mul (FST(free_module k {i | i < 2})) v
                             (SND(free_module k {i | i < 2}) c u)) /\
        M w = SND(free_module k {i | i < 2}) (ring_mul k x z') w /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     M v = group_mul (FST(free_module k {i | i < 2}))
                             (SND(free_module k {i | i < 2}) z' v)
                             (SND(free_module k {i | i < 2}) c w)) /\
        (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
             ==> ?c. c IN ring_carrier k /\
                     M v = group_mul (FST(free_module k {i | i < 2})) v
                             (SND(free_module k {i | i < 2}) c w))
        ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                w = SND(free_module k {i | i < 2}) a u`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!y t. y IN group_carrier(FST(free_module k {i:num | i < 2})) /\
          (ring_unit k (y 0) \/ ring_unit k (y 1)) /\ t IN ring_carrier k /\
          (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
               ==> ?c. c IN ring_carrier k /\
                       (M:(num->K)->num->K) v =
                       group_mul (FST(free_module k {i | i < 2}))
                         (SND(free_module k {i | i < 2}) t v)
                         (SND(free_module k {i | i < 2}) c y)) /\
          (!v. v IN group_carrier(FST(free_module k {i | i < 2}))
               ==> ?c. c IN ring_carrier k /\
                       M v = group_mul (FST(free_module k {i | i < 2})) v
                               (SND(free_module k {i | i < 2}) c y))
          ==> t = ring_1 k`
  (fun th -> MP_TAC(SPECL [`u:num->K`; `z:K`] th) THEN
             MP_TAC(SPECL [`w:num->K`; `z':K`] th)) THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:K ring`; `M:(num->K)->num->K`; `y:num->K`; `t:K`]
      FREE_MODULE_2_LINE_CONDITION) THEN
    MP_TAC(ISPECL [`k:K ring`; `M:(num->K)->num->K`; `y:num->K`; `ring_1 k:K`]
      FREE_MODULE_2_LINE_CONDITION) THEN
    ASM_REWRITE_TAC[RING_1; GSYM FREE_MODULE_2_LINE_1] THEN
    REPEAT DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> is_comb(concl th) &&
        rand(concl th) = `M:(num->K)->num->K`)) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th) &&
        can (find_term ((=) `y:num->K`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV o check (fun th ->
        can (find_term ((=) `ring_unit:K ring->K->bool`)) (concl th) &&
        can (find_term ((=) `y:num->K`)) (concl th) &&
        not(is_disj(concl th)))) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_conj(concl th) &&
        can (find_term ((=) `ring_sub:K ring->K->K->K`)) (concl th)))) THEN
    RING_ATOMS_TAC THEN REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `M:(num->K)->num->K`; `u:num->K`; `x:K`;
                 `ring_1 k:K`; `w:num->K`] FREE_MODULE_2_EIGENVECTOR_LINE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_1; RING_SUB_EQ_0];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term ((=) `w:num->K`)) (concl th))) THEN
    ASM_REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; FREE_MODULE_2_IN_CARRIER; RING_UNIT_0;
                 FIELD_NONTRIVIAL; TRIVIAL_RING_10]]);;

let TANGENT_LIFT_STRICT_ORDINARY_LINE = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L) u c.
        field k /\ residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l) /\
        u IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        (!g. g IN group_carrier G
             ==> c g IN group_carrier(FST(hom_module k
                          (free_module k {i | i < 2},
                           free_module k {i | i < 2})))) /\
        (!g. g IN D
             ==> ?z. z IN ring_carrier k /\
                     rb g u =
                     SND(free_module k {i | i < 2}) (ring_mul k (pl(psi g)) z)
                       u /\
                     !v. v IN group_carrier(FST(free_module k {i | i < 2}))
                         ==> ?a. a IN ring_carrier k /\
                                 rb g v =
                                 group_mul (FST(free_module k {i | i < 2}))
                                   (SND(free_module k {i | i < 2}) z v)
                                   (SND(free_module k {i | i < 2}) a u)) /\
        (!g v. g IN N /\ v IN group_carrier(FST(free_module k {i | i < 2}))
               ==> ?a. a IN ring_carrier k /\
                       rb g v =
                       group_mul (FST(free_module k {i | i < 2})) v
                         (SND(free_module k {i | i < 2}) a u)) /\
        (!g. g IN D
             ==> ?y. y IN ring_carrier k /\
                     c g (rb g u) =
                     SND(free_module k {i | i < 2}) (ring_mul k (pl(psi g)) y)
                       u /\
                     !v. v IN group_carrier(FST(free_module k {i | i < 2}))
                         ==> ?a. a IN ring_carrier k /\
                                 c g (rb g v) =
                                 group_mul (FST(free_module k {i | i < 2}))
                                   (SND(free_module k {i | i < 2}) y v)
                                   (SND(free_module k {i | i < 2}) a u)) /\
        (!g v. g IN N /\ v IN group_carrier(FST(free_module k {i | i < 2}))
               ==> ?a. a IN ring_carrier k /\
                       c g (rb g v) = SND(free_module k {i | i < 2}) a u)
        ==> strict_ordinary_condition D N psi
              (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)
              (tangent_lift 2 k rb c)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS) THEN
  REWRITE_TAC[artinian_local_algebra] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th);
    IN_ELIM_THM])) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> (c:E->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < 2}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `EXTENSIONAL:((num->K)->bool)->
             ((num->K)->num->K)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT2)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
   [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
    `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL_ID))
   (ISPECL [`k:K ring`; `{i:num | i < 2}`] MODULE_FREE_MODULE)) THEN
  SUBGOAL_THEN `!g. g IN D ==> (pl:L->K)(psi(g:E)) IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:L ring` THEN
    ASM_SMT_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  REWRITE_TAC[strict_ordinary_condition] THEN
  EXISTS_TAC `dual_vector 2 (u:num->K)
                (group_id(FST(free_module (k:K ring) {i:num | i < 2})))` THEN
  ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`dual_numbers_ring(k:K ring)`; `k:K ring`;
                   `FST:K#K->K`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[dual_vector; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_0;
                 FREE_MODULE_2_IN_CARRIER] THEN
    UNDISCH_TAC `ring_unit (k:K ring) (u 0) \/ ring_unit k (u 1)` THEN
    ASM_SIMP_TAC[FIELD_UNIT; FREE_MODULE_2_IN_CARRIER];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
        check (fun th ->
        is_forall(concl th) && can (find_term ((=) `D:E->bool`)) (concl th) &&
        can (find_term ((=) `pl:L->K`)) (concl th) &&
        can (find_term ((=) `rb:E->(num->K)->num->K`)) (concl th) &&
        not(can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th)))) THEN
      DISCH_THEN(X_CHOOSE_THEN `z:K` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
        check (fun th ->
        is_forall(concl th) && can (find_term ((=) `D:E->bool`)) (concl th) &&
        can (find_term ((=) `pl:L->K`)) (concl th) &&
        can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `y:K` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
      EXISTS_TAC `(z:K,y:K)` THEN
      REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR; GROUP_ID] THEN
      ASM_SIMP_TAC[DUAL_VECTOR_OPERATIONS; RING_MUL; RING_ADD; RING_0;
                     RING_MUL_RZERO; RING_ADD_RZERO; GROUP_MUL_LID;
                     FREE_MODULE_2_CLOSED];
      REWRITE_TAC[FORALL_DUAL_VECTOR] THEN
        MAP_EVERY X_GEN_TAC [`v0:num->K`; `v1:num->K`] THEN STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME
          `(v0:num->K) IN group_carrier(FST(free_module (k:K ring)
                                            {i:num | i < 2}))`)
          o SPEC `v0:num->K` o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `c:E->(num->K)->num->K`))
            (concl th) && not(can (find_term ((=) `D:E->bool`)) (concl th)) &&
            not(can (find_term ((=) `N:E->bool`)) (concl th)) &&
            length(fst(strip_forall(concl th))) = 1)) THEN
        DISCH_THEN(X_CHOOSE_THEN `b0:K` STRIP_ASSUME_TAC) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME
          `(v1:num->K) IN group_carrier(FST(free_module (k:K ring)
                                            {i:num | i < 2}))`)
          o SPEC `v1:num->K` o check (fun th ->
          is_forall(concl th) &&
          not(can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th)) &&
          not(can (find_term ((=) `D:E->bool`)) (concl th)) &&
          can (find_term ((=) `z:K`)) (concl th))) THEN
        DISCH_THEN(X_CHOOSE_THEN `a1:K` STRIP_ASSUME_TAC) THEN
        FIRST_ASSUM(MP_TAC o C MP (ASSUME
          `(v0:num->K) IN group_carrier(FST(free_module (k:K ring)
                                            {i:num | i < 2}))`)
          o SPEC `v0:num->K` o check (fun th ->
          is_forall(concl th) &&
          not(can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th)) &&
          not(can (find_term ((=) `D:E->bool`)) (concl th)) &&
          can (find_term ((=) `z:K`)) (concl th))) THEN
        DISCH_THEN(X_CHOOSE_THEN `a0:K` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `(a0:K,ring_add k (a1:K) b0)` THEN
        ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_ADD] THEN
        ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR] THEN
      ASM_SIMP_TAC[DUAL_VECTOR_OPERATIONS; GROUP_ID; RING_ADD;
                     FREE_MODULE_2_CLOSED; GROUP_MUL_LID] THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        (ISPECL [`k:K ring`; `2`] DUAL_VECTOR_EQ) o
          snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_ADD]; DISCH_THEN
          SUBST1_TAC] THEN
      REWRITE_TAC[] THEN
        W(MP_TAC o PART_MATCH (lhand o rand)
          (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
          snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_ADD]; DISCH_THEN
          SUBST1_TAC] THEN
        REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
        RING_ATOMS_TAC THEN ASM_SIMP_TAC[FREE_MODULE_2_IN_CARRIER]];
    X_GEN_TAC `g:E` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC THEN REWRITE_TAC[FORALL_DUAL_VECTOR] THEN
      MAP_EVERY X_GEN_TAC [`v0:num->K`; `v1:num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:E) IN N`) (ASSUME
        `(v0:num->K) IN group_carrier(FST(free_module (k:K ring)
                                          {i:num | i < 2}))`))
        o SPECL [`g:E`; `v0:num->K`] o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `N:E->bool`)) (concl th) &&
          can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:K` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:E) IN N`) (ASSUME
        `(v1:num->K) IN group_carrier(FST(free_module (k:K ring)
                                          {i:num | i < 2}))`))
        o SPECL [`g:E`; `v1:num->K`] o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `N:E->bool`)) (concl th) &&
          not(can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th)) &&
          can (find_term ((=) `rb:E->(num->K)->num->K`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `a1:K` STRIP_ASSUME_TAC) THEN
      FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:E) IN N`) (ASSUME
        `(v0:num->K) IN group_carrier(FST(free_module (k:K ring)
                                          {i:num | i < 2}))`))
        o SPECL [`g:E`; `v0:num->K`] o check (fun th ->
          is_forall(concl th) && can (find_term ((=) `N:E->bool`)) (concl th) &&
          not(can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th)) &&
          can (find_term ((=) `rb:E->(num->K)->num->K`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `a0:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(a0:K,ring_add k (a1:K) b0)` THEN
      ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_ADD] THEN
      ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR] THEN
      ASM_SIMP_TAC[DUAL_VECTOR_OPERATIONS; GROUP_ID; RING_ADD;
                   FREE_MODULE_2_CLOSED; GROUP_MUL_LID] THEN
      W(MP_TAC o PART_MATCH (lhand o rand)
        (ISPECL [`k:K ring`; `2`] DUAL_VECTOR_EQ) o
        snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_ADD]; DISCH_THEN
        SUBST1_TAC] THEN
      REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
        snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_ADD]; DISCH_THEN
        SUBST1_TAC] THEN
      REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      RING_ATOMS_TAC THEN ASM_SIMP_TAC[FREE_MODULE_2_IN_CARRIER]]);;

let TANGENT_LIFT_STRICT_ORDINARY_SHAPE = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L) c u0 u1 X.
        field k /\ residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l) /\
        (!g. g IN group_carrier G
             ==> c g IN group_carrier(FST(hom_module k
                          (free_module k {i | i < 2},
                           free_module k {i | i < 2})))) /\
        u0 IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        u1 IN group_carrier(FST(free_module k {i:num | i < 2})) /\
        module_homomorphism k
          (free_module k {i:num | i < 2},free_module k {i | i < 2}) X /\
        X u0 = u1 /\
        (!g. g IN D
             ==> ?z. z IN ring_carrier(dual_numbers_ring k) /\
                     tangent_lift 2 k rb c g (dual_vector 2 u0 u1) =
                     SND(free_module (dual_numbers_ring k) {i | i < 2})
                       (ring_mul (dual_numbers_ring k) (pl(psi g),ring_0 k) z)
                       (dual_vector 2 u0 u1) /\
                     !v. v IN group_carrier(FST(free_module
                                (dual_numbers_ring k) {i | i < 2}))
                         ==> ?a. a IN ring_carrier(dual_numbers_ring k) /\
                                 tangent_lift 2 k rb c g v =
                                 group_mul (FST(free_module
                                   (dual_numbers_ring k) {i | i < 2}))
                                   (SND(free_module (dual_numbers_ring k)
                                      {i | i < 2}) z v)
                                   (SND(free_module (dual_numbers_ring k)
                                      {i | i < 2}) a (dual_vector 2 u0 u1))) /\
        (!g v. g IN N /\
               v IN group_carrier(FST(free_module (dual_numbers_ring k)
                                        {i | i < 2}))
               ==> ?a. a IN ring_carrier(dual_numbers_ring k) /\
                       tangent_lift 2 k rb c g v =
                       group_mul (FST(free_module (dual_numbers_ring k)
                                        {i | i < 2})) v
                         (SND(free_module (dual_numbers_ring k) {i | i < 2})
                            a (dual_vector 2 u0 u1)))
        ==> (!g. g IN D
                 ==> (?z. z IN ring_carrier k /\
                          rb g u0 =
                          SND(free_module k {i | i < 2})
                            (ring_mul k (pl(psi g)) z) u0 /\
                          !v. v IN group_carrier(FST(free_module k
                                                      {i | i < 2}))
                              ==> ?a. a IN ring_carrier k /\
                                      rb g v =
                                      group_mul (FST(free_module k
                                                       {i | i < 2}))
                                        (SND(free_module k {i | i < 2}) z v)
                                        (SND(free_module k {i | i < 2}) a
                                           u0)) /\
                     (?y. y IN ring_carrier k /\
                          group_mul (FST(free_module k {i | i < 2}))
                            (c g (rb g u0))
                            (group_div (FST(free_module k {i | i < 2}))
                               (rb g (X u0)) (X (rb g u0))) =
                          SND(free_module k {i | i < 2})
                            (ring_mul k (pl(psi g)) y) u0 /\
                          !v. v IN group_carrier(FST(free_module k
                                                      {i | i < 2}))
                              ==> ?a. a IN ring_carrier k /\
                                      group_mul (FST(free_module k
                                                       {i | i < 2}))
                                        (c g (rb g v))
                                        (group_div (FST(free_module k
                                                          {i | i < 2}))
                                           (rb g (X v)) (X (rb g v))) =
                                      group_mul (FST(free_module k
                                                       {i | i < 2}))
                                        (SND(free_module k {i | i < 2}) y v)
                                        (SND(free_module k {i | i < 2}) a
                                           u0))) /\
            (!g v. g IN N /\
                   v IN group_carrier(FST(free_module k {i | i < 2}))
                   ==> (?a. a IN ring_carrier k /\
                            rb g v =
                            group_mul (FST(free_module k {i | i < 2})) v
                              (SND(free_module k {i | i < 2}) a u0)) /\
                       (?a. a IN ring_carrier k /\
                            group_mul (FST(free_module k {i | i < 2}))
                              (c g (rb g v))
                              (group_div (FST(free_module k {i | i < 2}))
                                 (rb g (X v)) (X (rb g v))) =
                            SND(free_module k {i | i < 2}) a u0))`,
  (REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th);
    IN_ELIM_THM])) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> (c:E->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < 2}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:E` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `EXTENSIONAL:((num->K)->bool)->
             ((num->K)->num->K)->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT2)
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP (REWRITE_RULE[PAIR] (ISPECL
   [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
    `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_SMUL_ID))
   (ISPECL [`k:K ring`; `{i:num | i < 2}`] MODULE_FREE_MODULE)) THEN
  SUBGOAL_THEN `!g. g IN D ==> (pl:L->K)(psi(g:E)) IN ring_carrier k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:L ring` THEN
    ASM_SMT_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `X:(num->K)->num->K`)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `X:(num->K)->num->K`)) THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC) THEN
  CONJ_TAC THENL
   [(X_GEN_TAC `g:E` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `tangent_lift:num->K ring->(E->(num->K)->num->K)->
             (E->(num->K)->num->K)->E->(num->K#K)->num->K#K`)) (concl th) &&
      can (find_term ((=) `D:E->bool`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:K#K` MP_TAC) THEN
  SPEC_TAC(`z:K#K`,`z:K#K`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`z0:K`; `z1:K`] THEN
  REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR; DUAL_VECTOR_OPERATIONS; RING_MUL;
               RING_ADD; RING_0]) THEN
    (SUBGOAL_THEN `(pl:L->K)(psi(g:E)) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL] THEN
  ASM_SIMP_TAC[DUAL_VECTOR_OPERATIONS; RING_MUL]) THEN
    (W(MP_TAC o PART_MATCH (lhand o rand)
       (ISPECL [`k:K ring`; `2`] DUAL_VECTOR_EQ) o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_MUL; RING_ADD; RING_0];
    DISCH_THEN SUBST1_TAC THEN STRIP_TAC]) THEN
    (SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> ?a0 a1. a0 IN ring_carrier k /\ a1 IN ring_carrier k /\
                    (rb:E->(num->K)->num->K) g w =
                    group_mul (FST(free_module k {i | i < 2}))
                      (SND(free_module k {i | i < 2}) z0 w)
                      (SND(free_module k {i | i < 2}) a0 u0) /\
                    (c:E->(num->K)->num->K) g (rb g w) =
                    group_mul (FST(free_module k {i | i < 2}))
                      (SND(free_module k {i | i < 2}) z1 w)
                      (group_mul (FST(free_module k {i | i < 2}))
                         (SND(free_module k {i | i < 2}) a0 u1)
                         (SND(free_module k {i | i < 2}) a1 u0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `dual_vector 2 (w:num->K)
        (group_id(FST(free_module (k:K ring) {i:num | i < 2})))` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `z0:K`)) (concl th) &&
        can (find_term ((=) `tangent_lift:num->K ring->(E->(num->K)->num->K)->
             (E->(num->K)->num->K)->E->(num->K#K)->num->K#K`)) (concl th))) THEN
    ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K#K` MP_TAC) THEN
    SPEC_TAC(`a:K#K`,`a:K#K`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a0:K`; `a1:K`] THEN
    REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`a0:K`; `a1:K`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `tangent_lift:num->K ring->(E->(num->K)->num->K)->
           (E->(num->K)->num->K)->E->(num->K#K)->num->K#K`)) (concl th))) THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR; GROUP_ID; DUAL_VECTOR_OPERATIONS;
                 FREE_MODULE_2_CLOSED; GROUP_MUL_LID] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`k:K ring`; `2`] DUAL_VECTOR_EQ) o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FREE_MODULE_2_CLOSED; RING_MUL; RING_ADD; RING_0];
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]];
    ALL_TAC]) THEN
    (SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
         ==> (rb:E->(num->K)->num->K) g x IN
             group_carrier(FST(free_module k {i | i < 2}))) /\
    (!x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
         ==> (c:E->(num->K)->num->K) g x IN
             group_carrier(FST(free_module k {i | i < 2})))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    (CONJ_TAC THENL
   [EXISTS_TAC `z0:K` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME
     `(v:num->K) IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`)
      o SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `a1:K`)) (concl th))) THEN
    STRIP_TAC THEN EXISTS_TAC `a0:K` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
    (EXISTS_TAC `z1:K` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
     [(ASM_SIMP_TAC[RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th) &&
      can (find_term ((=) `u1:num->K`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
    lhand o snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                  SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
    rand o snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                  SUBST1_TAC] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  RING_ATOMS_TAC THEN REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC);
      (X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(X:(num->K)->num->K) v IN
                group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  ASSUME_TAC THENL [FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `(X:(num->K)->num->K) v IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
    SPEC `(X:(num->K)->num->K) v` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `a1:K`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:K` (X_CHOOSE_THEN `b1:K` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `(v:num->K) IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
    SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `a1:K`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:K` (X_CHOOSE_THEN `a1:K` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_add k (a1:K) b0` THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  ASM_REWRITE_TAC[]) THEN
      (ASM_SIMP_TAC[FREE_MODULE_2_CLOSED]) THEN
      (W(MP_TAC o PART_MATCH (lhand o rand)
         (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
    snd) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                  SUBST1_TAC] THEN
  REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
  RING_ATOMS_TAC THEN REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC)];
    (MAP_EVERY X_GEN_TAC [`g:E`; `v:num->K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
         ==> (rb:E->(num->K)->num->K) g x IN
             group_carrier(FST(free_module k {i | i < 2}))) /\
    (!x. x IN group_carrier(FST(free_module k {i:num | i < 2}))
         ==> (c:E->(num->K)->num->K) g x IN
             group_carrier(FST(free_module k {i | i < 2})))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module k {i:num | i < 2}))
        ==> ?a0 a1. a0 IN ring_carrier k /\ a1 IN ring_carrier k /\
                    (rb:E->(num->K)->num->K) g w =
                    group_mul (FST(free_module k {i | i < 2})) w
                      (SND(free_module k {i | i < 2}) a0 u0) /\
                    (c:E->(num->K)->num->K) g (rb g w) =
                    group_mul (FST(free_module k {i | i < 2}))
                      (SND(free_module k {i | i < 2}) a0 u1)
                      (SND(free_module k {i | i < 2}) a1 u0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:num->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:E) IN N`)
      (MATCH_MP DUAL_VECTOR_IN_FREE_MODULE (CONJ (ASSUME
        `(w:num->K) IN group_carrier(FST(free_module (k:K ring)
           {i:num | i < 2}))`) (ISPEC `FST(free_module (k:K ring)
           {i:num | i < 2})` GROUP_ID)))) o
      SPECL [`g:E`; `dual_vector 2 (w:num->K)
        (group_id(FST(free_module (k:K ring) {i:num | i < 2})))`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `N:E->bool`)) (concl th) &&
        can (find_term ((=) `tangent_lift:num->K ring->(E->(num->K)->num->K)->
             (E->(num->K)->num->K)->E->(num->K#K)->num->K#K`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K#K` MP_TAC) THEN
    SPEC_TAC(`a:K#K`,`a:K#K`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a0:K`; `a1:K`] THEN
    REWRITE_TAC[DUAL_NUMBERS_RING; IN_CROSS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`a0:K`; `a1:K`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `tangent_lift:num->K ring->(E->(num->K)->num->K)->
           (E->(num->K)->num->K)->E->(num->K#K)->num->K#K`)) (concl th))) THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DUAL_VECTOR; GROUP_ID; DUAL_VECTOR_OPERATIONS;
                 FREE_MODULE_2_CLOSED; GROUP_MUL_LID] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (ISPECL [`k:K ring`; `2`] DUAL_VECTOR_EQ) o lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]];
    ALL_TAC]) THEN
    (SUBGOAL_THEN `(X:(num->K)->num->K) v IN
                group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`
  ASSUME_TAC THENL [FREE_MODULE_2_CARRIER_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `(X:(num->K)->num->K) v IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
    SPEC `(X:(num->K)->num->K) v` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `a1:K`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:K` (X_CHOOSE_THEN `b1:K` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME
   `(v:num->K) IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`) o
    SPEC `v:num->K` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `a1:K`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a0:K` (X_CHOOSE_THEN `a1:K` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `a0:K` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_add k (a1:K) b0` THEN ASM_SIMP_TAC[RING_ADD] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FREE_MODULE_2_CLOSED] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
      snd) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                    SUBST1_TAC] THEN
    REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
    RING_ATOMS_TAC THEN REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC])]);;

let STRICT_ORDINARY_CONDITION_TANGENT = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L) c.
        field k /\ residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l)
        ==> (c IN condition_cocycles G 2 k rb pl
                    (strict_ordinary_condition D N psi) <=>
             c IN crossed_homomorphisms G
                    (hom_module k (free_module k {i | i < 2},
                                   free_module k {i | i < 2}))
                    (hom_module_action G (free_module k {i | i < 2}) rb rb) /\
             ?u X. u IN group_carrier(FST(free_module k {i | i < 2})) /\
                   (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
                   X IN group_carrier(FST(hom_module k
                          (free_module k {i | i < 2},
                           free_module k {i | i < 2}))) /\
                   (!g. g IN D
                        ==> (?z. z IN ring_carrier k /\
                                 rb g u =
                                 SND(free_module k {i | i < 2})
                                   (ring_mul k (pl(psi g)) z) u /\
                                 !v. v IN group_carrier(FST(free_module k
                                                             {i | i < 2}))
                                     ==> ?a. a IN ring_carrier k /\
                                             rb g v =
                                             group_mul (FST(free_module k
                                                              {i | i < 2}))
                                               (SND(free_module k
                                                     {i | i < 2}) z v)
                                               (SND(free_module k
                                                     {i | i < 2}) a u)) /\
                            (?y. y IN ring_carrier k /\
                                 group_mul (FST(free_module k {i | i < 2}))
                                   (c g (rb g u))
                                   (group_div (FST(free_module k
                                                    {i | i < 2}))
                                      (rb g (X u)) (X (rb g u))) =
                                 SND(free_module k {i | i < 2})
                                   (ring_mul k (pl(psi g)) y) u /\
                                 !v. v IN group_carrier(FST(free_module k
                                                             {i | i < 2}))
                                     ==> ?a. a IN ring_carrier k /\
                                             group_mul (FST(free_module k
                                                              {i | i < 2}))
                                               (c g (rb g v))
                                               (group_div (FST(free_module k
                                                                {i | i < 2}))
                                                  (rb g (X v)) (X (rb g v))) =
                                             group_mul (FST(free_module k
                                                              {i | i < 2}))
                                               (SND(free_module k
                                                     {i | i < 2}) y v)
                                               (SND(free_module k
                                                     {i | i < 2}) a u))) /\
                   (!g v. g IN N /\
                          v IN group_carrier(FST(free_module k {i | i < 2}))
                          ==> (?a. a IN ring_carrier k /\
                                   rb g v =
                                   group_mul (FST(free_module k {i | i < 2}))
                                     v (SND(free_module k {i | i < 2}) a u)) /\
                              (?a. a IN ring_carrier k /\
                                   group_mul (FST(free_module k {i | i < 2}))
                                     (c g (rb g v))
                                     (group_div (FST(free_module k
                                                      {i | i < 2}))
                                        (rb g (X v)) (X (rb g v))) =
                                   SND(free_module k {i | i < 2}) a u)))`,
  (REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[condition_cocycles; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(c:E->(num->K)->num->K) IN crossed_homomorphisms G
      (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
      (hom_module_action G (free_module k {i | i < 2}) rb rb)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (c:E->(num->K)->num->K) g IN
            group_carrier(FST(hom_module k (free_module k {i:num | i < 2},
                                            free_module k {i | i < 2})))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
        can (find_term ((=) `crossed_homomorphisms:E group->
          ((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)->
          (E->((num->K)->num->K)->(num->K)->num->K)->
          (E->(num->K)->num->K)->bool`)) (concl th) &&
        not(is_neg(concl th)))) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC) THENL
   [(REWRITE_TAC[strict_ordinary_condition] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->K#K` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`k:K ring`; `2`; `w:num->K#K`] DUAL_VECTOR_PARTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u0 = RESTRICTION {i:num | i < 2} (FST o (w:num->K#K))` THEN
  ABBREV_TAC `u1 = RESTRICTION {i:num | i < 2} (SND o (w:num->K#K))` THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS o
    check (fun th -> concl th = `residue_map (l:L ring,k:K ring) pl`)) THEN
  REWRITE_TAC[artinian_local_algebra] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit k ((u0:num->K) 0) \/ ring_unit k (u0 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`dual_numbers_ring(k:K ring)`; `k:K ring`;
                   `FST:K#K->K`] RESIDUE_MAP_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th) &&
      can (find_term ((=) `dual_numbers_ring(k:K ring)`)) (concl th))) THEN
    REWRITE_TAC[dual_vector; RESTRICTION; IN_ELIM_THM; ARITH] THEN
    ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; FREE_MODULE_2_IN_CARRIER;
                 FIELD_UNIT];
    ALL_TAC]) THEN
    (MP_TAC(ISPECL [`k:K ring`; `u0:num->K`; `u1:num->K`]
    HOM_MODULE_FREE_MODULE_2_UNIMODULAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:E group`; `k:K ring`; `rb:E->(num->K)->num->K`;
                 `l:L ring`; `pl:L->K`; `D:E->bool`; `N:E->bool`;
                 `psi:E->L`; `c:E->(num->K)->num->K`; `u0:num->K`;
                 `u1:num->K`; `X:(num->K)->num->K`]
    TANGENT_LIFT_STRICT_ORDINARY_SHAPE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th);
      IN_ELIM_THM])) THEN
    ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC BETA_RULE THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u0:num->K`; `X:(num->K)->num->K`] THEN
  ASM_REWRITE_TAC[]);
    (DISCH_THEN(X_CHOOSE_THEN `u0:num->K` (X_CHOOSE_THEN `X:(num->K)->num->K`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    aconv (concl th) `group_module (k:K ring) (G:E group)
                  (free_module k {i:num | i < 2})
                    (rb:E->(num->K)->num->K)`)) THEN
  MP_TAC(ISPECL [`k:K ring`; `G:E group`;
                 `free_module (k:K ring) {i:num | i < 2}`;
                 `free_module (k:K ring) {i:num | i < 2}`;
                 `rb:E->(num->K)->num->K`; `rb:E->(num->K)->num->K`]
    GROUP_MODULE_HOM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `c' = RESTRICTION (group_carrier G)
          (\g. group_mul (FST(hom_module (k:K ring)
                 (free_module k {i:num | i < 2},free_module k {i | i < 2})))
                 ((c:E->(num->K)->num->K) g)
                 (group_mul (FST(hom_module k
                    (free_module k {i | i < 2},free_module k {i | i < 2})))
                    (hom_module_action (G:E group) (free_module k {i | i < 2})
                       rb rb g X)
                    (group_inv (FST(hom_module k
                       (free_module k {i | i < 2},free_module k {i | i < 2})))
                       (X:(num->K)->num->K))))` THEN
  SUBGOAL_THEN
   `(c':E->(num->K)->num->K) IN crossed_homomorphisms G
      (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
      (hom_module_action G (free_module k {i | i < 2}) rb rb)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `G:E group`;
      `hom_module (k:K ring) (free_module k {i:num | i < 2},
                              free_module k {i | i < 2})`;
      `hom_module_action (G:E group) (free_module (k:K ring) {i:num | i < 2})
         (rb:E->(num->K)->num->K) rb`] SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
    MP_TAC(ISPECL [`k:K ring`; `G:E group`;
      `hom_module (k:K ring) (free_module k {i:num | i < 2},
                              free_module k {i | i < 2})`;
      `hom_module_action (G:E group) (free_module (k:K ring) {i:num | i < 2})
         (rb:E->(num->K)->num->K) rb`]
           PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
      ONCE_REWRITE_RULE[GSYM PAIR]) THEN
    REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    SUBGOAL_THEN `c' = group_mul (FST(product_module (group_carrier G)
        (\g:E. hom_module (k:K ring) (free_module k {i:num | i < 2},
                                      free_module k {i | i < 2}))))
        (c:E->(num->K)->num->K)
        (RESTRICTION (group_carrier G)
          (\g. group_mul (FST(hom_module k
                 (free_module k {i | i < 2},free_module k {i | i < 2})))
                 (hom_module_action G (free_module k {i | i < 2}) rb rb g X)
                 (group_inv (FST(hom_module k
                    (free_module k {i | i < 2},free_module k {i | i < 2})))
                    (X:(num->K)->num->K))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "c'" THEN
      REWRITE_TAC[product_module; PRODUCT_GROUP; FUN_EQ_THM; RESTRICTION] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
    EXISTS_TAC `X:(num->K)->num->K` THEN ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
    (SUBGOAL_THEN
   `!g v. g IN group_carrier G /\
          v IN group_carrier(FST(free_module k {i:num | i < 2}))
          ==> (c':E->(num->K)->num->K) g ((rb:E->(num->K)->num->K) g v) =
              group_mul (FST(free_module k {i | i < 2}))
                ((c:E->(num->K)->num->K) g (rb g v))
                (group_div (FST(free_module k {i | i < 2}))
                   (rb g ((X:(num->K)->num->K) v)) (X (rb g v)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "c'" THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 th))]) THEN
    REWRITE_TAC[HOM_MODULE_INV; hom_module_action] THEN
    ASM_SIMP_TAC[RESTRICTION; group_div] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_module] o check (fun th ->
      aconv (concl th) `group_module (k:K ring) (G:E group)
                  (free_module k {i:num | i < 2})
                    (rb:E->(num->K)->num->K)`)) THEN
    MP_TAC(ISPECL [`G:E group`;
                   `group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`;
                   `rb:E->(num->K)->num->K`; `g:E`; `v:num->K`]
      GROUP_ACTION_LINV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
    (SUBGOAL_THEN
   `strict_ordinary_condition D N (psi:E->L)
      (dual_numbers_ring k,(\x. (pl:L->K) x,ring_0 k),FST)
      (tangent_lift 2 k (rb:E->(num->K)->num->K) c')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TANGENT_LIFT_STRICT_ORDINARY_LINE THEN
    MAP_EVERY EXISTS_TAC [`G:E group`; `l:L ring`; `u0:num->K`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
          can (find_term ((=) `c':E->(num->K)->num->K`)) (concl th) &&
          not(is_forall(concl th)) && not(is_eq(concl th)))) THEN
      REWRITE_TAC[];
      X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `D:E->bool`)) (concl th) &&
          can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g:E`; `v:num->K`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:E) IN N`) (ASSUME
        `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
           {i:num | i < 2}))`)) o SPECL [`g:E`; `v:num->K`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `N:E->bool`)) (concl th) &&
          can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
      SIMP_TAC[];
      X_GEN_TAC `g:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `D:E->bool`)) (concl th) &&
          can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`g:E`; `v:num->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(g:E) IN N`) (ASSUME
        `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
           {i:num | i < 2}))`)) o SPECL [`g:E`; `v:num->K`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `N:E->bool`)) (concl th) &&
          can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
      SIMP_TAC[]];
    ALL_TAC]) THEN
    (MP_TAC(INST_TYPE [`:K#K`,`:A`] (ISPECL
   [`G:E group`; `k:K ring`; `rb:E->(num->K)->num->K`; `l:L ring`;
    `pl:L->K`; `D:E->bool`; `N:E->bool`; `psi:E->L`]
    STRICT_ORDINARY_CONDITION_STRICT)) THEN
  ASM_REWRITE_TAC[lift_condition_strict] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`dual_numbers_ring(k:K ring)`; `(\x. (pl:L->K) x,ring_0 (k:K ring))`;
    `FST:K#K->K`;
    `tangent_lift 2 (k:K ring) (rb:E->(num->K)->num->K) c'`;
    `tangent_lift 2 (k:K ring) (rb:E->(num->K)->num->K) c`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS;
               TANGENT_LIFT_DEFORMATION_LIFT] THEN
  MP_TAC(ISPECL [`G:E group`; `2`; `k:K ring`; `rb:E->(num->K)->num->K`;
                 `c':E->(num->K)->num->K`; `c:E->(num->K)->num->K`]
    STRICTLY_EQUIVALENT_TANGENT_LIFTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `X:(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:E` THEN DISCH_TAC THEN
  EXPAND_TAC "c'" THEN ASM_REWRITE_TAC[RESTRICTION]) THEN
    (SUBGOAL_THEN
   `abelian_group(FST(hom_module (k:K ring)
      (free_module k {i:num | i < 2},free_module k {i | i < 2}))) /\
    hom_module_action (G:E group) (free_module k {i | i < 2})
      (rb:E->(num->K)->num->K) rb g X IN
    group_carrier(FST(hom_module k
      (free_module k {i | i < 2},free_module k {i | i < 2})))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
       [`k:K ring`;
        `FST(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`;
        `SND(hom_module (k:K ring) (free_module k {i:num | i < 2},
                                    free_module k {i | i < 2}))`]
       MODULE_IMP_ABELIAN_GROUP)) THEN
      MATCH_MP_TAC MODULE_HOM_MODULE THEN REWRITE_TAC[MODULE_FREE_MODULE];
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
        can (find_term ((=) `hom_module_action:E group->
          ((num->K)group#(K->(num->K)->num->K))->(E->(num->K)->num->K)->
          (E->(num->K)->num->K)->E->((num->K)->num->K)->(num->K)->num->K`))
          (concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "group_module")) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_INV;
               GROUP_MUL] THEN
  ASM_SMT_TAC[abelian_group])]);;

let STRICT_ORDINARY_CONDITION_TANGENT_LINE = prove
 (`!(G:E group) (k:K ring) rb l (pl:L->K) D N (psi:E->L) u s c.
        field k /\ residue_map (l,k) pl /\
        group_module k G (free_module k {i:num | i < 2}) rb /\
        D SUBSET group_carrier G /\ N SUBSET group_carrier G /\
        (!g. g IN D ==> psi g IN ring_carrier l) /\
        u IN group_carrier(FST(free_module k {i | i < 2})) /\
        (ring_unit k (u 0) \/ ring_unit k (u 1)) /\
        (!g. g IN D
             ==> ?z. z IN ring_carrier k /\
                     rb g u =
                     SND(free_module k {i | i < 2}) (ring_mul k (pl(psi g)) z)
                       u /\
                     !v. v IN group_carrier(FST(free_module k {i | i < 2}))
                         ==> ?a. a IN ring_carrier k /\
                                 rb g v =
                                 group_mul (FST(free_module k {i | i < 2}))
                                   (SND(free_module k {i | i < 2}) z v)
                                   (SND(free_module k {i | i < 2}) a u)) /\
        (!g v. g IN N /\ v IN group_carrier(FST(free_module k {i | i < 2}))
               ==> ?a. a IN ring_carrier k /\
                       rb g v =
                       group_mul (FST(free_module k {i | i < 2})) v
                         (SND(free_module k {i | i < 2}) a u)) /\
        s IN D /\ s IN N /\ ~(pl(psi s) = ring_1 k)
        ==> (c IN condition_cocycles G 2 k rb pl
                    (strict_ordinary_condition D N psi) <=>
             c IN crossed_homomorphisms G
                    (hom_module k (free_module k {i | i < 2},
                                   free_module k {i | i < 2}))
                    (hom_module_action G (free_module k {i | i < 2}) rb rb) /\
             ?X. X IN group_carrier(FST(hom_module k
                          (free_module k {i | i < 2},
                           free_module k {i | i < 2}))) /\
                 (!g. g IN D
                      ==> ?y. y IN ring_carrier k /\
                              group_mul (FST(free_module k {i | i < 2}))
                                (c g (rb g u))
                                (group_div (FST(free_module k {i | i < 2}))
                                   (rb g (X u)) (X (rb g u))) =
                              SND(free_module k {i | i < 2})
                                (ring_mul k (pl(psi g)) y) u /\
                              !v. v IN group_carrier(FST(free_module k
                                                          {i | i < 2}))
                                  ==> ?a. a IN ring_carrier k /\
                                          group_mul (FST(free_module k
                                                           {i | i < 2}))
                                            (c g (rb g v))
                                            (group_div (FST(free_module k
                                                             {i | i < 2}))
                                               (rb g (X v)) (X (rb g v))) =
                                          group_mul (FST(free_module k
                                                           {i | i < 2}))
                                            (SND(free_module k {i | i < 2})
                                               y v)
                                            (SND(free_module k {i | i < 2})
                                               a u)) /\
                 (!g v. g IN N /\
                        v IN group_carrier(FST(free_module k {i | i < 2}))
                        ==> ?a. a IN ring_carrier k /\
                                group_mul (FST(free_module k {i | i < 2}))
                                  (c g (rb g v))
                                  (group_div (FST(free_module k {i | i < 2}))
                                     (rb g (X v)) (X (rb g v))) =
                                SND(free_module k {i | i < 2}) a u))`,
  (REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`G:E group`; `k:K ring`; `rb:E->(num->K)->num->K`; `l:L ring`;
                 `pl:L->K`; `D:E->bool`; `N:E->bool`; `psi:E->L`;
                 `c:E->(num->K)->num->K`]
                   STRICT_ORDINARY_CONDITION_TANGENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC
   `(c:E->(num->K)->num->K) IN crossed_homomorphisms G
      (hom_module k (free_module k {i:num | i < 2},free_module k {i | i < 2}))
      (hom_module_action G (free_module k {i | i < 2}) rb rb)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism k
              (free_module k {i:num | i < 2},free_module k {i | i < 2})
              ((c:E->(num->K)->num->K) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM] o check (fun th ->
        can (find_term ((=) `crossed_homomorphisms:E group->
          ((num->K)->num->K)group#(K->((num->K)->num->K)->(num->K)->num->K)->
          (E->((num->K)->num->K)->(num->K)->num->K)->
          (E->(num->K)->num->K)->bool`)) (concl th) &&
        not(is_neg(concl th)))) THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EQ_TAC) THENL
   [(DISCH_THEN(X_CHOOSE_THEN `w:num->K` (X_CHOOSE_THEN `X:(num->K)->num->K`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `(s:E) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module] o check (fun th ->
    aconv (concl th) `group_module (k:K ring) (G:E group)
                  (free_module k {i:num | i < 2})
                    (rb:E->(num->K)->num->K)`)) THEN
  SUBGOAL_THEN `(pl:L->K)(psi(s:E)) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
    ASM_SMT_TAC[residue_map; ring_epimorphism];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(s:E) IN D`) o SPEC `s:E` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `D:E->bool`)) (concl th) &&
      can (find_term ((=) `u:num->K`)) (concl th) &&
      not(can (find_term ((=) `X:(num->K)->num->K`)) (concl th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o C MP (ASSUME `(s:E) IN D`) o SPEC `s:E` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `D:E->bool`)) (concl th) &&
      can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z':K` STRIP_ASSUME_TAC)
    (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:K ring`; `(rb:E->(num->K)->num->K) s`; `u:num->K`;
                 `w:num->K`; `(pl:L->K)(psi(s:E))`; `z:K`; `z':K`]
    FREE_MODULE_2_LINE_DISTINGUISHED_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `v:num->K` THEN DISCH_TAC THENL
     [FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(s:E) IN N`) (ASSUME
        `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
           {i:num | i < 2}))`)) o SPECL [`s:E`; `v:num->K`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `N:E->bool`)) (concl th) &&
          can (find_term ((=) `u:num->K`)) (concl th) &&
          not(can (find_term ((=) `X:(num->K)->num->K`)) (concl th)))) THEN
      SIMP_TAC[];
      FIRST_ASSUM(MP_TAC o C MP (CONJ (ASSUME `(s:E) IN N`) (ASSUME
        `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
           {i:num | i < 2}))`)) o SPECL [`s:E`; `v:num->K`] o
        check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `N:E->bool`)) (concl th) &&
          can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
      SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `lam:K` STRIP_ASSUME_TAC)]) THEN
    (FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `w:num->K`)) THEN
  EXISTS_TAC `X:(num->K)->num->K` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_unit k (lam:K)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check (fun th ->
    aconv (concl th) `group_module (k:K ring) (G:E group)
                  (free_module k {i:num | i < 2})
                    (rb:E->(num->K)->num->K)`)) THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < 2},free_module k {i | i < 2})
      (X:(num->K)->num->K)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(X:(num->K)->num->K) IN group_carrier(FST(hom_module k
       (free_module k {i:num | i < 2},free_module k {i | i < 2})))` THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < 2}`;
                   `free_module (k:K ring) {i:num | i < 2}`]
                     HOM_MODULE_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o check
    (fun th -> is_comb(concl th) && rand(concl th) = `X:(num->K)->num->K`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o check
    (fun th -> is_comb(concl th) && rand(concl th) = `X:(num->K)->num->K`)) THEN
  SUBGOAL_THEN
   `(!g x. g IN group_carrier G /\
           x IN group_carrier(FST(free_module k {i:num | i < 2}))
           ==> (c:E->(num->K)->num->K) g x IN
               group_carrier(FST(free_module k {i | i < 2}))) /\
    (!g a x. g IN group_carrier G /\ a IN ring_carrier k /\
             x IN group_carrier(FST(free_module k {i:num | i < 2}))
             ==> c g (SND(free_module k {i | i < 2}) a x) =
                 SND(free_module k {i | i < 2}) a (c g x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        C MATCH_MP (ASSUME `(g:E) IN group_carrier G`) o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
        C MATCH_MP (ASSUME `(g:E) IN group_carrier G`) o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "module_homomorphism")) (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC]) THEN
    (CONJ_TAC THENL
   [X_GEN_TAC `g:E` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:E) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(pl:L->K)(psi(g:E)) IN ring_carrier k` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `l:L ring` THEN
      ASM_SMT_TAC[residue_map; ring_epimorphism];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MP (ASSUME `(g:E) IN D`) o SPEC `g:E` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `D:E->bool`)) (concl th) &&
        can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `y:K` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
    ASM_SIMP_TAC[FREE_MODULE_2_CLOSED] THEN DISCH_TAC THEN
    EXISTS_TAC `y:K` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `lam:K`)) (concl th) &&
        can (find_term ((=) `c:E->(num->K)->num->K`)) (concl th))) THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
        lhand o snd) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                      SUBST1_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) (ISPEC `k:K ring` FREE_MODULE_2_EQ) o
        rand o snd) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC; DISCH_THEN
                      SUBST1_TAC] THEN
      REWRITE_TAC[FREE_MODULE_2_OPERATIONS] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV o check (fun th ->
        concl th = `ring_unit (k:K ring) lam`)) THEN
      RING_ATOMS_TAC THEN REPEAT CONJ_TAC THEN FREE_MODULE_2_CARRIER_TAC;
      X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME
        `(v:num->K) IN group_carrier(FST(free_module (k:K ring)
           {i:num | i < 2}))`) o SPEC `v:num->K` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `lam:K`)) (concl th))) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul k (a:K) lam` THEN
      ASM_SIMP_TAC[RING_MUL; MP (REWRITE_RULE[PAIR] (ISPECL
        [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
         `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_MUL_SMUL))
        (ISPECL [`k:K ring`; `{i:num | i < 2}`] MODULE_FREE_MODULE)]];
    ALL_TAC]) THEN
    (MAP_EVERY X_GEN_TAC [`g:E`; `v:num->K`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MP (CONJ (ASSUME `(g:E) IN N`) (ASSUME
    `(v:num->K) IN group_carrier(FST(free_module (k:K ring) {i:num | i < 2}))`))
    o SPECL [`g:E`; `v:num->K`] o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `N:E->bool`)) (concl th) &&
      can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul k (a:K) lam` THEN
  ASM_SIMP_TAC[RING_MUL; MP (REWRITE_RULE[PAIR] (ISPECL
    [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < 2})`;
     `SND(free_module (k:K ring) {i:num | i < 2})`] MODULE_MUL_SMUL))
    (ISPECL [`k:K ring`; `{i:num | i < 2}`] MODULE_FREE_MODULE)]);
    (DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`u:num->K`; `X:(num->K)->num->K`] THEN
  ASM_SIMP_TAC[])]);;
