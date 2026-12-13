(* ========================================================================= *)
(* Algebras of endomorphisms of a module: Burnside's theorem, systems of     *)
(* matrix units, Skolem-Noether, traces of rotations and of cyclic           *)
(* permutations, and the trace identities of the Iwahori Hecke relations.    *)
(*                                                                           *)
(* A module is a pair (vs,e) as in Library/modules.ml (vs the additive       *)
(* group, e the scalar multiplication) over a commutative ring r, its        *)
(* endomorphisms are the functions f with module_homomorphism r ((vs,e),     *)
(* (vs,e)) f, and "End(V)" is the carrier of hom_module r ((vs,e),(vs,e)):   *)
(* the endomorphisms that are EXTENSIONAL on the carrier of vs.              *)
(*                                                                           *)
(*   endomorphism_subalgebra r (vs,e) l                                      *)
(*        l is a unital subalgebra of End(V): a submodule of the hom_module  *)
(*        that contains the identity and is closed under composition (both   *)
(*        restricted to the carrier).                                        *)
(*   endomorphism_commutant r (vs,e) s                                       *)
(*        the elements of End(V) that commute with all members of s.         *)
(*   irreducible_endomorphisms r (vs,e) s                                    *)
(*        V is not 0, and 0 and V are its only submodules stable under all   *)
(*        members of s (s any set of functions).                             *)
(*   endomorphism_matrix_units r (vs,e) d m                                  *)
(*        m p q (p, q in the finite set d) is a system of matrix units: m p  *)
(*        q o m p' q' is m p q' if q = p' and 0 otherwise, and the m p p     *)
(*        sum to the identity (a copy of the matrix algebra over d in the    *)
(*        endomorphisms of V).                                               *)
(*                                                                           *)
(* Results, in the order of the file:                                        *)
(*   ENDOMORPHISM_SUBALGEBRA: the definition in pointwise terms.             *)
(*   SCHUR_LEMMA_ENDOMORPHISMS: over an algebraically closed field an        *)
(*     endomorphism of a finite dimensional space that commutes with an      *)
(*     irreducible set of endomorphisms is a scalar.                         *)
(*   MODULE_ENDOMORPHISM_TAC, MODULE_CARRIER_TAC: tactics for the goals      *)
(*     module_homomorphism r ((vs,e),(vs,e)) (\x. t) and t IN group_carrier  *)
(*     vs, by recursion on t; MODULE_TRACE_LINEAR: the trace is linear and   *)
(*     trace(f o h) = trace(h o f).                                          *)
(*   ENDOMORPHISM_SUBALGEBRA_DENSITY, BURNSIDE_THEOREM_SCALAR_COMMUTANT,     *)
(*   BURNSIDE_THEOREM_ENDOMORPHISMS, BURNSIDE_THEOREM_OPERATORS: Burnside's  *)
(*     theorem: a subalgebra of End(V), V finite dimensional over an         *)
(*     algebraically closed field, under which V is irreducible is all of    *)
(*     End(V) (over any field: if its commutant consists of scalars); and    *)
(*     the form for a set of operators that need not be extensional.         *)
(*   MODULE_TRACE_ROTATION: trace(tw o f o h) = trace(tw o h o f) if f is    *)
(*     carried through tw around a cycle of endomorphisms whose inner        *)
(*     members commute with h.                                               *)
(*   MODULE_TRACE_IWAHORI_HECKE_ROTATION,                                    *)
(*   MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS,                           *)
(*   MODULE_TRACE_IWAHORI_HECKE_COMMUTING,                                   *)
(*   MODULE_TRACE_IWAHORI_HECKE_RELATIONS,                                   *)
(*   MODULE_TRACE_IWAHORI_HECKE_RECURRENCE,                                  *)
(*   MODULE_TRACE_IWAHORI_HECKE_POWERS_INITIAL,                              *)
(*   MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS (and _POWERS_GENERIC),        *)
(*   MODULE_TRACE_IWAHORI_HECKE_POWERS (and _POWERS_GENERIC),                *)
(*   IWAHORI_HECKE_ROOTS_EXCEPTIONAL: for endomorphisms su, om with the      *)
(*     relations of the Iwahori Hecke algebra of GL2 with a central          *)
(*     character,                                                            *)
(*       su^2 = (q - 1) su + q,  om^2 = c0,  su om + om su - (q - 1) om = z, *)
(*     and an endomorphism tw for which x |-> trace(tw o x) is symmetric     *)
(*     on the products of su and om that occur (a tw that commutes with su   *)
(*     and om, or one that rotates n commuting copies of the pair):          *)
(*       (z^2 - c0 (q + 1)^2) trace(tw om) = 0,                              *)
(*       2 trace(tw su om) = z trace tw + (q - 1) trace(tw om),              *)
(*     and the traces of tw (su om)^n as combinations of the n-th powers     *)
(*     of the roots lam1, lam2 of X^2 - z X + q c0. All identities are       *)
(*     cleared of denominators and hold over any commutative ring.           *)
(*   MODULE_TRACE_TWISTED_MATRIX_UNIT,                                       *)
(*   MODULE_TRACE_MATRIX_UNITS_COMBINATION, MODULE_TRACE_TWISTED_CYCLIC,     *)
(*   MODULE_TRACE_COMMUTING_MATRIX_UNITS: for a system of matrix units m     *)
(*     and a tw that carries the units around a cycle of systems commuting   *)
(*     with m:                                                               *)
(*       dim V * trace(tw o f) = trace tw * trace f                          *)
(*     for f in the span of the units (the trace of a twisted cyclic         *)
(*     permutation of tensor factors against an operator on one factor).     *)
(*   ENDOMORPHISM_MATRIX_UNITS_BASIS, ENDOMORPHISM_SUBALGEBRA_MATRIX_UNITS:  *)
(*     End(V) is spanned by the matrix units of a finite basis; over an      *)
(*     algebraically closed field a subalgebra l of End(V) such that V is    *)
(*     irreducible under l and a set commuting with l is spanned by a        *)
(*     system of matrix units (commuting subalgebras that generate End(V)    *)
(*     are full matrix algebras: the tensor decomposition, in coordinates).  *)
(*   ENDOMORPHISM_MATRIX_UNITS_COEFFICIENT,                                  *)
(*   ENDOMORPHISM_MATRIX_UNITS_CONJUGATE,                                    *)
(*   ENDOMORPHISM_SUBALGEBRA_NORMALIZER: Skolem-Noether for a matrix         *)
(*     algebra: two systems of matrix units, each in the span of the         *)
(*     other, are conjugate by an invertible element of the span; an         *)
(*     invertible j that normalizes the span l of a system of units acts     *)
(*     on l as conjugation by an invertible element of l.                    *)
(*   ENDOMORPHISM_MATRIX_UNITS_CONJUGATION,                                  *)
(*   ENDOMORPHISM_MATRIX_UNITS_CORNER,                                       *)
(*   ENDOMORPHISM_MATRIX_UNITS_JOINT_CORNER: conjugates of a system of       *)
(*     units; the corner {w | m p0 p0 w = w} of a system, and the joint      *)
(*     corner of n commuting systems, is irreducible under the maps that     *)
(*     commute with the units.                                               *)
(*   MODULE_TRACE_CYCLIC_MATRIX_UNITS, MODULE_TRACE_CYCLIC_PERMUTATION: for  *)
(*     commuting subalgebras l 0, .., l (n - 1) of End(V), V irreducible     *)
(*     under them and a set s commuting with them, and an invertible j       *)
(*     commuting with s such that conjugation by j maps l i onto l (i + 1)   *)
(*     and j^n is the scalar lam:                                            *)
(*       d^(n - 1) trace(j o f) = c trace f   for all f in l 0,              *)
(*     where c^n = lam and d is the degree of l 0; so d^(n - 1) trace j =    *)
(*     c dim V (the trace of a twisted cyclic permutation of n tensor        *)
(*     factors of dimension d).                                              *)
(*                                                                           *)
(* Method. Burnside's theorem is proved by the density lemma for a scalar    *)
(* commutant (induction over a finite set of vectors), with Schur's lemma    *)
(* from the eigenvector of an endomorphism over an algebraically closed      *)
(* field. The trace identities use only the linearity and the cyclicity      *)
(* of the trace. A factor subalgebra l is a matrix algebra because l         *)
(* restricts onto the endomorphisms of a minimal stable subspace t           *)
(* (Burnside) and an element of l that vanishes on t vanishes everywhere;    *)
(* the standard units of a basis of t are lifted. Two systems of units are   *)
(* conjugated by u = sum_p m'_po o m_bp. For the cyclic permutation, j is    *)
(* a scalar c on the joint corner of the n conjugate systems of units        *)
(* (Schur), and the traces of j o m p q and of m p q are computed by the     *)
(* rotation and by cutting down with the idempotents m i p0 p0.              *)
(*                                                                           *)
(* type_invention_error is switched off around the needs line (library       *)
(* files that invent type variables do not load otherwise when the caller    *)
(* has it on) and put back. The file sets the numeral priority to num after  *)
(* its needs line and restores the caller's interface at the end.            *)
(* ========================================================================= *)

let endomorphism_algebras_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/representations.ml";;
needs "Library/iter_lemmas.ml";;
type_invention_error := endomorphism_algebras_saved_tie;;

let endomorphism_algebras_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Simplification with the assumptions that are not universally quantified   *)
(* and with the labelled assumptions named in the first argument (many of    *)
(* the quantified assumptions below are conditional equations whose left     *)
(* sides are applications of a variable, which are expensive as rewrites).   *)
(* ------------------------------------------------------------------------- *)

let LABEL_SIMP_TAC labs ths (asl,w) =
  let atoms =
    map snd (filter (fun (_,th) -> not(is_forall(concl th))) asl) in
  let labd = map (fun l -> assoc l asl) labs in
  SIMP_TAC (ths @ labd @ atoms) (asl,w);;

(* Label the conjuncts of the antecedent of the goal, in order.              *)

let LABEL_CONJUNCTS_TAC labs =
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t) (zip labs (CONJUNCTS th)));;

(* Use an instance of a labelled assumption of the form                      *)
(* !x1 .. xn. P ==> s = t: prove P from the assumptions and replace s by t   *)
(* in the goal. (ASM_REWRITE_TAC on an instance of an assumption would       *)
(* rewrite the instance to T with the assumption itself.)                    *)

let INST_SUBST_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC];;

(* ------------------------------------------------------------------------- *)
(* Subalgebras of the endomorphism algebra of a module, commutants,          *)
(* irreducible sets of endomorphisms and systems of matrix units.            *)
(* ------------------------------------------------------------------------- *)

let endomorphism_subalgebra = new_definition
 `endomorphism_subalgebra (r:A ring) (vs:B group,e:A->B->B)
                          (l:(B->B)->bool) <=>
        submodule r (hom_module r ((vs,e),(vs,e))) l /\
        RESTRICTION (group_carrier vs) (\x. x) IN l /\
        !f h. f IN l /\ h IN l
              ==> RESTRICTION (group_carrier vs) (\x. f(h x)) IN l`;;

let endomorphism_commutant = new_definition
 `endomorphism_commutant (r:A ring) (vs:B group,e:A->B->B)
                         (s:(B->B)->bool) =
        {f | f IN group_carrier(FST(hom_module r ((vs,e),(vs,e)))) /\
             !h x. h IN s /\ x IN group_carrier vs ==> f(h x) = h(f x)}`;;

let irreducible_endomorphisms = new_definition
 `irreducible_endomorphisms (r:A ring) (vs:B group,e:A->B->B)
                            (s:(B->B)->bool) <=>
        ~trivial_group vs /\
        !t. submodule r (vs,e) t /\ (!f x. f IN s /\ x IN t ==> f x IN t)
            ==> t = {group_id vs} \/ t = group_carrier vs`;;

let endomorphism_matrix_units = new_definition
 `endomorphism_matrix_units (r:A ring) (vs:B group,e:A->B->B)
                            (d:K->bool) (m:K->K->B->B) <=>
        FINITE d /\
        (!p q. p IN d /\ q IN d
               ==> module_homomorphism r ((vs,e),(vs,e)) (m p q)) /\
        (!p q p' q' x.
            p IN d /\ q IN d /\ p' IN d /\ q' IN d /\ x IN group_carrier vs
            ==> m p q (m p' q' x) =
                if q = p' then m p q' x else group_id vs) /\
        (!x. x IN group_carrier vs ==> group_sum vs d (\p. m p p x) = x)`;;

(* ------------------------------------------------------------------------- *)
(* The endomorphism algebra: membership, and equality of its elements.       *)
(* ------------------------------------------------------------------------- *)

let IN_HOM_MODULE_ENDOMORPHISMS = prove
 (`!r vs (e:A->B->B) f.
        module r (vs,e)
        ==> (f IN group_carrier(FST(hom_module r ((vs,e),(vs,e)))) <=>
             f IN EXTENSIONAL (group_carrier vs) /\
             module_homomorphism r ((vs,e),(vs,e)) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`;
                 `(vs:B group,e:A->B->B)`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

let ENDOMORPHISM_EQ = prove
 (`!vs (f:B->B) h.
        f IN EXTENSIONAL (group_carrier vs) /\
        h IN EXTENSIONAL (group_carrier vs) /\
        (!x. x IN group_carrier vs ==> f x = h x)
        ==> f = h`,
  REWRITE_TAC[EXTENSIONAL_EQ]);;

let MODULE_ENDOMORPHISM_RESTRICTION = prove
 (`!r vs (e:A->B->B) f.
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) f
        ==> module_homomorphism r ((vs,e),(vs,e))
              (RESTRICTION (group_carrier vs) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
  EXISTS_TAC `f:B->B` THEN ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Subalgebras in terms of the pointwise operations.                         *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_SUBALGEBRA = prove
 (`!r vs (e:A->B->B) l.
        module r (vs,e)
        ==> (endomorphism_subalgebra r (vs,e) l <=>
             (!f. f IN l
                  ==> f IN EXTENSIONAL (group_carrier vs) /\
                      module_homomorphism r ((vs,e),(vs,e)) f) /\
             RESTRICTION (group_carrier vs) (\x. group_id vs) IN l /\
             RESTRICTION (group_carrier vs) (\x. x) IN l /\
             (!f. f IN l
                  ==> RESTRICTION (group_carrier vs)
                        (\x. group_inv vs (f x)) IN l) /\
             (!f h. f IN l /\ h IN l
                    ==> RESTRICTION (group_carrier vs)
                          (\x. group_mul vs (f x) (h x)) IN l) /\
             (!c f. c IN ring_carrier r /\ f IN l
                    ==> RESTRICTION (group_carrier vs)
                          (\x. e c (f x)) IN l) /\
             (!f h. f IN l /\ h IN l
                    ==> RESTRICTION (group_carrier vs)
                          (\x. f(h x)) IN l))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[endomorphism_subalgebra; SUBMODULE_GEN; subgroup_of] THEN
  MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`;
                 `(vs:B group,e:A->B->B)`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HOM_MODULE_ID; HOM_MODULE_INV; FST; SND] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sums and the pointwise operations on endomorphisms.                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_CLOSURE = prove
 (`!r vs (e:A->B->B).
        module r (vs,e)
        ==> module_homomorphism r ((vs,e),(vs,e)) (\x. group_id vs) /\
            module_homomorphism r ((vs,e),(vs,e)) (\x. x) /\
            (!f. module_homomorphism r ((vs,e),(vs,e)) f
                 ==> module_homomorphism r ((vs,e),(vs,e))
                       (\x. group_inv vs (f x))) /\
            (!f h. module_homomorphism r ((vs,e),(vs,e)) f /\
                   module_homomorphism r ((vs,e),(vs,e)) h
                   ==> module_homomorphism r ((vs,e),(vs,e))
                         (\x. group_mul vs (f x) (h x))) /\
            (!c f. c IN ring_carrier r /\
                   module_homomorphism r ((vs,e),(vs,e)) f
                   ==> module_homomorphism r ((vs,e),(vs,e))
                         (\x. e c (f x))) /\
            (!f h. module_homomorphism r ((vs,e),(vs,e)) f /\
                   module_homomorphism r ((vs,e),(vs,e)) h
                   ==> module_homomorphism r ((vs,e),(vs,e))
                         (\x. f(h x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`;
                   `(vs:B group,e:A->B->B)`] MODULE_HOMOMORPHISM_ZERO) THEN
    ASM_REWRITE_TAC[FST];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs)
                  (\x. group_inv vs ((f:B->B) x))` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `f:B->B`;
                   `f:B->B`] MODULE_ENDOMORPHISM_OPERATIONS) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs)
                  (\x. group_mul vs ((f:B->B) x) (h x))` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `f:B->B`;
                   `h:B->B`] MODULE_ENDOMORPHISM_OPERATIONS) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(vs:B group,e:A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `(vs:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[]]);;

let ENDOMORPHISM_SUBALGEBRA_HOM_MODULE = prove
 (`!r vs (e:A->B->B).
        module r (vs,e)
        ==> endomorphism_subalgebra r (vs,e)
              (group_carrier(FST(hom_module r ((vs,e),(vs,e)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ENDOMORPHISM_SUBALGEBRA; IN_HOM_MODULE_ENDOMORPHISMS] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_ENDOMORPHISM_RESTRICTION THEN
  ASM_SIMP_TAC[MODULE_ENDOMORPHISM_CLOSURE]);;

let ENDOMORPHISM_SUBALGEBRA_GROUP_SUM =
  let lemma = prove
   (`!G (f:K->A) i k.
        abelian_group G /\ FINITE k /\ ~(i IN k) /\ f i IN group_carrier G
        ==> group_sum G (i INSERT k) f =
            group_mul G (f i) (group_sum G k f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `i:K`; `k:K->bool`; `f:K->A`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT]) in
  prove
 (`!r vs (e:A->B->B) l (f:K->B->B) t.
        module r (vs,e) /\ endomorphism_subalgebra r (vs,e) l /\
        FINITE t /\ (!i. i IN t ==> f i IN l)
        ==> RESTRICTION (group_carrier vs)
              (\x. group_sum vs t (\i. f i x)) IN l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ENDOMORPHISM_SUBALGEBRA] THEN STRIP_TAC THEN
  SPEC_TAC(`t:K->bool`,`t:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `t:K->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier vs)
      (\x. group_sum vs (i INSERT t) (\j. (f:K->B->B) j x)) =
    RESTRICTION (group_carrier vs)
      (\x. group_mul vs (f i x)
             (RESTRICTION (group_carrier vs)
                (\x. group_sum vs t (\j. f j x)) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:B` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL [`vs:B group`; `\j:K. (f:K->B->B) j x`; `i:K`;
                   `t:K->bool`] lemma) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
      ASM_SMT_TAC[MODULE_ENDOMORPHISM_GROUP_FACTS]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Schur's lemma for an irreducible set of endomorphisms of a finite         *)
(* dimensional space over an algebraically closed field: an endomorphism     *)
(* that commutes with the set is a scalar.                                   *)
(* ------------------------------------------------------------------------- *)

let SCHUR_LEMMA_ENDOMORPHISMS = prove
 (`!k vs (e:A->B->B) s h.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\
        irreducible_endomorphisms k (vs,e) s /\
        (!f. f IN s ==> module_homomorphism k ((vs,e),(vs,e)) f) /\
        module_homomorphism k ((vs,e),(vs,e)) h /\
        (!f x. f IN s /\ x IN group_carrier vs ==> h(f x) = f(h x))
        ==> ?c. c IN ring_carrier k /\
                !x. x IN group_carrier vs ==> h x = e c x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[irreducible_endomorphisms] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(vs:B group,e:A->B->B)`; `h:B->B`]
    MODULE_ENDOMORPHISM_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `{x | x IN group_carrier vs /\ (h:B->B) x = e (c:A) x}`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `(vs:B group,e:A->B->B)`; `(vs:B group,e:A->B->B)`;
        `h:B->B`; `(e:A->B->B) c`] SUBMODULE_EQUALIZER) THEN
      ASM_SIMP_TAC[FST; MODULE_HOMOMORPHISM_SCALAR];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `module_homomorphism (k:A ring)
          ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
        MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      DISCH_THEN(MP_TAC o SPEC `v:B`) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Two tactics. MODULE_ENDOMORPHISM_TAC proves a goal                        *)
(*   module_homomorphism r ((vs,e),(vs,e)) (\x. t)                           *)
(* by recursion on t (the identity, zero, inverses, sums of two terms,       *)
(* finite sums, scalar multiples and applications of endomorphisms), the     *)
(* leaves being assumptions or simple consequences of them.                  *)
(* MODULE_CARRIER_TAC proves t IN group_carrier vs in the same way. (The     *)
(* simplifier with MODULE_ENDOMORPHISM_CLOSURE proves such side conditions   *)
(* to a bounded depth only, and its matching fails on scalar multiples of    *)
(* composite terms.)                                                         *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_TAC =
  let pth_zero = prove
   (`!r vs (e:A->B->B).
        module r (vs,e)
        ==> module_homomorphism r ((vs,e),(vs,e)) (\x. group_id vs)`,
    SIMP_TAC[MODULE_ENDOMORPHISM_CLOSURE])
  and pth_id = prove
   (`!r vs (e:A->B->B).
        module r (vs,e)
        ==> module_homomorphism r ((vs,e),(vs,e)) (\x. x)`,
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID])
  and pth_inv = prove
   (`!r vs (e:A->B->B) f.
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) f
        ==> module_homomorphism r ((vs,e),(vs,e))
              (\x. group_inv vs (f x))`,
    MESON_TAC[MODULE_ENDOMORPHISM_CLOSURE])
  and pth_mul = prove
   (`!r vs (e:A->B->B) f h.
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) f /\
        module_homomorphism r ((vs,e),(vs,e)) h
        ==> module_homomorphism r ((vs,e),(vs,e))
              (\x. group_mul vs (f x) (h x))`,
    MESON_TAC[MODULE_ENDOMORPHISM_CLOSURE])
  and pth_smul = prove
   (`!r vs (e:A->B->B) c f.
        module r (vs,e) /\ c IN ring_carrier r /\
        module_homomorphism r ((vs,e),(vs,e)) f
        ==> module_homomorphism r ((vs,e),(vs,e)) (\x. e c (f x))`,
    MESON_TAC[MODULE_ENDOMORPHISM_CLOSURE])
  and pth_comp = prove
   (`!r vs (e:A->B->B) f h.
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) f /\
        module_homomorphism r ((vs,e),(vs,e)) h
        ==> module_homomorphism r ((vs,e),(vs,e)) (\x. f(h x))`,
    MESON_TAC[MODULE_ENDOMORPHISM_CLOSURE])
  and pth_sum = prove
   (`!r vs (e:A->B->B) (f:K->B->B) k.
        module r (vs,e) /\ FINITE k /\
        (!i. i IN k ==> module_homomorphism r ((vs,e),(vs,e)) (f i))
        ==> module_homomorphism r ((vs,e),(vs,e))
              (\x. group_sum vs k (\i. f i x))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_POINTWISE_SUM THEN
    ASM_REWRITE_TAC[]) in
  let leaf = FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_SIMP_TAC[] THEN NO_TAC) in
  let rec tac (asl,w) =
    let _,args = strip_comb w in
    let r = el 0 args and tm = el 2 args in
    let vs,e = dest_pair(fst(dest_pair(el 1 args))) in
    let side = REPEAT CONJ_TAC THEN (leaf ORELSE tac) in
    let app th tms = MATCH_MP_TAC(BETA_RULE(ISPECL tms th)) THEN side in
    (leaf ORELSE
     (fun gl -> (if not(is_abs tm) then NO_TAC else
      let x,bod = dest_abs tm in
      if bod = x then app pth_id [r; vs; e] else
      let hop,bargs = strip_comb bod in
      if is_const hop && fst(dest_const hop) = "group_id" && length bargs = 1
      then app pth_zero [r; vs; e]
      else if is_const hop && fst(dest_const hop) = "group_inv" &&
              length bargs = 2
      then app pth_inv [r; vs; e; mk_abs(x,el 1 bargs)]
      else if is_const hop && fst(dest_const hop) = "group_mul" &&
              length bargs = 2 + 1
      then app pth_mul [r; vs; e; mk_abs(x,el 1 bargs); mk_abs(x,el 2 bargs)]
      else if is_const hop && fst(dest_const hop) = "group_sum" &&
              length bargs = 3 && is_abs(el 2 bargs)
      then
        let i,c = dest_abs(el 2 bargs) in
        MATCH_MP_TAC(BETA_RULE(ISPECL
          [r; vs; e; mk_abs(i,mk_abs(x,c)); el 1 bargs] pth_sum)) THEN
        REPEAT CONJ_TAC THENL
         [leaf; leaf; GEN_TAC THEN DISCH_TAC THEN (leaf ORELSE tac)]
      else if hop = e && length bargs = 2
      then app pth_smul [r; vs; e; el 0 bargs; mk_abs(x,el 1 bargs)]
      else if is_comb bod && not(free_in x (rator bod)) then
        if rand bod = x then CONV_TAC(RAND_CONV ETA_CONV) THEN tac
        else app pth_comp [r; vs; e; rator bod; mk_abs(x,rand bod)]
      else NO_TAC) gl)) (asl,w) in
  tac;;

let MODULE_CARRIER_TAC =
  let pth_smul = prove
   (`!r vs (e:A->B->B) c x.
        module r (vs,e) /\ c IN ring_carrier r /\ x IN group_carrier vs
        ==> e c x IN group_carrier vs`,
    MESON_TAC[MODULE_SMUL])
  and pth_app = prove
   (`!r vs (e:A->B->B) f x.
        module_homomorphism r ((vs,e),(vs,e)) f /\ x IN group_carrier vs
        ==> f x IN group_carrier vs`,
    MESON_TAC[MODULE_ENDOMORPHISM_GROUP_FACTS]) in
  let leaf = FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_SIMP_TAC[] THEN NO_TAC) in
  let is_module vs th =
    let c = concl th in
    is_comb c && is_comb(rator c) && is_const(rator(rator c)) &&
    fst(dest_const(rator(rator c))) = "module" &&
    is_pair(rand c) && fst(dest_pair(rand c)) = vs in
  let rec tac (asl,w) =
    let tm = lhand w and vs = rand(rand w) in
    let hop,args = strip_comb tm in
    let cname = if is_const hop then fst(dest_const hop) else "" in
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (fun gl -> (if cname = "group_id" then MATCH_ACCEPT_TAC GROUP_ID
      else if cname = "group_sum" then MATCH_ACCEPT_TAC GROUP_SUM
      else if cname = "group_inv" && length args = 2 then
        MATCH_MP_TAC GROUP_INV THEN tac
      else if cname = "group_mul" && length args = 3 then
        MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN tac
      else if is_comb tm then
        let modth = find (is_module vs) (map snd asl) in
        let r = rand(rator(concl modth))
        and e = snd(dest_pair(rand(concl modth))) in
        if is_comb(rator tm) && rator(rator tm) = e then
          MATCH_MP_TAC
           (ISPECL [r; vs; e; rand(rator tm); rand tm] pth_smul) THEN
          REPEAT CONJ_TAC THENL [ACCEPT_TAC modth; leaf; tac]
        else
          MATCH_MP_TAC(ISPECL [r; vs; e; rator tm; rand tm] pth_app) THEN
          CONJ_TAC THENL [MODULE_ENDOMORPHISM_TAC; tac]
      else NO_TAC) gl) ORELSE
     leaf) (asl,w) in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The trace of an endomorphism of a module with a finite basis: it lies in  *)
(* the ring, is additive and homogeneous, and trace(f o h) = trace(h o f)    *)
(* (the library's theorems in the form used below).                          *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_LINEAR = prove
 (`!r vs (e:A->B->B) b.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b
        ==> (!f. module_homomorphism r ((vs,e),(vs,e)) f
                 ==> module_trace r (vs,e) f IN ring_carrier r) /\
            (!f h. module_homomorphism r ((vs,e),(vs,e)) f /\
                   module_homomorphism r ((vs,e),(vs,e)) h
                   ==> module_trace r (vs,e)
                         (\x. group_mul vs (f x) (h x)) =
                       ring_add r (module_trace r (vs,e) f)
                                  (module_trace r (vs,e) h)) /\
            (!c f. c IN ring_carrier r /\
                   module_homomorphism r ((vs,e),(vs,e)) f
                   ==> module_trace r (vs,e) (\x. e c (f x)) =
                       ring_mul r c (module_trace r (vs,e) f)) /\
            (!f h. module_homomorphism r ((vs,e),(vs,e)) f /\
                   module_homomorphism r ((vs,e),(vs,e)) h
                   ==> module_trace r (vs,e) (\x. f(h x)) =
                       module_trace r (vs,e) (\x. h(f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `b:B->bool` THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `f:B->B`;
                   `h:B->B`; `b:B->bool`] MODULE_TRACE_ADD) THEN
    ASM_REWRITE_TAC[FST];
    MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `f:B->B`;
                   `c:A`; `b:B->bool`] MODULE_TRACE_SMUL) THEN
    ASM_REWRITE_TAC[SND];
    MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `f:B->B`;
                   `h:B->B`; `b:B->bool`] MODULE_TRACE_COMPOSE_SYM) THEN
    ASM_REWRITE_TAC[o_DEF]]);;

(* An instance of one of the labelled trace rules "ta" (sum), "tm" (scalar   *)
(* multiple), "ty" (cyclicity) of MODULE_TRACE_LINEAR, used from left to     *)
(* right in the goal.                                                        *)

let TRACE_INST_TAC lab tms =
  USE_THEN lab (MP_TAC o SPECL tms) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MODULE_ENDOMORPHISM_TAC ORELSE ASM_REWRITE_TAC[]);
    DISCH_THEN SUBST1_TAC];;

(* ------------------------------------------------------------------------- *)
(* Burnside's theorem for algebras of endomorphisms. The elements of a       *)
(* subalgebra l that vanish on a set u form a left ideal, and its orbit of a *)
(* vector is a submodule stable under l. If l is irreducible and its         *)
(* commutant consists of scalars, then for every finite set u and every      *)
(* vector x outside the span of u some element of l vanishes on u and not at *)
(* x (the density lemma, by induction on u). Hence l contains all            *)
(* endomorphisms of a space with a finite basis.                             *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_ANNIHILATOR_ORBIT = prove
 (`!r vs (e:A->B->B) l u x.
        module r (vs,e) /\ endomorphism_subalgebra r (vs,e) l /\
        u SUBSET group_carrier vs /\ x IN group_carrier vs
        ==> submodule r (vs,e)
              {y | ?f. f IN l /\ (!w. w IN u ==> f w = group_id vs) /\
                       y = f x} /\
            (!h y. h IN l /\
                   y IN {y | ?f. f IN l /\
                                 (!w. w IN u ==> f w = group_id vs) /\
                                 y = f x}
                   ==> h y IN {y | ?f. f IN l /\
                                       (!w. w IN u ==> f w = group_id vs) /\
                                       y = f x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l
             ==> (!y. y IN group_carrier vs ==> f y IN group_carrier vs) /\
                 f(group_id vs) = group_id vs`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring)
        ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:B. w IN u ==> w IN group_carrier vs` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      EXISTS_TAC `RESTRICTION (group_carrier vs) (\x:B. group_id vs)` THEN
      ASM_SIMP_TAC[RESTRICTION];
      X_GEN_TAC `y:B` THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `RESTRICTION (group_carrier vs)
                    (\x. group_inv vs ((f:B->B) x))` THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_INV_ID];
      MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `f1:B->B` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `f2:B->B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `RESTRICTION (group_carrier vs)
                    (\x. group_mul vs ((f1:B->B) x) (f2 x))` THEN
      ASM_SIMP_TAC[RESTRICTION; GROUP_MUL_LID; GROUP_ID];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `RESTRICTION (group_carrier vs)
                    (\x. (e:A->B->B) a ((f:B->B) x))` THEN
      MODULE_ASM_SIMP_TAC[RESTRICTION]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:B->B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs)
                  (\x. (h:B->B) ((f:B->B) x))` THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let IRREDUCIBLE_ENDOMORPHISMS_TRANSITIVE = prove
 (`!r vs (e:A->B->B) l x y.
        module r (vs,e) /\ endomorphism_subalgebra r (vs,e) l /\
        irreducible_endomorphisms r (vs,e) l /\
        x IN group_carrier vs /\ ~(x = group_id vs) /\ y IN group_carrier vs
        ==> ?f. f IN l /\ f x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
                 `{}:B->bool`; `x:B`] ENDOMORPHISM_ANNIHILATOR_ORBIT) THEN
  ASM_REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `{y:B | ?f. f IN l /\ y = f(x:B)}` o
    CONJUNCT2 o GEN_REWRITE_RULE I [irreducible_endomorphisms]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs) (\x:B. x)` THEN
    MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`;
                   `l:(B->B)->bool`] ENDOMORPHISM_SUBALGEBRA) THEN
    ASM_SIMP_TAC[RESTRICTION];
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

let ENDOMORPHISM_SUBALGEBRA_DENSITY = prove
 (`!r vs (e:A->B->B) l.
        module r (vs,e) /\ endomorphism_subalgebra r (vs,e) l /\
        irreducible_endomorphisms r (vs,e) l /\
        (!h. module_homomorphism r ((vs,e),(vs,e)) h /\
             (!f x. f IN l /\ x IN group_carrier vs ==> h(f x) = f(h x))
             ==> ?c. c IN ring_carrier r /\
                     !x. x IN group_carrier vs ==> h x = e c x)
        ==> !u. FINITE u
                ==> u SUBSET group_carrier vs
                    ==> !x. x IN group_carrier vs /\
                            ~(x IN module_span r (vs,e) u)
                            ==> ?f. f IN l /\
                                    (!y. y IN u ==> f y = group_id vs) /\
                                    ~(f x = group_id vs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sc" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l
             ==> (!y. y IN group_carrier vs ==> f y IN group_carrier vs) /\
                 f(group_id vs) = group_id vs /\
                 (!y. y IN group_carrier vs
                      ==> f(group_inv vs y) = group_inv vs (f y)) /\
                 (!y y'. y IN group_carrier vs /\ y' IN group_carrier vs
                         ==> f(group_mul vs y y') =
                             group_mul vs (f y) (f y')) /\
                 (!a y. a IN ring_carrier r /\ y IN group_carrier vs
                        ==> f((e:A->B->B) a y) = e a (f y))`
  (LABEL_TAC "fa") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring)
        ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
    MP_TAC THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs) (\x:B. x)` THEN
    LABEL_SIMP_TAC ["cl"] [NOT_IN_EMPTY; RESTRICTION] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((x:B) IN module_span r (vs,e:A->B->B) {})` THEN
    ASM_SIMP_TAC[MODULE_SPAN_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:B`; `u:B->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ih") THEN
  SUBGOAL_THEN `!w:B. w IN u ==> w IN group_carrier vs`
  (LABEL_TAC "ws") THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((x:B) IN module_span r (vs,e:A->B->B) u)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `u:B->bool`;
                   `(z:B) INSERT u`] MODULE_SPAN_MONO) THEN
    ANTS_TAC THENL [SET_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `(z:B) IN module_span r (vs,e:A->B->B) u` THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "k1") ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[FORALL_IN_INSERT] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
      `f:B->B`; `\x:B. group_id (vs:B group)`; `u:B->bool`]
     MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    LABEL_SIMP_TAC ["cl"; "k1"] [MODULE_ENDOMORPHISM_CLOSURE] THEN
    DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `z:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:B->B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "sup" o REWRITE_RULE
   [NOT_EXISTS_THM;
    TAUT `~(a /\ (b /\ c) /\ ~d) <=> a /\ b /\ c ==> d`]) THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier vs
          ==> ?f. f IN l /\ (!w. w IN u ==> f w = group_id vs) /\ y = f(z:B)`
  (LABEL_TAC "orb") THENL
   [MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
                   `u:B->bool`; `z:B`] ENDOMORPHISM_ANNIHILATOR_ORBIT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `irreducible_endomorphisms r (vs,e:A->B->B) l` THEN
    REWRITE_TAC[irreducible_endomorphisms] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{y:B | ?f. f IN l /\ (!w. w IN u ==> f w = group_id vs) /\
                 y = f(z:B)}` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN(MP_TAC o SPEC `(f0:B->B) z`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `f0:B->B` THEN ASM_REWRITE_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ph = \y:B. (@f:B->B. f IN l /\ (!w. w IN u ==> f w = group_id vs) /\
                         y = f(z:B)) (x:B)` THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l /\ (!w. w IN u ==> f w = group_id vs)
             ==> (ph:B->B) (f(z:B)) = f(x:B)`
  (LABEL_TAC "phv") THENL
   [X_GEN_TAC `f:B->B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "k1")) THEN
    EXPAND_TAC "ph" THEN REWRITE_TAC[] THEN
    ABBREV_TAC
     `f' = @f':B->B. f' IN l /\ (!w. w IN u ==> f' w = group_id vs) /\
                     (f:B->B)(z:B) = f' z` THEN
    SUBGOAL_THEN
     `(f':B->B) IN l /\ (!w. w IN u ==> f' w = group_id vs) /\
      f'(z:B) = (f:B->B) z`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "k2") ASSUME_TAC)) THENL
     [MATCH_MP_TAC(MESON[]
       `a /\ b /\ (c:B) = d ==> a /\ b /\ d = c`) THEN
      EXPAND_TAC "f'" THEN CONV_TAC SELECT_CONV THEN
      EXISTS_TAC `f:B->B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier vs)
        (\x. group_mul vs ((f':B->B) x)
               (RESTRICTION (group_carrier vs)
                  (\x. group_inv vs ((f:B->B) x)) x)) IN l`
    ASSUME_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
    REMOVE_THEN "sup" (MP_TAC o SPEC
     `RESTRICTION (group_carrier vs)
        (\x. group_mul vs ((f':B->B) x)
               (RESTRICTION (group_carrier vs)
                  (\x. group_inv vs ((f:B->B) x)) x))`) THEN
    LABEL_SIMP_TAC ["fa"; "ws"; "k1"; "k2"]
     [RESTRICTION; GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID;
      GROUP_MUL_RINV] THEN
    LABEL_SIMP_TAC ["fa"] [GSYM group_div; GROUP_DIV_EQ_ID];
    ALL_TAC] THEN
  REMOVE_THEN "sup" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism (r:A ring)
      ((vs:B group,e:A->B->B),(vs,e)) (ph:B->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "orb" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "phv" (MP_TAC o SPEC `f:B->B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      LABEL_SIMP_TAC ["fa"] [];
      MAP_EVERY X_GEN_TAC [`y1:B`; `y2:B`] THEN STRIP_TAC THEN
      USE_THEN "orb" (MP_TAC o SPEC `y1:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f1:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "k1") ASSUME_TAC))) THEN
      USE_THEN "orb" (MP_TAC o SPEC `y2:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f2:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "k2") ASSUME_TAC))) THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier vs)
          (\x. group_mul vs ((f1:B->B) x) (f2 x)) IN l`
      ASSUME_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
      REMOVE_THEN "phv" (fun th ->
        MAP_EVERY (fun t -> MP_TAC(SPEC t th))
         [`f1:B->B`; `f2:B->B`;
          `RESTRICTION (group_carrier vs)
             (\x. group_mul vs ((f1:B->B) x) (f2 x))`]) THEN
      LABEL_SIMP_TAC ["ws"; "k1"; "k2"]
       [RESTRICTION; GROUP_MUL_LID; GROUP_ID] THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
      USE_THEN "orb" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "k1") ASSUME_TAC))) THEN
      SUBGOAL_THEN
       `RESTRICTION (group_carrier vs)
          (\x. (e:A->B->B) a ((f:B->B) x)) IN l`
      ASSUME_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
      REMOVE_THEN "phv" (fun th ->
        MAP_EVERY (fun t -> MP_TAC(SPEC t th))
         [`f:B->B`;
          `RESTRICTION (group_carrier vs)
             (\x. (e:A->B->B) a ((f:B->B) x))`]) THEN
      FIRST_ASSUM(fun th -> LABEL_SIMP_TAC ["ws"; "k1"]
       [RESTRICTION; MATCH_MP MODULE_SMUL_ID th]) THEN
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. c IN ring_carrier r /\
        !y:B. y IN group_carrier vs ==> (ph:B->B) y = (e:A->B->B) c y`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "sc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`h:B->B`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "orb" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "k1") ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier vs) (\x. (h:B->B) ((f:B->B) x)) IN l`
    ASSUME_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
    REMOVE_THEN "phv" (fun th ->
      MAP_EVERY (fun t -> MP_TAC(SPEC t th))
       [`f:B->B`;
        `RESTRICTION (group_carrier vs) (\x. (h:B->B) ((f:B->B) x))`]) THEN
    LABEL_SIMP_TAC ["fa"; "ws"; "k1"] [RESTRICTION] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->B->B) c z IN group_carrier vs` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul vs (group_inv vs ((e:A->B->B) c z)) (x:B) IN
    module_span r (vs,e) u`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC
     `group_mul vs (group_inv vs ((e:A->B->B) c z)) (x:B)`) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:B->B` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:B->B) x = (e:A->B->B) c (f(z:B))` ASSUME_TAC THENL
     [REMOVE_THEN "phv" (MP_TAC o SPEC `f:B->B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN LABEL_SIMP_TAC ["fa"] [];
      ALL_TAC] THEN
    USE_THEN "fa" (MP_TAC o SPEC `f:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(f:B->B) z IN group_carrier vs` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC `~((x:B) IN module_span r (vs,e:A->B->B) (z INSERT u))` THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`c:A`; `group_mul vs (group_inv vs ((e:A->B->B) c z)) (x:B)`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN GROUP_TAC);;

let BURNSIDE_THEOREM_SCALAR_COMMUTANT = prove
 (`!k vs (e:A->B->B) l.
        field k /\ module k (vs,e) /\ finitely_generated_module k (vs,e) /\
        endomorphism_subalgebra k (vs,e) l /\
        irreducible_endomorphisms k (vs,e) l /\
        (!h. module_homomorphism k ((vs,e),(vs,e)) h /\
             (!f x. f IN l /\ x IN group_carrier vs ==> h(f x) = f(h x))
             ==> ?c. c IN ring_carrier k /\
                     !x. x IN group_carrier vs ==> h x = e c x)
        ==> l = group_carrier(FST(hom_module k ((vs,e),(vs,e))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sc" o check (is_forall o concl)) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[IN_HOM_MODULE_ENDOMORPHISMS] THEN
    LABEL_SIMP_TAC ["cl"] [];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `h:B->B` THEN
  ASM_SIMP_TAC[IN_HOM_MODULE_ENDOMORPHISMS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l
             ==> (!y. y IN group_carrier vs ==> f y IN group_carrier vs) /\
                 f(group_id vs) = group_id vs`
  (LABEL_TAC "fa") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism (k:A ring)
        ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
    MP_TAC THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN b
          ==> ?f. f IN l /\ f z = (h:B->B) z /\
                  !y. y IN b /\ ~(y = z) ==> f y = group_id vs`
  MP_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN group_carrier vs` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
      ENDOMORPHISM_SUBALGEBRA_DENSITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "sc" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `b DELETE (z:B)`) THEN
    ASM_REWRITE_TAC[FINITE_DELETE] THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:B`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `vs:B group`; `e:A->B->B`; `z:B`; `b DELETE (z:B)`;
        `ring_1 k:A`; `group_inv vs (z:B)`]
       MODULE_INDEPENDENT_INSERT_IMP) THEN
      ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; RING_1; FIELD_NONTRIVIAL] THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN `(z:B) INSERT (b DELETE z) = b`
         (fun th -> ASM_REWRITE_TAC[th]) THEN ASM SET_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`]
          MODULE_SPAN_CLOSED) THEN
        ASM_SIMP_TAC[];
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP MODULE_1_SMUL th; GROUP_MUL_RINV])];
      ALL_TAC] THEN
    REWRITE_TAC[IN_DELETE] THEN
    DISCH_THEN(X_CHOOSE_THEN `f1:B->B` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "k1") ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
                   `(f1:B->B) z`; `(h:B->B) z`]
      IRREDUCIBLE_ENDOMORPHISMS_TRANSITIVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN LABEL_SIMP_TAC ["fa"] [] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS o
        check (fun th -> rand(concl th) = `h:B->B`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f2:B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier vs) (\x. (f2:B->B) ((f1:B->B) x))` THEN
    CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(y:B) IN group_carrier vs` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    LABEL_SIMP_TAC ["k1"; "fa"] [];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gz:B->B->B` (LABEL_TAC "gz")) THEN
  SUBGOAL_THEN
   `(h:B->B) =
    RESTRICTION (group_carrier vs)
      (\x. group_sum vs b (\z. (gz:B->B->B) z x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ENDOMORPHISM_EQ THEN EXISTS_TAC `vs:B group` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    SIMP_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
      `h:B->B`; `\x. group_sum vs b (\z. (gz:B->B->B) z x)`; `b:B->bool`]
     MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_POINTWISE_SUM THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      USE_THEN "gz" (MP_TAC o SPEC `z:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN LABEL_SIMP_TAC ["cl"] [];
      X_GEN_TAC `y:B` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       `group_sum vs b
          (\z:B. if z = y then (h:B->B) y else group_id vs)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "gz" (MP_TAC o SPEC `z:B`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN COND_CASES_TAC THENL
         [ASM_SMT_TAC[]; ASM_SIMP_TAC[]];
        MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS o
          check (fun th -> rand(concl th) = `h:B->B`)) THEN
        ASM_SIMP_TAC[]]];
    MATCH_MP_TAC ENDOMORPHISM_SUBALGEBRA_GROUP_SUM THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `e:A->B->B`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    USE_THEN "gz" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN SIMP_TAC[]]);;

let BURNSIDE_THEOREM_ENDOMORPHISMS = prove
 (`!k vs (e:A->B->B) l.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\
        endomorphism_subalgebra k (vs,e) l /\
        irreducible_endomorphisms k (vs,e) l
        ==> l = group_carrier(FST(hom_module k ((vs,e),(vs,e))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BURNSIDE_THEOREM_SCALAR_COMMUTANT THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  X_GEN_TAC `h:B->B` THEN STRIP_TAC THEN
  MATCH_MP_TAC SCHUR_LEMMA_ENDOMORPHISMS THEN
  EXISTS_TAC `l:(B->B)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Sets of endomorphisms that are not extensional. A set of endomorphisms    *)
(* that contains the identity and is closed under sums, scalar multiples and *)
(* composition up to equality on the carrier gives a subalgebra, the set of  *)
(* the restrictions of its elements to the carrier; irreducibility is the    *)
(* same for both. This gives the forms of the theorems for operators that    *)
(* are defined on a larger space.                                            *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_SUBALGEBRA_IMAGE_RESTRICTION = prove
 (`!r vs (e:A->B->B) s.
        module r (vs,e) /\
        (!f. f IN s ==> module_homomorphism r ((vs,e),(vs,e)) f) /\
        (?f. f IN s /\ !x. x IN group_carrier vs ==> f x = x) /\
        (!f h. f IN s /\ h IN s
               ==> ?f'. f' IN s /\
                        !x. x IN group_carrier vs
                            ==> f' x = group_mul vs (f x) (h x)) /\
        (!c f. c IN ring_carrier r /\ f IN s
               ==> ?f'. f' IN s /\
                        !x. x IN group_carrier vs ==> f' x = e c (f x)) /\
        (!f h. f IN s /\ h IN s
               ==> ?f'. f' IN s /\
                        !x. x IN group_carrier vs ==> f' x = f(h x))
        ==> endomorphism_subalgebra r (vs,e)
              (IMAGE (RESTRICTION (group_carrier vs)) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hom")
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f0:B->B` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "add")
       (CONJUNCTS_THEN2 (LABEL_TAC "smul") (LABEL_TAC "comp")))))) THEN
  SUBGOAL_THEN
   `!f:B->B. f IN s
             ==> !x. x IN group_carrier vs ==> f x IN group_carrier vs`
  (LABEL_TAC "car") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPEC `f:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ENDOMORPHISM_SUBALGEBRA] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_IMAGE; RESTRICTION_IN_EXTENSIONAL; RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_ENDOMORPHISM_RESTRICTION THEN
    LABEL_SIMP_TAC ["hom"] [];
    USE_THEN "smul" (MP_TAC o SPECL [`ring_0 r:A`; `f0:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f':B->B` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]);
    EXISTS_TAC `f0:B->B` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "smul" (MP_TAC o SPECL [`ring_neg r (ring_1 r):A`; `f:B->B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':B->B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fv"))) THEN
    EXISTS_TAC `f':B->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> LABEL_SIMP_TAC ["car"; "fv"]
     [RESTRICTION; RING_1; MATCH_MP MODULE_NEG_SMUL th;
      MATCH_MP MODULE_1_SMUL th]);
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN
    USE_THEN "add" (MP_TAC o SPECL [`f:B->B`; `h:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f':B->B` THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "smul" (MP_TAC o SPECL [`c:A`; `f:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':B->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `f':B->B` THEN ASM_SIMP_TAC[RESTRICTION];
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPECL [`f:B->B`; `h:B->B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f':B->B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fv"))) THEN
    EXISTS_TAC `f':B->B` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    LABEL_SIMP_TAC ["car"; "fv"] [RESTRICTION]]);;

let IRREDUCIBLE_ENDOMORPHISMS_IMAGE_RESTRICTION = prove
 (`!r vs (e:A->B->B) s.
        irreducible_endomorphisms r (vs,e)
          (IMAGE (RESTRICTION (group_carrier vs)) s) <=>
        irreducible_endomorphisms r (vs,e) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[irreducible_endomorphisms] THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(!t. p t ==> (q t <=> q' t))
    ==> ((!t:B->bool. p t /\ q t ==> r t) <=>
         (!t. p t /\ q' t ==> r t))`) THEN
  X_GEN_TAC `t:B->bool` THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let IRREDUCIBLE_ENDOMORPHISMS_MONO = prove
 (`!r vs (e:A->B->B) s s'.
        irreducible_endomorphisms r (vs,e) s /\ s SUBSET s'
        ==> irreducible_endomorphisms r (vs,e) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[irreducible_endomorphisms] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B->bool` THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Burnside's theorem for a set of endomorphisms that need not be            *)
(* extensional.                                                              *)
(* ------------------------------------------------------------------------- *)

let BURNSIDE_THEOREM_OPERATORS = prove
 (`!k vs (e:A->B->B) s.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\
        (!f. f IN s ==> module_homomorphism k ((vs,e),(vs,e)) f) /\
        (?f. f IN s /\ !x. x IN group_carrier vs ==> f x = x) /\
        (!f h. f IN s /\ h IN s
               ==> ?f'. f' IN s /\
                        !x. x IN group_carrier vs
                            ==> f' x = group_mul vs (f x) (h x)) /\
        (!c f. c IN ring_carrier k /\ f IN s
               ==> ?f'. f' IN s /\
                        !x. x IN group_carrier vs ==> f' x = e c (f x)) /\
        (!f h. f IN s /\ h IN s
               ==> ?f'. f' IN s /\
                        !x. x IN group_carrier vs ==> f' x = f(h x)) /\
        irreducible_endomorphisms k (vs,e) s
        ==> !h. module_homomorphism k ((vs,e),(vs,e)) h
                ==> ?f. f IN s /\ !x. x IN group_carrier vs ==> f x = h x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`;
    `IMAGE (RESTRICTION (group_carrier vs)) (s:(B->B)->bool)`]
   BURNSIDE_THEOREM_ENDOMORPHISMS) THEN
  ASM_REWRITE_TAC[IRREDUCIBLE_ENDOMORPHISMS_IMAGE_RESTRICTION] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ENDOMORPHISM_SUBALGEBRA_IMAGE_RESTRICTION THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION (group_carrier vs) (h:B->B)` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_SIMP_TAC[IN_HOM_MODULE_RESTRICTION] THEN
  REWRITE_TAC[IN_IMAGE; RESTRICTION_EXTENSION] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rotation lemma: trace(tw o f o h) = trace(tw o h o f) if f can be     *)
(* carried through tw around a chain c 0 = f, c 1, .., c n = f of            *)
(* endomorphisms (tw o c i = c (i + 1) o tw) whose inner members commute     *)
(* with h. For n = 1 this is the case of an f that commutes with tw; in      *)
(* general it says that x |-> trace(tw o x) is symmetric on products of      *)
(* such f and h (tw: a map that permutes n commuting families cyclically,    *)
(* times a map commuting with all of them).                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_ROTATION = prove
 (`!r vs (e:A->B->B) b tw f h n c.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        module_homomorphism r ((vs,e),(vs,e)) tw /\
        module_homomorphism r ((vs,e),(vs,e)) f /\
        module_homomorphism r ((vs,e),(vs,e)) h /\ ~(n = 0) /\
        (!i. i <= n ==> module_homomorphism r ((vs,e),(vs,e)) (c i)) /\
        (!x. x IN group_carrier vs ==> c 0 x = f x /\ c n x = f x) /\
        (!i x. i < n /\ x IN group_carrier vs
               ==> tw(c i x) = c (SUC i) (tw x)) /\
        (!i x. 0 < i /\ i < n /\ x IN group_carrier vs
               ==> c i (h x) = h(c i x))
        ==> module_trace r (vs,e) (\x. tw(f(h x))) =
            module_trace r (vs,e) (\x. tw(h(f x)))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fin"; "bas"; "ht"; "hf"; "hh"; "n0"; "ch"; "c0n"; "ctw";
    "ccom"] THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "ty" o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!i. 0 < i /\ i <= n
        ==> module_trace r (vs,(e:A->B->B))
              (\x:B. (tw:B->B) ((f:B->B) ((h:B->B) x))) =
            module_trace r (vs,e) (\x. (c:num->B->B) i (tw (h x)))`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT_REFL] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `i < n /\ i <= n /\
      module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((c:num->B->B) i) /\
      module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((c:num->B->B) (SUC i))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        ASM_ARITH_TAC;
        USE_THEN "ch" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        USE_THEN "ch" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:B->B) x IN group_carrier vs` ASSUME_TAC THENL
       [MODULE_CARRIER_TAC; ALL_TAC] THEN
      USE_THEN "ctw" (MP_TAC o SPECL [`0`; `(h:B->B) x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "c0n" (MP_TAC o SPEC `(h:B->B) x`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      UNDISCH_THEN `i = 0` SUBST_ALL_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    TRACE_INST_TAC "ty"
     [`(c:num->B->B) i`; `\x:B. (tw:B->B) ((h:B->B) x)`] THEN
    MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    USE_THEN "ccom" (MP_TAC o SPECL [`i:num`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "ctw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `module_trace r (vs,(e:A->B->B))
      (\x:B. (f:B->B) ((tw:B->B) ((h:B->B) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "c0n" (MP_TAC o SPEC `(tw:B->B) ((h:B->B) x)`) THEN
    ANTS_TAC THENL [MODULE_CARRIER_TAC; SIMP_TAC[]];
    TRACE_INST_TAC "ty" [`f:B->B`; `\x:B. (tw:B->B) ((h:B->B) x)`] THEN
    REFL_TAC]);;

(* The three symmetries of x |-> trace(tw o x) that the trace identities of  *)
(* the Iwahori Hecke relations below need, for a map tw that carries a pair  *)
(* (su i, om i) to the next one around a cycle of n pairs commuting with     *)
(* each other. (No relation between su i and om i is used.)                  *)

let MODULE_TRACE_IWAHORI_HECKE_ROTATION = prove
 (`!r vs (e:A->B->B) b (su:num->B->B) om tw n.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        ~(n = 0) /\
        (!i. i <= n
             ==> module_homomorphism r ((vs,e),(vs,e)) (su i) /\
                 module_homomorphism r ((vs,e),(vs,e)) (om i)) /\
        module_homomorphism r ((vs,e),(vs,e)) tw /\
        (!x. x IN group_carrier vs ==> su n x = su 0 x /\ om n x = om 0 x) /\
        (!i x. i < n /\ x IN group_carrier vs
               ==> tw(su i x) = su (SUC i) (tw x) /\
                   tw(om i x) = om (SUC i) (tw x)) /\
        (!i x. 0 < i /\ i < n /\ x IN group_carrier vs
               ==> su i (su 0 x) = su 0 (su i x) /\
                   su i (om 0 x) = om 0 (su i x) /\
                   om i (su 0 x) = su 0 (om i x) /\
                   om i (om 0 x) = om 0 (om i x))
        ==> module_trace r (vs,e) (\x. tw(om 0 (su 0 x))) =
            module_trace r (vs,e) (\x. tw(su 0 (om 0 x))) /\
            module_trace r (vs,e) (\x. tw(om 0 (su 0 (om 0 x)))) =
            module_trace r (vs,e) (\x. tw(su 0 (om 0 (om 0 x)))) /\
            module_trace r (vs,e) (\x. tw(su 0 (om 0 (su 0 x)))) =
            module_trace r (vs,e) (\x. tw(su 0 (su 0 (om 0 x))))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM] THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fin"; "bas"; "n0"; "hs"; "ho"; "ht"; "ws"; "wo"; "ss"; "so";
    "c1"; "c2"; "c3"; "c4"] THEN
  SUBGOAL_THEN
   `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((su:num->B->B) 0) /\
    module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((om:num->B->B) 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "hs" MATCH_MP_TAC; USE_THEN "ho" MATCH_MP_TAC] THEN
    REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `tw:B->B`;
      `(om:num->B->B) 0`; `(su:num->B->B) 0`; `n:num`; `om:num->B->B`]
     MODULE_TRACE_ROTATION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `tw:B->B`;
      `(om:num->B->B) 0`; `\x:B. (su:num->B->B) 0 ((om:num->B->B) 0 x)`;
      `n:num`; `om:num->B->B`]
     MODULE_TRACE_ROTATION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MODULE_ENDOMORPHISM_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(om:num->B->B) 0 x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    INST_SUBST_TAC "c3" [`i:num`; `(om:num->B->B) 0 x`] THEN
    AP_TERM_TAC THEN USE_THEN "c4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `tw:B->B`;
      `\x:B. (su:num->B->B) 0 ((om:num->B->B) 0 x)`; `(su:num->B->B) 0`;
      `n:num`; `\(i:num) (x:B). (su:num->B->B) i ((om:num->B->B) i x)`]
     MODULE_TRACE_ROTATION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MODULE_ENDOMORPHISM_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
          ((su:num->B->B) i) /\
        module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
          ((om:num->B->B) i)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "hs" MATCH_MP_TAC; USE_THEN "ho" MATCH_MP_TAC] THEN
        ASM_REWRITE_TAC[];
        MODULE_ENDOMORPHISM_TAC];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(om:num->B->B) 0 x IN group_carrier vs` ASSUME_TAC THENL
       [MODULE_CARRIER_TAC; ALL_TAC] THEN
      INST_SUBST_TAC "wo" [`x:B`] THEN
      USE_THEN "ws" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(om:num->B->B) i x IN group_carrier vs` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
            ((om:num->B->B) i)`
        ASSUME_TAC THENL
         [USE_THEN "ho" MATCH_MP_TAC THEN ASM_ARITH_TAC;
          MODULE_CARRIER_TAC];
        ALL_TAC] THEN
      INST_SUBST_TAC "ss" [`i:num`; `(om:num->B->B) i x`] THEN
      AP_TERM_TAC THEN USE_THEN "so" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(om:num->B->B) i x IN group_carrier vs` ASSUME_TAC THENL
       [SUBGOAL_THEN
         `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
            ((om:num->B->B) i)`
        ASSUME_TAC THENL
         [USE_THEN "ho" MATCH_MP_TAC THEN ASM_ARITH_TAC;
          MODULE_CARRIER_TAC];
        ALL_TAC] THEN
      INST_SUBST_TAC "c3" [`i:num`; `x:B`] THEN
      USE_THEN "c1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Trace identities for endomorphisms su, om of a module with a finite       *)
(* basis that satisfy the relations of the Iwahori Hecke algebra of GL2      *)
(* with a central character:                                                 *)
(*   su^2 = (q - 1) su + q,  om^2 = c0,  su om + om su - (q - 1) om = z,     *)
(* and an endomorphism tw for which x |-> trace(tw o x) is symmetric on the  *)
(* three pairs (om, su), (om, su om), (su om, su): so for a tw that commutes *)
(* with su and om (MODULE_TRACE_IWAHORI_HECKE_COMMUTING), and for a tw that  *)
(* rotates n commuting copies of the pair (su, om) (MODULE_TRACE_IWAHORI_    *)
(* HECKE_ROTATION). The traces are linear and cyclic (MODULE_TRACE_LINEAR);  *)
(* the third relation multiplied by tw, by tw om and by tw su gives three    *)
(* linear equations for the traces of tw, tw om, tw su and tw su om.         *)
(* ------------------------------------------------------------------------- *)

(* The values of the three endomorphisms at a vector x of the carrier lie   *)
(* in the carrier (asserted first: the simplifier proves side conditions to *)
(* a bounded depth only).                                                    *)

let MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS =
  let carrier_tac =
    MAP_EVERY (fun t ->
      SUBGOAL_THEN t ASSUME_TAC THENL [LABEL_SIMP_TAC ["sm"] []; ALL_TAC])
     [`(om:B->B) x IN group_carrier vs`;
      `(su:B->B) x IN group_carrier vs`;
      `(tw:B->B) x IN group_carrier vs`;
      `(su:B->B) ((om:B->B) x) IN group_carrier vs`;
      `(om:B->B) ((su:B->B) x) IN group_carrier vs`;
      `(tw:B->B) ((om:B->B) x) IN group_carrier vs`;
      `(tw:B->B) ((su:B->B) x) IN group_carrier vs`;
      `(tw:B->B) ((su:B->B) ((om:B->B) x)) IN group_carrier vs`] in
  prove
 (`!k vs (e:A->B->B) b su om tw q c0 z.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) tw /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        module_trace k (vs,e) (\x. tw(om(su x))) =
        module_trace k (vs,e) (\x. tw(su(om x))) /\
        module_trace k (vs,e) (\x. tw(om(su(om x)))) =
        module_trace k (vs,e) (\x. tw(su(om(om x)))) /\
        module_trace k (vs,e) (\x. tw(su(om(su x)))) =
        module_trace k (vs,e) (\x. tw(su(su(om x))))
        ==> ring_mul k
              (ring_sub k (ring_pow k z 2)
                 (ring_mul k c0 (ring_pow k (ring_add k q (ring_1 k)) 2)))
              (module_trace k (vs,e) (\x. tw(om x))) = ring_0 k /\
            ring_mul k (ring_of_num k 2)
              (module_trace k (vs,e) (\x. tw(su(om x)))) =
            ring_add k (ring_mul k z (module_trace k (vs,e) tw))
              (ring_mul k (ring_sub k q (ring_1 k))
                 (module_trace k (vs,e) (\x. tw(om x))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MAP_EVERY (fun l -> DISCH_THEN(LABEL_TAC l))
   ["mod"; "fin"; "bas"; "hs"; "ho"; "hb"; "qk"; "ck"; "zk";
    "r1"; "r2"; "r3"; "s1"; "s2"; "s3"] THEN
  USE_THEN "hs" (LABEL_TAC "fs" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  USE_THEN "ho" (LABEL_TAC "fo" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  USE_THEN "hb" (LABEL_TAC "fb" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  USE_THEN "mod" (LABEL_TAC "sm" o MATCH_MP MODULE_SMUL) THEN
  SUBGOAL_THEN `ring_sub k q (ring_1 k):A IN ring_carrier k`
  (LABEL_TAC "q1") THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2
   (LABEL_TAC "ta") (CONJUNCTS_THEN2 (LABEL_TAC "tm") (LABEL_TAC "ty")))) THEN
  ABBREV_TAC `tb:A = module_trace k (vs,(e:A->B->B)) (tw:B->B)` THEN
  ABBREV_TAC
   `ta:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((om:B->B) x))` THEN
  ABBREV_TAC
   `ts:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((su:B->B) x))` THEN
  ABBREV_TAC
   `tu:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x)))` THEN
  SUBGOAL_THEN
   `(tb:A) IN ring_carrier k /\ ta IN ring_carrier k /\
    ts IN ring_carrier k /\ tu IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tb"; "ta"; "ts"; "tu"] THEN
    REPEAT CONJ_TAC THEN USE_THEN "tc" MATCH_MP_TAC THEN
    MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  (* trace(tw om su) = trace(tw su om): the first symmetry as it stands. *)
  REMOVE_THEN "s1" (LABEL_TAC "v1") THEN
  (* trace(tw om su om) = c0 trace(tw su) *)
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B))
      (\x:B. (tw:B->B) ((om:B->B) ((su:B->B) ((om:B->B) x)))) =
    ring_mul k c0 ts:A`
  (LABEL_TAC "v2") THENL
   [USE_THEN "s2" SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. (e:A->B->B) c0 ((tw:B->B) ((su:B->B) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN carrier_tac THEN
      LABEL_SIMP_TAC ["sm"; "r2"] [];
      TRACE_INST_TAC "tm" [`c0:A`; `\x:B. (tw:B->B) ((su:B->B) x)`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "s2" (K ALL_TAC) THEN
  (* trace(tw su su om) = (q - 1) trace(tw su om) + q trace(tw om) *)
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B))
      (\x:B. (tw:B->B) ((su:B->B) ((su:B->B) ((om:B->B) x)))) =
    ring_add k (ring_mul k (ring_sub k q (ring_1 k)) tu)
               (ring_mul k q ta):A`
  (LABEL_TAC "v3") THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs
                 ((e:A->B->B) (ring_sub k q (ring_1 k))
                    ((tw:B->B) ((su:B->B) ((om:B->B) x))))
                 (e q ((tw:B->B) ((om:B->B) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN carrier_tac THEN
      USE_THEN "r1" (MP_TAC o SPEC `(om:B->B) x`) THEN
      ANTS_TAC THENL [LABEL_SIMP_TAC ["sm"] []; DISCH_THEN SUBST1_TAC] THEN
      LABEL_SIMP_TAC ["sm"] [];
      TRACE_INST_TAC "ta"
       [`\x:B. (e:A->B->B) (ring_sub k q (ring_1 k))
                 ((tw:B->B) ((su:B->B) ((om:B->B) x)))`;
        `\x:B. (e:A->B->B) q ((tw:B->B) ((om:B->B) x))`] THEN
      TRACE_INST_TAC "tm"
       [`ring_sub k q (ring_1 k):A`;
        `\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x))`] THEN
      TRACE_INST_TAC "tm" [`q:A`; `\x:B. (tw:B->B) ((om:B->B) x)`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* trace(tw su om su) = trace(tw su su om) *)
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B))
      (\x:B. (tw:B->B) ((su:B->B) ((om:B->B) ((su:B->B) x)))) =
    ring_add k (ring_mul k (ring_sub k q (ring_1 k)) tu)
               (ring_mul k q ta):A`
  (LABEL_TAC "v4") THENL
   [USE_THEN "s3" SUBST1_TAC THEN USE_THEN "v3" ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "s3" (K ALL_TAC) THEN
  (* First equation: the third relation times tw. *)
  SUBGOAL_THEN
   `ring_add k tu tu:A =
    ring_add k (ring_mul k z tb) (ring_mul k (ring_sub k q (ring_1 k)) ta)`
  (LABEL_TAC "e1") THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs ((tw:B->B) ((su:B->B) ((om:B->B) x)))
                            (tw ((om:B->B) ((su:B->B) x))))` THEN
    CONJ_TAC THENL
     [TRACE_INST_TAC "ta"
       [`\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x))`;
        `\x:B. (tw:B->B) ((om:B->B) ((su:B->B) x))`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs ((e:A->B->B) z ((tw:B->B) x))
                 (e (ring_sub k q (ring_1 k)) (tw ((om:B->B) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN carrier_tac THEN
      USE_THEN "r3" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `tw:B->B`) THEN
      LABEL_SIMP_TAC ["sm"] [];
      TRACE_INST_TAC "ta"
       [`\x:B. (e:A->B->B) z ((tw:B->B) x)`;
        `\x:B. (e:A->B->B) (ring_sub k q (ring_1 k))
                 ((tw:B->B) ((om:B->B) x))`] THEN
      TRACE_INST_TAC "tm" [`z:A`; `tw:B->B`] THEN
      TRACE_INST_TAC "tm"
       [`ring_sub k q (ring_1 k):A`; `\x:B. (tw:B->B) ((om:B->B) x)`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Second equation: the third relation times tw om. *)
  SUBGOAL_THEN
   `ring_add k (ring_mul k c0 ts) (ring_mul k c0 ts):A =
    ring_add k (ring_mul k z ta)
      (ring_mul k (ring_sub k q (ring_1 k)) (ring_mul k c0 tb))`
  (LABEL_TAC "e2") THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs
                 ((tw:B->B) ((om:B->B) ((su:B->B) ((om:B->B) x))))
                 ((e:A->B->B) c0 (tw ((su:B->B) x))))` THEN
    CONJ_TAC THENL
     [TRACE_INST_TAC "ta"
       [`\x:B. (tw:B->B) ((om:B->B) ((su:B->B) ((om:B->B) x)))`;
        `\x:B. (e:A->B->B) c0 ((tw:B->B) ((su:B->B) x))`] THEN
      TRACE_INST_TAC "tm" [`c0:A`; `\x:B. (tw:B->B) ((su:B->B) x)`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs ((e:A->B->B) z ((tw:B->B) ((om:B->B) x)))
                 (e (ring_sub k q (ring_1 k)) (e c0 (tw x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN carrier_tac THEN
      USE_THEN "r3" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\y:B. (tw:B->B) ((om:B->B) y)`) THEN
      REWRITE_TAC[] THEN LABEL_SIMP_TAC ["sm"; "r2"] [];
      TRACE_INST_TAC "ta"
       [`\x:B. (e:A->B->B) z ((tw:B->B) ((om:B->B) x))`;
        `\x:B. (e:A->B->B) (ring_sub k q (ring_1 k))
                 (e c0 ((tw:B->B) x))`] THEN
      TRACE_INST_TAC "tm" [`z:A`; `\x:B. (tw:B->B) ((om:B->B) x)`] THEN
      TRACE_INST_TAC "tm"
       [`ring_sub k q (ring_1 k):A`;
        `\x:B. (e:A->B->B) c0 ((tw:B->B) x)`] THEN
      TRACE_INST_TAC "tm" [`c0:A`; `tw:B->B`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Third equation: the third relation times tw su. *)
  SUBGOAL_THEN
   `ring_add k
      (ring_add k (ring_mul k (ring_sub k q (ring_1 k)) tu)
                  (ring_mul k q ta))
      (ring_add k (ring_mul k (ring_sub k q (ring_1 k)) tu)
                  (ring_mul k q ta)):A =
    ring_add k (ring_mul k z ts) (ring_mul k (ring_sub k q (ring_1 k)) tu)`
  (LABEL_TAC "e3") THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs
                 ((tw:B->B) ((su:B->B) ((su:B->B) ((om:B->B) x))))
                 (tw ((su:B->B) ((om:B->B) ((su:B->B) x)))))` THEN
    CONJ_TAC THENL
     [TRACE_INST_TAC "ta"
       [`\x:B. (tw:B->B) ((su:B->B) ((su:B->B) ((om:B->B) x)))`;
        `\x:B. (tw:B->B) ((su:B->B) ((om:B->B) ((su:B->B) x)))`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs ((e:A->B->B) z ((tw:B->B) ((su:B->B) x)))
                 (e (ring_sub k q (ring_1 k))
                    (tw ((su:B->B) ((om:B->B) x)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN carrier_tac THEN
      USE_THEN "r3" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\y:B. (tw:B->B) ((su:B->B) y)`) THEN
      REWRITE_TAC[] THEN LABEL_SIMP_TAC ["sm"] [];
      TRACE_INST_TAC "ta"
       [`\x:B. (e:A->B->B) z ((tw:B->B) ((su:B->B) x))`;
        `\x:B. (e:A->B->B) (ring_sub k q (ring_1 k))
                 ((tw:B->B) ((su:B->B) ((om:B->B) x)))`] THEN
      TRACE_INST_TAC "tm" [`z:A`; `\x:B. (tw:B->B) ((su:B->B) x)`] THEN
      TRACE_INST_TAC "tm"
       [`ring_sub k q (ring_1 k):A`;
        `\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x))`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "e1" MP_TAC THEN REMOVE_THEN "e2" MP_TAC THEN
  REMOVE_THEN "e3" MP_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`(tu:A) IN ring_carrier k`; `(ts:A) IN ring_carrier k`;
    `(ta:A) IN ring_carrier k`; `(tb:A) IN ring_carrier k`] THEN
  USE_THEN "qk" MP_TAC THEN USE_THEN "ck" MP_TAC THEN USE_THEN "zk" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  CONV_TAC RING_RULE);;

(* A map bv that commutes with su and om has the three symmetries (the case  *)
(* n = 1 of the rotation); the identities in the form for such a map.        *)

let MODULE_TRACE_IWAHORI_HECKE_COMMUTING = prove
 (`!r vs (e:A->B->B) b su om bv.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        module_homomorphism r ((vs,e),(vs,e)) su /\
        module_homomorphism r ((vs,e),(vs,e)) om /\
        module_homomorphism r ((vs,e),(vs,e)) bv /\
        (!x. x IN group_carrier vs ==> bv(su x) = su(bv x)) /\
        (!x. x IN group_carrier vs ==> bv(om x) = om(bv x))
        ==> module_trace r (vs,e) (\x. bv(om(su x))) =
            module_trace r (vs,e) (\x. bv(su(om x))) /\
            module_trace r (vs,e) (\x. bv(om(su(om x)))) =
            module_trace r (vs,e) (\x. bv(su(om(om x)))) /\
            module_trace r (vs,e) (\x. bv(su(om(su x)))) =
            module_trace r (vs,e) (\x. bv(su(su(om x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`;
    `\i:num. (su:B->B)`; `\i:num. (om:B->B)`; `bv:B->B`; `1`]
   MODULE_TRACE_IWAHORI_HECKE_ROTATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ARITH_EQ] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `~(a /\ b) ==> (a /\ b /\ c ==> d)`) THEN ARITH_TAC);;

let MODULE_TRACE_IWAHORI_HECKE_RELATIONS = prove
 (`!k vs (e:A->B->B) b su om bv q c0 z.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) bv /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        (!x. x IN group_carrier vs ==> bv(su x) = su(bv x)) /\
        (!x. x IN group_carrier vs ==> bv(om x) = om(bv x))
        ==> ring_mul k
              (ring_sub k (ring_pow k z 2)
                 (ring_mul k c0 (ring_pow k (ring_add k q (ring_1 k)) 2)))
              (module_trace k (vs,e) (\x. bv(om x))) = ring_0 k /\
            ring_mul k (ring_of_num k 2)
              (module_trace k (vs,e) (\x. bv(su(om x)))) =
            ring_add k (ring_mul k z (module_trace k (vs,e) bv))
              (ring_mul k (ring_sub k q (ring_1 k))
                 (module_trace k (vs,e) (\x. bv(om x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_TRACE_IWAHORI_HECKE_COMMUTING THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Powers of u = su o om. The third relation at om x, multiplied by tw su,   *)
(* gives for T n = trace(tw o u^n), tw ANY endomorphism, the recurrence      *)
(*   c0 q T n + T (n + 2) = z T (n + 1),                                     *)
(* hence the traces of tw o u^n in terms of the roots lam1, lam2 of          *)
(* X^2 - z X + q c0: from T 0 and T 1 in general, and from trace tw and      *)
(* trace(tw o om) if x |-> trace(tw o x) has the three symmetries.           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_ITER = prove
 (`!r vs (e:A->B->B) f n.
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) f
        ==> module_homomorphism r ((vs,e),(vs,e)) (ITER n f)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [SUBGOAL_THEN `ITER 0 (f:B->B) = \x. x` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER]; REWRITE_TAC[MODULE_HOMOMORPHISM_ID]];
    SUBGOAL_THEN `ITER (SUC n) (f:B->B) = \x. f(ITER n f x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ITER]; MODULE_ENDOMORPHISM_TAC]]);;

let MODULE_TRACE_IWAHORI_HECKE_RECURRENCE = prove
 (`!k vs (e:A->B->B) b su om tw q c0 z.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) tw /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x)))
        ==> !n. module_trace k (vs,e)
                  (\x. tw(ITER n (\y. su(om y)) x)) IN ring_carrier k /\
                ring_add k
                  (ring_mul k (ring_mul k c0 q)
                     (module_trace k (vs,e)
                        (\x. tw(ITER n (\y. su(om y)) x))))
                  (module_trace k (vs,e)
                     (\x. tw(ITER (SUC(SUC n)) (\y. su(om y)) x))) =
                ring_mul k z
                  (module_trace k (vs,e)
                     (\x. tw(ITER (SUC n) (\y. su(om y)) x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MAP_EVERY (fun l -> DISCH_THEN(LABEL_TAC l))
   ["mod"; "fin"; "bas"; "hs"; "ho"; "hb"; "qk"; "ck"; "zk";
    "r1"; "r2"; "r3"] THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "hs" (LABEL_TAC "fs" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  USE_THEN "ho" (LABEL_TAC "fo" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  USE_THEN "hb" (LABEL_TAC "fb" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  USE_THEN "mod" (LABEL_TAC "sm" o MATCH_MP MODULE_SMUL) THEN
  USE_THEN "mod" (LABEL_TAC "smm" o MATCH_MP MODULE_SMUL_MUL) THEN
  SUBGOAL_THEN `ring_sub k q (ring_1 k):A IN ring_carrier k`
  (LABEL_TAC "q1") THENL [ASM_SIMP_TAC[RING_SUB; RING_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2
   (LABEL_TAC "ta") (CONJUNCTS_THEN2 (LABEL_TAC "tm") (LABEL_TAC "ty")))) THEN
  REWRITE_TAC[ITER] THEN
  ABBREV_TAC `un:B->B = ITER n (\y:B. (su:B->B) ((om:B->B) y))` THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) (un:B->B)`
  (LABEL_TAC "hu") THENL
   [EXPAND_TAC "un" THEN MATCH_MP_TAC MODULE_ENDOMORPHISM_ITER THEN
    ASM_REWRITE_TAC[] THEN MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `tn:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((un:B->B) x))` THEN
  ABBREV_TAC
   `xn:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((su:B->B) ((un:B->B) x)))` THEN
  ABBREV_TAC
   `tn1:A = module_trace k (vs,(e:A->B->B))
              (\x:B. (tw:B->B) ((su:B->B) ((om:B->B) ((un:B->B) x))))` THEN
  ABBREV_TAC
   `tn2:A = module_trace k (vs,(e:A->B->B))
              (\x:B. (tw:B->B) ((su:B->B) ((om:B->B)
                       ((su:B->B) ((om:B->B) ((un:B->B) x))))))` THEN
  SUBGOAL_THEN
   `(tn:A) IN ring_carrier k /\ xn IN ring_carrier k /\
    tn1 IN ring_carrier k /\ tn2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tn"; "xn"; "tn1"; "tn2"] THEN
    REPEAT CONJ_TAC THEN USE_THEN "tc" MATCH_MP_TAC THEN
    MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* trace(tw su su (c0 u^n)) = c0 ((q - 1) xn + q tn) *)
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B))
      (\x:B. (tw:B->B) ((su:B->B) ((su:B->B)
                ((e:A->B->B) c0 ((un:B->B) x))))) =
    ring_mul k c0
      (ring_add k (ring_mul k (ring_sub k q (ring_1 k)) xn)
                  (ring_mul k q tn)):A`
  (LABEL_TAC "v1") THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. (e:A->B->B) c0
                (group_mul vs
                  (e (ring_sub k q (ring_1 k))
                     ((tw:B->B) ((su:B->B) ((un:B->B) x))))
                  (e q (tw (un x)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY (fun t ->
        SUBGOAL_THEN t ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC])
       [`(un:B->B) x IN group_carrier vs`;
        `(su:B->B) ((un:B->B) x) IN group_carrier vs`;
        `(tw:B->B) ((un:B->B) x) IN group_carrier vs`;
        `(tw:B->B) ((su:B->B) ((un:B->B) x)) IN group_carrier vs`;
        `(e:A->B->B) (ring_sub k q (ring_1 k))
           ((su:B->B) ((un:B->B) x)) IN group_carrier vs`;
        `(e:A->B->B) q ((un:B->B) x) IN group_carrier vs`;
        `(e:A->B->B) (ring_sub k q (ring_1 k))
           ((tw:B->B) ((su:B->B) ((un:B->B) x))) IN group_carrier vs`;
        `(e:A->B->B) q ((tw:B->B) ((un:B->B) x)) IN group_carrier vs`] THEN
      LABEL_SIMP_TAC ["sm"; "smm"] [] THEN
      USE_THEN "r1" (MP_TAC o SPEC `(un:B->B) x`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      LABEL_SIMP_TAC ["sm"; "smm"] [];
      TRACE_INST_TAC "tm"
       [`c0:A`;
        `\x:B. group_mul vs
                  ((e:A->B->B) (ring_sub k q (ring_1 k))
                     ((tw:B->B) ((su:B->B) ((un:B->B) x))))
                  (e q (tw (un x)))`] THEN
      TRACE_INST_TAC "ta"
       [`\x:B. (e:A->B->B) (ring_sub k q (ring_1 k))
                 ((tw:B->B) ((su:B->B) ((un:B->B) x)))`;
        `\x:B. (e:A->B->B) q ((tw:B->B) ((un:B->B) x))`] THEN
      TRACE_INST_TAC "tm"
       [`ring_sub k q (ring_1 k):A`;
        `\x:B. (tw:B->B) ((su:B->B) ((un:B->B) x))`] THEN
      TRACE_INST_TAC "tm" [`q:A`; `\x:B. (tw:B->B) ((un:B->B) x)`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k
      (ring_mul k c0
         (ring_add k (ring_mul k (ring_sub k q (ring_1 k)) xn)
                     (ring_mul k q tn)))
      tn2:A =
    ring_add k (ring_mul k z tn1)
      (ring_mul k (ring_sub k q (ring_1 k)) (ring_mul k c0 xn))`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs
            ((tw:B->B) ((su:B->B) ((su:B->B) ((e:A->B->B) c0 ((un:B->B) x)))))
            (tw (su ((om:B->B) (su (om (un x)))))))` THEN
    CONJ_TAC THENL
     [TRACE_INST_TAC "ta"
       [`\x:B. (tw:B->B) ((su:B->B) ((su:B->B)
                  ((e:A->B->B) c0 ((un:B->B) x))))`;
        `\x:B. (tw:B->B) ((su:B->B) ((om:B->B)
                  ((su:B->B) ((om:B->B) ((un:B->B) x)))))`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. group_mul vs
            ((e:A->B->B) z ((tw:B->B) ((su:B->B) ((om:B->B) ((un:B->B) x)))))
            (e (ring_sub k q (ring_1 k)) (e c0 (tw (su (un x))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MAP_EVERY (fun t ->
        SUBGOAL_THEN t ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC])
       [`(un:B->B) x IN group_carrier vs`;
        `(om:B->B) ((un:B->B) x) IN group_carrier vs`;
        `(su:B->B) ((un:B->B) x) IN group_carrier vs`;
        `(su:B->B) ((om:B->B) ((un:B->B) x)) IN group_carrier vs`;
        `(om:B->B) ((su:B->B) ((om:B->B) ((un:B->B) x))) IN group_carrier vs`;
        `(e:A->B->B) c0 ((un:B->B) x) IN group_carrier vs`;
        `(su:B->B) ((e:A->B->B) c0 ((un:B->B) x)) IN group_carrier vs`;
        `(e:A->B->B) z ((om:B->B) ((un:B->B) x)) IN group_carrier vs`;
        `(e:A->B->B) (ring_sub k q (ring_1 k))
           ((e:A->B->B) c0 ((un:B->B) x)) IN group_carrier vs`;
        `(e:A->B->B) c0 ((su:B->B) ((un:B->B) x)) IN group_carrier vs`] THEN
      USE_THEN "r3" (MP_TAC o SPEC `(om:B->B) ((un:B->B) x)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "r2" (MP_TAC o SPEC `(un:B->B) x`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\y:B. (tw:B->B) ((su:B->B) y)`) THEN
      REWRITE_TAC[] THEN LABEL_SIMP_TAC ["sm"] [];
      TRACE_INST_TAC "ta"
       [`\x:B. (e:A->B->B) z
                 ((tw:B->B) ((su:B->B) ((om:B->B) ((un:B->B) x))))`;
        `\x:B. (e:A->B->B) (ring_sub k q (ring_1 k))
                 (e c0 ((tw:B->B) ((su:B->B) ((un:B->B) x))))`] THEN
      TRACE_INST_TAC "tm"
       [`z:A`; `\x:B. (tw:B->B) ((su:B->B) ((om:B->B) ((un:B->B) x)))`] THEN
      TRACE_INST_TAC "tm"
       [`ring_sub k q (ring_1 k):A`;
        `\x:B. (e:A->B->B) c0 ((tw:B->B) ((su:B->B) ((un:B->B) x)))`] THEN
      TRACE_INST_TAC "tm"
       [`c0:A`; `\x:B. (tw:B->B) ((su:B->B) ((un:B->B) x))`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(tn2:A) IN ring_carrier k`; `(tn1:A) IN ring_carrier k`;
    `(xn:A) IN ring_carrier k`; `(tn:A) IN ring_carrier k`] THEN
  USE_THEN "qk" MP_TAC THEN USE_THEN "ck" MP_TAC THEN USE_THEN "zk" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
  CONV_TAC RING_RULE);;

(* Move the ring facts among the assumptions (memberships in the carrier of  *)
(* a ring, and equations between ring elements that do not mention traces)   *)
(* into the goal and prove the resulting implication by RING_RULE.           *)

let RING_ASSUM_TAC (asl,w) =
  let ty = type_of(lhand(hd(conjuncts w))) in
  let has_const s tm =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) tm in
  let ringy th =
    let c = concl th in
    (is_eq c && type_of(lhand c) = ty &&
     not(has_const "module_trace" c) && not(has_const "ITER" c)) ||
    (is_binary "IN" c && is_comb(rand c) && is_const(rator(rand c)) &&
     fst(dest_const(rator(rand c))) = "ring_carrier") in
  (REPEAT(FIRST_X_ASSUM(MP_TAC o check ringy)) THEN
   REWRITE_TAC[IMP_IMP; GSYM CONJ_ASSOC] THEN
   CONV_TAC RING_RULE) (asl,w);;

(* The traces T n = trace(tw o u^n), u = su o om, in terms of T 0 and T 1    *)
(* for ANY endomorphism tw (the solution of the recurrence).                 *)

let MODULE_TRACE_IWAHORI_HECKE_POWERS_INITIAL = prove
 (`!k vs (e:A->B->B) b su om tw q c0 z lam1 lam2.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) tw /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        lam1 IN ring_carrier k /\ lam2 IN ring_carrier k /\
        ring_add k lam1 lam2 = z /\ ring_mul k lam1 lam2 = ring_mul k q c0
        ==> !n. ring_mul k (ring_sub k lam1 lam2)
                  (module_trace k (vs,e)
                     (\x. tw(ITER n (\y. su(om y)) x))) =
                ring_add k
                 (ring_mul k
                   (ring_sub k
                     (module_trace k (vs,e) (\x. tw(su(om x))))
                     (ring_mul k lam2 (module_trace k (vs,e) tw)))
                   (ring_pow k lam1 n))
                 (ring_mul k
                   (ring_sub k
                     (ring_mul k lam1 (module_trace k (vs,e) tw))
                     (module_trace k (vs,e) (\x. tw(su(om x)))))
                   (ring_pow k lam2 n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `tw:B->B`; `q:A`; `c0:A`; `z:A`]
   MODULE_TRACE_IWAHORI_HECKE_RECURRENCE) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tc" o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "rec") THEN
  ABBREV_TAC `tb:A = module_trace k (vs,(e:A->B->B)) (tw:B->B)` THEN
  ABBREV_TAC
   `tu:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x)))` THEN
  SUBGOAL_THEN `(tb:A) IN ring_carrier k /\ (tu:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tb"; "tu"] THEN CONJ_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "tc" (K ALL_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && rand(concl th) = `z:A`)) THEN
  MATCH_MP_TAC(MESON[]
   `(!n. (P:num->bool) n /\ P(SUC n)) ==> (!n. P n)`) THEN
  INDUCT_TAC THENL
   [REMOVE_THEN "rec" (K ALL_TAC) THEN
    REWRITE_TAC[ITER; ETA_AX; ring_pow] THEN ASM_REWRITE_TAC[] THEN
    RING_ASSUM_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "p1")) THEN
  CONJ_TAC THENL [USE_THEN "p1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rec" (fun th ->
    MP_TAC(SPEC `n:num` th) THEN
    MP_TAC(CONJUNCT1(SPEC `SUC n` th)) THEN
    MP_TAC(CONJUNCT1(SPEC `SUC(SUC n)` th))) THEN
  REMOVE_THEN "rec" (K ALL_TAC) THEN
  REMOVE_THEN "p0" MP_TAC THEN REMOVE_THEN "p1" MP_TAC THEN
  REWRITE_TAC[ring_pow] THEN
  ABBREV_TAC
   `t0:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) (ITER n (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  ABBREV_TAC
   `t1:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B)
                (ITER (SUC n) (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  ABBREV_TAC
   `t2:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B)
                (ITER (SUC(SUC n)) (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  SUBGOAL_THEN
   `ring_pow k (lam1:A) n IN ring_carrier k /\
    ring_pow k (lam2:A) n IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k (lam2:A) n`,`p2:A`) THEN
  SPEC_TAC(`ring_pow k (lam1:A) n`,`p1:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN RING_ASSUM_TAC);;

let MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS = prove
 (`!k vs (e:A->B->B) b su om tw q c0 z lam1 lam2.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) tw /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        module_trace k (vs,e) (\x. tw(om(su x))) =
        module_trace k (vs,e) (\x. tw(su(om x))) /\
        module_trace k (vs,e) (\x. tw(om(su(om x)))) =
        module_trace k (vs,e) (\x. tw(su(om(om x)))) /\
        module_trace k (vs,e) (\x. tw(su(om(su x)))) =
        module_trace k (vs,e) (\x. tw(su(su(om x)))) /\
        lam1 IN ring_carrier k /\ lam2 IN ring_carrier k /\
        ring_add k lam1 lam2 = z /\ ring_mul k lam1 lam2 = ring_mul k q c0
        ==> !n. ring_mul k
                  (ring_mul k (ring_of_num k 2) (ring_sub k lam1 lam2))
                  (module_trace k (vs,e)
                     (\x. tw(ITER n (\y. su(om y)) x))) =
                ring_add k
                 (ring_mul k
                   (ring_add k
                     (ring_mul k (module_trace k (vs,e) tw)
                                 (ring_sub k lam1 lam2))
                     (ring_mul k (ring_sub k q (ring_1 k))
                        (module_trace k (vs,e) (\x. tw(om x)))))
                   (ring_pow k lam1 n))
                 (ring_mul k
                   (ring_sub k
                     (ring_mul k (module_trace k (vs,e) tw)
                                 (ring_sub k lam1 lam2))
                     (ring_mul k (ring_sub k q (ring_1 k))
                        (module_trace k (vs,e) (\x. tw(om x)))))
                   (ring_pow k lam2 n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `tw:B->B`; `q:A`; `c0:A`; `z:A`]
   MODULE_TRACE_IWAHORI_HECKE_RECURRENCE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `tw:B->B`; `q:A`; `c0:A`; `z:A`]
   MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tc" o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "i2" o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "rec") THEN
  ABBREV_TAC `tb:A = module_trace k (vs,(e:A->B->B)) (tw:B->B)` THEN
  ABBREV_TAC
   `ta:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((om:B->B) x))` THEN
  SUBGOAL_THEN `(tb:A) IN ring_carrier k /\ (ta:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tb"; "ta"] THEN CONJ_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "tc" (K ALL_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && rand(concl th) = `z:A`)) THEN
  MATCH_MP_TAC(MESON[]
   `(!n. (P:num->bool) n /\ P(SUC n)) ==> (!n. P n)`) THEN
  INDUCT_TAC THENL
   [USE_THEN "rec" (MP_TAC o CONJUNCT1 o SPEC `SUC 0`) THEN
    REMOVE_THEN "rec" (K ALL_TAC) THEN
    REWRITE_TAC[ITER; ETA_AX; ring_pow] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "i2" MP_TAC THEN
    ABBREV_TAC
     `tu:A = module_trace k (vs,(e:A->B->B))
               (\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x)))` THEN
    REPEAT DISCH_TAC THEN RING_ASSUM_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "p1")) THEN
  CONJ_TAC THENL [USE_THEN "p1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rec" (fun th ->
    MP_TAC(SPEC `n:num` th) THEN
    MP_TAC(CONJUNCT1(SPEC `SUC n` th)) THEN
    MP_TAC(CONJUNCT1(SPEC `SUC(SUC n)` th))) THEN
  REMOVE_THEN "rec" (K ALL_TAC) THEN REMOVE_THEN "i2" (K ALL_TAC) THEN
  REMOVE_THEN "p0" MP_TAC THEN REMOVE_THEN "p1" MP_TAC THEN
  REWRITE_TAC[ring_pow] THEN
  ABBREV_TAC
   `t0:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) (ITER n (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  ABBREV_TAC
   `t1:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B)
                (ITER (SUC n) (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  ABBREV_TAC
   `t2:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B)
                (ITER (SUC(SUC n)) (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  SUBGOAL_THEN
   `ring_pow k (lam1:A) n IN ring_carrier k /\
    ring_pow k (lam2:A) n IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k (lam2:A) n`,`p2:A`) THEN
  SPEC_TAC(`ring_pow k (lam1:A) n`,`p1:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN RING_ASSUM_TAC);;

let MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS_GENERIC = prove
 (`!k vs (e:A->B->B) b su om tw q c0 z lam1 lam2.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) tw /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        module_trace k (vs,e) (\x. tw(om(su x))) =
        module_trace k (vs,e) (\x. tw(su(om x))) /\
        module_trace k (vs,e) (\x. tw(om(su(om x)))) =
        module_trace k (vs,e) (\x. tw(su(om(om x)))) /\
        module_trace k (vs,e) (\x. tw(su(om(su x)))) =
        module_trace k (vs,e) (\x. tw(su(su(om x)))) /\
        lam1 IN ring_carrier k /\ lam2 IN ring_carrier k /\
        ring_add k lam1 lam2 = z /\ ring_mul k lam1 lam2 = ring_mul k q c0 /\
        ring_mul k (ring_sub k q (ring_1 k))
                   (module_trace k (vs,e) (\x. tw(om x))) = ring_0 k
        ==> !n. ring_mul k (ring_of_num k 2)
                  (module_trace k (vs,e)
                     (\x. tw(ITER n (\y. su(om y)) x))) =
                ring_mul k (module_trace k (vs,e) tw)
                  (ring_add k (ring_pow k lam1 n) (ring_pow k lam2 n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `tw:B->B`; `q:A`; `c0:A`; `z:A`]
   MODULE_TRACE_IWAHORI_HECKE_RECURRENCE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `tw:B->B`; `q:A`; `c0:A`; `z:A`]
   MODULE_TRACE_TWISTED_IWAHORI_HECKE_RELATIONS) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "tc" o CONJUNCT1) THEN
  DISCH_THEN(LABEL_TAC "i2" o CONJUNCT2) THEN
  DISCH_THEN(LABEL_TAC "rec") THEN
  FIRST_X_ASSUM(LABEL_TAC "gen" o check
   (fun th -> is_eq(concl th) && rand(concl th) = `ring_0 k:A`)) THEN
  ABBREV_TAC `tb:A = module_trace k (vs,(e:A->B->B)) (tw:B->B)` THEN
  ABBREV_TAC
   `ta:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) ((om:B->B) x))` THEN
  SUBGOAL_THEN `(tb:A) IN ring_carrier k /\ (ta:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["tb"; "ta"] THEN CONJ_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "tc" (K ALL_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && rand(concl th) = `z:A`)) THEN
  MATCH_MP_TAC(MESON[]
   `(!n. (P:num->bool) n /\ P(SUC n)) ==> (!n. P n)`) THEN
  INDUCT_TAC THENL
   [USE_THEN "rec" (MP_TAC o CONJUNCT1 o SPEC `SUC 0`) THEN
    REMOVE_THEN "rec" (K ALL_TAC) THEN
    REWRITE_TAC[ITER; ETA_AX; ring_pow] THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "i2" MP_TAC THEN
    ABBREV_TAC
     `tu:A = module_trace k (vs,(e:A->B->B))
               (\x:B. (tw:B->B) ((su:B->B) ((om:B->B) x)))` THEN
    REPEAT DISCH_TAC THEN RING_ASSUM_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "p0") (LABEL_TAC "p1")) THEN
  CONJ_TAC THENL [USE_THEN "p1" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "rec" (fun th ->
    MP_TAC(SPEC `n:num` th) THEN
    MP_TAC(CONJUNCT1(SPEC `SUC n` th)) THEN
    MP_TAC(CONJUNCT1(SPEC `SUC(SUC n)` th))) THEN
  REMOVE_THEN "rec" (K ALL_TAC) THEN REMOVE_THEN "i2" (K ALL_TAC) THEN
  REMOVE_THEN "p0" MP_TAC THEN REMOVE_THEN "p1" MP_TAC THEN
  REWRITE_TAC[ring_pow] THEN
  ABBREV_TAC
   `t0:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B) (ITER n (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  ABBREV_TAC
   `t1:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B)
                (ITER (SUC n) (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  ABBREV_TAC
   `t2:A = module_trace k (vs,(e:A->B->B))
             (\x:B. (tw:B->B)
                (ITER (SUC(SUC n)) (\y. (su:B->B) ((om:B->B) y)) x))` THEN
  SUBGOAL_THEN
   `ring_pow k (lam1:A) n IN ring_carrier k /\
    ring_pow k (lam2:A) n IN ring_carrier k`
  MP_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SPEC_TAC(`ring_pow k (lam2:A) n`,`p2:A`) THEN
  SPEC_TAC(`ring_pow k (lam1:A) n`,`p1:A`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN RING_ASSUM_TAC);;

(* The same for a map bv that commutes with su and om.                       *)

let MODULE_TRACE_IWAHORI_HECKE_POWERS = prove
 (`!k vs (e:A->B->B) b su om bv q c0 z lam1 lam2.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) bv /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        (!x. x IN group_carrier vs ==> bv(su x) = su(bv x)) /\
        (!x. x IN group_carrier vs ==> bv(om x) = om(bv x)) /\
        lam1 IN ring_carrier k /\ lam2 IN ring_carrier k /\
        ring_add k lam1 lam2 = z /\ ring_mul k lam1 lam2 = ring_mul k q c0
        ==> !n. ring_mul k
                  (ring_mul k (ring_of_num k 2) (ring_sub k lam1 lam2))
                  (module_trace k (vs,e)
                     (\x. bv(ITER n (\y. su(om y)) x))) =
                ring_add k
                 (ring_mul k
                   (ring_add k
                     (ring_mul k (module_trace k (vs,e) bv)
                                 (ring_sub k lam1 lam2))
                     (ring_mul k (ring_sub k q (ring_1 k))
                        (module_trace k (vs,e) (\x. bv(om x)))))
                   (ring_pow k lam1 n))
                 (ring_mul k
                   (ring_sub k
                     (ring_mul k (module_trace k (vs,e) bv)
                                 (ring_sub k lam1 lam2))
                     (ring_mul k (ring_sub k q (ring_1 k))
                        (module_trace k (vs,e) (\x. bv(om x)))))
                   (ring_pow k lam2 n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `bv:B->B`; `q:A`; `c0:A`; `z:A`; `lam1:A`; `lam2:A`]
   MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_TRACE_IWAHORI_HECKE_COMMUTING THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]);;

let MODULE_TRACE_IWAHORI_HECKE_POWERS_GENERIC = prove
 (`!k vs (e:A->B->B) b su om bv q c0 z lam1 lam2.
        module k (vs,e) /\ FINITE b /\ module_basis k (vs,e) b /\
        module_homomorphism k ((vs,e),(vs,e)) su /\
        module_homomorphism k ((vs,e),(vs,e)) om /\
        module_homomorphism k ((vs,e),(vs,e)) bv /\
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        (!x. x IN group_carrier vs
             ==> su(su x) =
                 group_mul vs (e (ring_sub k q (ring_1 k)) (su x)) (e q x)) /\
        (!x. x IN group_carrier vs ==> om(om x) = e c0 x) /\
        (!x. x IN group_carrier vs
             ==> group_mul vs (su(om x)) (om(su x)) =
                 group_mul vs (e z x)
                              (e (ring_sub k q (ring_1 k)) (om x))) /\
        (!x. x IN group_carrier vs ==> bv(su x) = su(bv x)) /\
        (!x. x IN group_carrier vs ==> bv(om x) = om(bv x)) /\
        lam1 IN ring_carrier k /\ lam2 IN ring_carrier k /\
        ring_add k lam1 lam2 = z /\ ring_mul k lam1 lam2 = ring_mul k q c0 /\
        ring_mul k (ring_sub k q (ring_1 k))
                   (module_trace k (vs,e) (\x. bv(om x))) = ring_0 k
        ==> !n. ring_mul k (ring_of_num k 2)
                  (module_trace k (vs,e)
                     (\x. bv(ITER n (\y. su(om y)) x))) =
                ring_mul k (module_trace k (vs,e) bv)
                  (ring_add k (ring_pow k lam1 n) (ring_pow k lam2 n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `su:B->B`;
    `om:B->B`; `bv:B->B`; `q:A`; `c0:A`; `z:A`; `lam1:A`; `lam2:A`]
   MODULE_TRACE_TWISTED_IWAHORI_HECKE_POWERS_GENERIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_TRACE_IWAHORI_HECKE_COMMUTING THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[]);;

(* In the exceptional case z^2 = c0 (q + 1)^2 the roots differ by a square   *)
(* root of c0 (q - 1)^2.                                                     *)

let IWAHORI_HECKE_ROOTS_EXCEPTIONAL = prove
 (`!k (q:A) c0 z lam1 lam2.
        q IN ring_carrier k /\ c0 IN ring_carrier k /\ z IN ring_carrier k /\
        lam1 IN ring_carrier k /\ lam2 IN ring_carrier k /\
        ring_add k lam1 lam2 = z /\ ring_mul k lam1 lam2 = ring_mul k q c0 /\
        ring_pow k z 2 =
        ring_mul k c0 (ring_pow k (ring_add k q (ring_1 k)) 2)
        ==> ring_pow k (ring_sub k lam1 lam2) 2 =
            ring_mul k c0 (ring_pow k (ring_sub k q (ring_1 k)) 2)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  RING_ASSUM_TAC);;

(* ------------------------------------------------------------------------- *)
(* Systems of matrix units and traces. For a system of matrix units m and an *)
(* endomorphism tw that carries the units around a cycle of length n (tw c_i *)
(* = c_(i+1) tw with c_0 = c_n = m p p0 and the c_i for 0 < i < n commuting  *)
(* with the units), the trace of tw m_pq is 0 for p <> q and does not depend *)
(* on p for p = q (cyclicity of the trace only). Hence for f in the span of  *)
(* the units: dim V * trace(tw f) = trace tw * trace f. The case n = 1 is an *)
(* endomorphism that commutes with the units.                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_GROUP_SUM = prove
 (`!r vs (e:A->B->B) f (t:K->bool) y.
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) f /\
        FINITE t /\ (!i. i IN t ==> y i IN group_carrier vs)
        ==> f(group_sum vs t y) = group_sum vs t (\i. f(y i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`vs:B group`; `vs:B group`; `f:B->B`; `t:K->bool`;
                 `y:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN
  ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP;
                MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM]);;

let MODULE_TRACE_GROUP_SUM_SMUL = prove
 (`!r vs (e:A->B->B) b (d:K->bool) (h:K->K->B->B) a.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\ FINITE d /\
        (!p q. p IN d /\ q IN d
               ==> module_homomorphism r ((vs,e),(vs,e)) (h p q)) /\
        (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r)
        ==> module_trace r (vs,e)
              (\x. group_sum vs d
                     (\p. group_sum vs d (\q. e (a p q) (h p q x)))) =
            ring_sum r d
              (\p. ring_sum r d
                     (\q. ring_mul r (a p q)
                                     (module_trace r (vs,e) (h p q))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(vs:B group,e:A->B->B)`;
    `\p:K. \x:B. group_sum vs d
                   (\q:K. (e:A->B->B) (a p q) ((h:K->K->B->B) p q x))`;
    `d:K->bool`; `b:B->bool`] MODULE_TRACE_GROUP_SUM) THEN
  ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [X_GEN_TAC `p:K` THEN DISCH_TAC THEN MODULE_ENDOMORPHISM_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(vs:B group,e:A->B->B)`;
    `\q:K. \x:B. (e:A->B->B) (a (p:K) q) ((h:K->K->B->B) p q x)`;
    `d:K->bool`; `b:B->bool`] MODULE_TRACE_GROUP_SUM) THEN
  ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [X_GEN_TAC `q:K` THEN DISCH_TAC THEN MODULE_ENDOMORPHISM_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(vs:B group,e:A->B->B)`; `(h:K->K->B->B) p q`;
    `(a:K->K->A) p q`; `b:B->bool`] MODULE_TRACE_SMUL) THEN
  ASM_SIMP_TAC[SND; ETA_AX]);;

let MODULE_TRACE_TWISTED_MATRIX_UNIT = prove
 (`!r vs (e:A->B->B) b (d:K->bool) m n tw c p q p0.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) tw /\ ~(n = 0) /\
        p IN d /\ q IN d /\ p0 IN d /\
        (!i. i <= n ==> module_homomorphism r ((vs,e),(vs,e)) (c i)) /\
        (!x. x IN group_carrier vs
             ==> c 0 x = m p p0 x /\ c n x = m p p0 x) /\
        (!i x. i < n /\ x IN group_carrier vs
               ==> tw(c i x) = c (SUC i) (tw x)) /\
        (!i x. 0 < i /\ i < n /\ x IN group_carrier vs
               ==> c i (m p0 q x) = m p0 q (c i x))
        ==> module_trace r (vs,e) (\x. tw(m p q x)) =
            if p = q then module_trace r (vs,e) (\x. tw(m p0 p0 x))
            else ring_0 r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[endomorphism_matrix_units] THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fin"; "bas"; "fd"; "mh"; "mr"; "ms"; "ht"; "n0"; "pd"; "qd";
    "p0d"; "ch"; "c0n"; "ctw"; "ccom"] THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2
   (LABEL_TAC "ta") (CONJUNCTS_THEN2 (LABEL_TAC "tm") (LABEL_TAC "ty")))) THEN
  MAP_EVERY (fun t ->
    SUBGOAL_THEN t ASSUME_TAC THENL
     [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
   [`module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) p p0)`;
    `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) p0 q)`;
    `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) p0 p0)`;
    `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) p q)`] THEN
  (* trace(tw m_pq) = trace(m_p0q tw m_pp0) *)
  SUBGOAL_THEN
   `module_trace r (vs,(e:A->B->B)) (\x:B. (tw:B->B) ((m:K->K->B->B) p q x)) =
    module_trace r (vs,e) (\x. m p0 q (tw (m p p0 x)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `module_trace r (vs,(e:A->B->B))
        (\x:B. (tw:B->B) ((m:K->K->B->B) p p0 (m p0 q x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "mr" (MP_TAC o SPECL
       [`p:K`; `p0:K`; `p0:K`; `q:K`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      TRACE_INST_TAC "ty"
       [`\x:B. (tw:B->B) ((m:K->K->B->B) p p0 x)`; `(m:K->K->B->B) p0 q`] THEN
      REFL_TAC];
    ALL_TAC] THEN
  (* Around the cycle. *)
  SUBGOAL_THEN
   `!i. 0 < i /\ i <= n
        ==> module_trace r (vs,(e:A->B->B))
              (\x:B. (m:K->K->B->B) p0 q ((tw:B->B) (m p p0 x))) =
            module_trace r (vs,e) (\x. m p0 q ((c:num->B->B) i (tw x)))`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT_REFL] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `i < n /\ i <= n /\
      module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((c:num->B->B) i) /\
      module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((c:num->B->B) (SUC i))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        ASM_ARITH_TAC;
        USE_THEN "ch" MATCH_MP_TAC THEN ASM_ARITH_TAC;
        USE_THEN "ch" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `i = 0` THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "ctw" (MP_TAC o SPECL [`0`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "c0n" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      UNDISCH_THEN `i = 0` SUBST_ALL_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `module_trace r (vs,(e:A->B->B))
        (\x:B. (c:num->B->B) i ((m:K->K->B->B) p0 q ((tw:B->B) x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "ccom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; MODULE_CARRIER_TAC];
      ALL_TAC] THEN
    TRACE_INST_TAC "ty"
     [`(c:num->B->B) i`; `\x:B. (m:K->K->B->B) p0 q ((tw:B->B) x)`] THEN
    MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "ctw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `module_trace r (vs,(e:A->B->B))
      (\x:B. if (q:K) = p then (m:K->K->B->B) p0 p0 ((tw:B->B) x)
             else group_id vs)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(tw:B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    USE_THEN "c0n" (MP_TAC o SPEC `(tw:B->B) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    USE_THEN "mr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `p:K = q` THENL
   [UNDISCH_THEN `p:K = q` SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    TRACE_INST_TAC "ty" [`(m:K->K->B->B) p0 p0`; `tw:B->B`] THEN REFL_TAC;
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `b:B->bool`]
      MODULE_TRACE_ZERO) THEN
    ASM_REWRITE_TAC[FST]]);;

let MODULE_TRACE_MATRIX_UNITS_COMBINATION = prove
 (`!r vs (e:A->B->B) b (d:K->bool) m h a t.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) h /\
        t IN ring_carrier r /\
        (!p q. p IN d /\ q IN d
               ==> module_trace r (vs,e) (\x. h(m p q x)) =
                   if p = q then t else ring_0 r) /\
        (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r)
        ==> module_trace r (vs,e)
              (\x. h(group_sum vs d
                       (\p. group_sum vs d (\q. e (a p q) (m p q x))))) =
            ring_mul r (ring_sum r d (\p. a p p)) t /\
            module_trace r (vs,e) h = ring_mul r (ring_of_num r (CARD d)) t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[endomorphism_matrix_units] THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fin"; "bas"; "fd"; "mh"; "mr"; "ms"; "hh"; "tk"; "tr"; "ak"] THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `module_trace r (vs,(e:A->B->B))
        (\x:B. group_sum vs d
                 (\p:K. group_sum vs d
                          (\q:K. e (a p q)
                                   ((h:B->B) ((m:K->K->B->B) p q x)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `h:B->B`; `d:K->bool`;
        `\p:K. group_sum vs d
                 (\q:K. (e:A->B->B) (a p q) ((m:K->K->B->B) p q x))`]
       MODULE_ENDOMORPHISM_GROUP_SUM) THEN
      ASM_REWRITE_TAC[GROUP_SUM] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `h:B->B`; `d:K->bool`;
        `\q:K. (e:A->B->B) (a (p:K) q) ((m:K->K->B->B) p q x)`]
       MODULE_ENDOMORPHISM_GROUP_SUM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `q:K` THEN DISCH_TAC THEN MODULE_CARRIER_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "hh" (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; MODULE_CARRIER_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
      `\(p:K) (q:K) (x:B). (h:B->B) ((m:K->K->B->B) p q x)`; `a:K->K->A`]
     MODULE_TRACE_GROUP_SUM_SMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MODULE_ENDOMORPHISM_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r d (\p:K. ring_mul r ((a:K->K->A) p p) t)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_sum r d
          (\q:K. if q = p then ring_mul r ((a:K->K->A) p p) t
                 else ring_0 r)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "tr" (MP_TAC o SPECL [`p:K`; `q:K`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_CASES_TAC `q:K = p` THENL
         [UNDISCH_THEN `q:K = p` SUBST_ALL_TAC THEN REWRITE_TAC[];
          GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
          ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RZERO]];
        REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[RING_MUL]];
      MP_TAC(ISPECL
       [`r:A ring`; `\p:K. (a:K->K->A) p p`; `t:A`; `d:K->bool`]
       RING_SUM_RMUL) THEN
      ASM_SIMP_TAC[]];
    TRANS_TAC EQ_TRANS
     `module_trace r (vs,(e:A->B->B))
        (\x:B. group_sum vs d (\p:K. (h:B->B) ((m:K->K->B->B) p p x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "ms" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `h:B->B`; `d:K->bool`;
        `\p:K. (m:K->K->B->B) p p x`]
       MODULE_ENDOMORPHISM_GROUP_SUM) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `p:K` THEN DISCH_TAC THEN MODULE_CARRIER_TAC;
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(vs:B group,e:A->B->B)`;
      `\(p:K) (x:B). (h:B->B) ((m:K->K->B->B) p p x)`;
      `d:K->bool`; `b:B->bool`] MODULE_TRACE_GROUP_SUM) THEN
    ASM_REWRITE_TAC[FST] THEN ANTS_TAC THENL
     [X_GEN_TAC `p:K` THEN DISCH_TAC THEN MODULE_ENDOMORPHISM_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_sum r d (\p:K. t:A)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "tr" (MP_TAC o SPECL [`p:K`; `p:K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      MATCH_MP_TAC RING_SUM_CONST THEN ASM_REWRITE_TAC[]]]);;

let MODULE_TRACE_TWISTED_CYCLIC = prove
 (`!r vs (e:A->B->B) b (d:K->bool) m n tw a f.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) tw /\ ~(n = 0) /\
        (!p q. p IN d /\ q IN d
               ==> ?c. (!i. i <= n
                            ==> module_homomorphism r ((vs,e),(vs,e)) (c i)) /\
                       (!x. x IN group_carrier vs
                            ==> c 0 x = m p q x /\ c n x = m p q x) /\
                       (!i x. i < n /\ x IN group_carrier vs
                              ==> tw(c i x) = c (SUC i) (tw x)) /\
                       (!i p' q' x.
                            0 < i /\ i < n /\ p' IN d /\ q' IN d /\
                            x IN group_carrier vs
                            ==> c i (m p' q' x) = m p' q' (c i x))) /\
        (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r) /\
        (!x. x IN group_carrier vs
             ==> f x = group_sum vs d
                         (\p. group_sum vs d (\q. e (a p q) (m p q x))))
        ==> ring_mul r (ring_of_num r (CARD b))
              (module_trace r (vs,e) (\x. tw(f x))) =
            ring_mul r (module_trace r (vs,e) tw) (module_trace r (vs,e) f)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fin"; "bas"; "mu"; "ht"; "n0"; "chain"; "ak"; "fv"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mr") (LABEL_TAC "ms")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tc" o CONJUNCT1) THEN
  (* The two traces as traces of explicit combinations. *)
  SUBGOAL_THEN
   `module_trace r (vs,(e:A->B->B)) (\x:B. (tw:B->B) ((f:B->B) x)) =
    module_trace r (vs,e)
      (\x. tw(group_sum vs d
                (\p:K. group_sum vs d
                         (\q:K. e (a p q) ((m:K->K->B->B) p q x))))) /\
    module_trace r (vs,(e:A->B->B)) (f:B->B) =
    module_trace r (vs,e)
      (\x. (\x:B. x)
           (group_sum vs d
                (\p:K. group_sum vs d
                         (\q:K. e (a p q) ((m:K->K->B->B) p q x)))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "fv" (MP_TAC o SPEC `x:B`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    REFL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `d:K->bool = {}` THENL
   [UNDISCH_THEN `d:K->bool = {}` SUBST_ALL_TAC THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    SUBGOAL_THEN
     `module_trace r (vs,(e:A->B->B)) (\x:B. (tw:B->B) (group_id vs)) =
      ring_0 r /\
      module_trace r (vs,(e:A->B->B)) (\x:B. group_id vs) = ring_0 r`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `b:B->bool`]
        MODULE_TRACE_ZERO) THEN
      ASM_REWRITE_TAC[FST] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ht" (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `b:B->bool`]
        MODULE_TRACE_ZERO) THEN
      ASM_REWRITE_TAC[FST];
      SUBGOAL_THEN
       `module_trace r (vs,(e:A->B->B)) (tw:B->B) IN ring_carrier r`
      ASSUME_TAC THENL
       [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `p0:K` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC
   `t:A = module_trace r (vs,(e:A->B->B))
            (\x:B. (tw:B->B) ((m:K->K->B->B) p0 p0 x))` THEN
  ABBREV_TAC
   `t':A = module_trace r (vs,(e:A->B->B)) ((m:K->K->B->B) p0 p0)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ (t':A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "t'"] THEN CONJ_TAC THEN
    USE_THEN "tc" MATCH_MP_TAC THEN MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
    `m:K->K->B->B`; `tw:B->B`; `a:K->K->A`; `t:A`]
   MODULE_TRACE_MATRIX_UNITS_COMBINATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    USE_THEN "chain" (MP_TAC o SPECL [`p:K`; `p0:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->B->B` STRIP_ASSUME_TAC) THEN
    EXPAND_TAC "t" THEN
    MATCH_MP_TAC MODULE_TRACE_TWISTED_MATRIX_UNIT THEN
    MAP_EVERY EXISTS_TAC [`b:B->bool`; `d:K->bool`; `n:num`;
                          `c:num->B->B`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
    `m:K->K->B->B`; `\x:B. x`; `a:K->K->A`; `t':A`]
   MODULE_TRACE_MATRIX_UNITS_COMBINATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((m:K->K->B->B) p p0)`
    ASSUME_TAC THENL
     [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
      `m:K->K->B->B`; `1`; `\x:B. x`; `\i:num. (m:K->K->B->B) p p0`;
      `p:K`; `q:K`; `p0:K`] MODULE_TRACE_TWISTED_MATRIX_UNIT) THEN
    REWRITE_TAC[ETA_AX] THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`;
                ARITH_RULE `0 < i /\ i < 1 <=> F`];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `b:B->bool`]
    MODULE_TRACE_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum r d (\p:K. (a:K->K->A) p p) IN ring_carrier r /\
    ring_of_num r (CARD(d:K->bool)):A IN ring_carrier r`
  MP_TAC THENL [REWRITE_TAC[RING_SUM; RING_OF_NUM]; ALL_TAC] THEN
  SPEC_TAC(`ring_of_num r (CARD(d:K->bool)):A`,`nd:A`) THEN
  SPEC_TAC(`ring_sum r d (\p:K. (a:K->K->A) p p)`,`sa:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN RING_ASSUM_TAC);;

let MODULE_TRACE_COMMUTING_MATRIX_UNITS = prove
 (`!r vs (e:A->B->B) b (d:K->bool) m h a f.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) h /\
        (!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                 ==> h(m p q x) = m p q (h x)) /\
        (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r) /\
        (!x. x IN group_carrier vs
             ==> f x = group_sum vs d
                         (\p. group_sum vs d (\q. e (a p q) (m p q x))))
        ==> ring_mul r (ring_of_num r (CARD b))
              (module_trace r (vs,e) (\x. h(f x))) =
            ring_mul r (module_trace r (vs,e) h) (module_trace r (vs,e) f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_TRACE_TWISTED_CYCLIC THEN
  MAP_EVERY EXISTS_TAC
   [`d:K->bool`; `m:K->K->B->B`; `1`; `a:K->K->A`] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
  EXISTS_TAC `\i:num. (m:K->K->B->B) p q` THEN REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [endomorphism_matrix_units]) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`;
                ARITH_RULE `0 < i /\ i < 1 <=> F`]]);;

(* ------------------------------------------------------------------------- *)
(* Stable submodules. A finite dimensional space with a set s of             *)
(* endomorphisms has a stable subspace on which s is irreducible (one with a *)
(* basis of least size); a subalgebra restricts to a subalgebra on a stable  *)
(* subspace.                                                                 *)
(* ------------------------------------------------------------------------- *)

let IRREDUCIBLE_ENDOMORPHISMS_SUBMODULE_EXISTS = prove
 (`!k vs (e:A->B->B) s.
        field k /\ module k (vs,e) /\ finitely_generated_module k (vs,e) /\
        ~trivial_group vs /\
        (!f. f IN s ==> module_homomorphism k ((vs,e),(vs,e)) f)
        ==> ?t. submodule k (vs,e) t /\
                (!f x. f IN s /\ x IN t ==> f x IN t) /\
                irreducible_endomorphisms k (subgroup_generated vs t,e) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\n. ?t b. submodule k (vs,(e:A->B->B)) t /\
              (!f x. f IN s /\ x IN t ==> f x IN t) /\
              ~(t = {group_id vs}) /\
              FINITE b /\ module_basis k (subgroup_generated vs t,e) b /\
              CARD b = n` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(b:B->bool)`; `group_carrier(vs:B group)`; `b:B->bool`] THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER; SUBGROUP_GENERATED_GROUP_CARRIER] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
      ASM_REWRITE_TAC[GSYM trivial_group]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:B->bool` (X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC))
   (LABEL_TAC "min"))) THEN
  EXISTS_TAC `t:B->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[irreducible_endomorphisms; trivial_group] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED;
               SUBMODULE_OF_SUBGROUP_GENERATED] THEN
  X_GEN_TAC `t':B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `t':B->bool = {group_id vs}` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `(vs:B group,e:A->B->B)`; `t':B->bool`;
                 `t':B->bool`] MODULE_DIMENSION_SUBMODULE_MONO) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; FST; SND] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated vs (t':B->bool)`;
                 `e:A->B->B`] FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':B->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `CARD(b':B->bool)`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`t':B->bool`; `b':B->bool`] THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && rand(concl th) = `n:num`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b':B->bool`;
                 `b:B->bool`] MODULE_INDEPENDENT_SPAN_PSUBSET_CARD) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `t':B->bool`;
                 `b':B->bool`] MODULE_BASIS_SUBMODULE) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `t:B->bool`;
                 `b:B->bool`] MODULE_BASIS_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[PSUBSET]);;

let ENDOMORPHISM_SUBALGEBRA_RESTRICTION = prove
 (`!r vs (e:A->B->B) l t.
        module r (vs,e) /\ endomorphism_subalgebra r (vs,e) l /\
        submodule r (vs,e) t /\ (!f x. f IN l /\ x IN t ==> f x IN t)
        ==> endomorphism_subalgebra r (subgroup_generated vs t,e)
              (IMAGE (RESTRICTION t) l)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated vs (t:B->bool)`;
                 `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA_IMAGE_RESTRICTION) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[MODULE_SUBMODULE];
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism (r:A ring)
        ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
    MP_TAC THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ALT] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED];
    EXISTS_TAC `RESTRICTION (group_carrier vs) (\x:B. x)` THEN
    LABEL_SIMP_TAC ["cl"] [] THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `h:B->B`] THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs)
                  (\x. group_mul vs ((f:B->B) x) (h x))` THEN
    LABEL_SIMP_TAC ["cl"] [] THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`c:A`; `f:B->B`] THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs)
                  (\x. (e:A->B->B) c ((f:B->B) x))` THEN
    LABEL_SIMP_TAC ["cl"] [] THEN ASM_SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`f:B->B`; `h:B->B`] THEN STRIP_TAC THEN
    EXISTS_TAC `RESTRICTION (group_carrier vs)
                  (\x. (f:B->B) ((h:B->B) x))` THEN
    LABEL_SIMP_TAC ["cl"] [] THEN ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* Linear combinations of matrix units that lie in a subalgebra lie in it.   *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_SUBALGEBRA_COMBINATION = prove
 (`!r vs (e:A->B->B) l (d:K->bool) (m:K->K->B->B) a.
        module r (vs,e) /\ endomorphism_subalgebra r (vs,e) l /\ FINITE d /\
        (!p q. p IN d /\ q IN d ==> m p q IN l) /\
        (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r)
        ==> RESTRICTION (group_carrier vs)
              (\x. group_sum vs d
                     (\p. group_sum vs d (\q. e (a p q) (m p q x)))) IN l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `RESTRICTION (group_carrier vs)
      (\x. group_sum vs d
             (\p:K. group_sum vs d
                      (\q:K. (e:A->B->B) (a p q) ((m:K->K->B->B) p q x)))) =
    RESTRICTION (group_carrier vs)
      (\x. group_sum vs d
             (\p. RESTRICTION (group_carrier vs)
                    (\x. group_sum vs d
                           (\q. RESTRICTION (group_carrier vs)
                                  (\x. e (a p q) (m p q x)) x)) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:B` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
    `\p:K. RESTRICTION (group_carrier vs)
             (\x. group_sum vs d
                    (\q:K. RESTRICTION (group_carrier vs)
                             (\x. (e:A->B->B) (a p q)
                                    ((m:K->K->B->B) p q x)) x))`;
    `d:K->bool`] ENDOMORPHISM_SUBALGEBRA_GROUP_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
    `\q:K. RESTRICTION (group_carrier vs)
             (\x. (e:A->B->B) (a (p:K) q) ((m:K->K->B->B) p q x))`;
    `d:K->bool`] ENDOMORPHISM_SUBALGEBRA_GROUP_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:K` THEN DISCH_TAC THEN
  USE_THEN "cl" (MP_TAC o SPECL [`(a:K->K->A) p q`; `(m:K->K->B->B) p q`] o
    el 5 o CONJUNCTS) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The standard matrix units of a finite basis: m p q maps q to p and the    *)
(* other basis vectors to 0. They are a system of matrix units and every     *)
(* endomorphism is a combination of them.                                    *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_MATRIX_UNITS_BASIS = prove
 (`!r vs (e:A->B->B) b.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b
        ==> ?m. endomorphism_matrix_units r (vs,e) b m /\
                (!p q w. p IN b /\ q IN b /\ w IN b
                         ==> m p q w = if w = q then p else group_id vs) /\
                (!f. module_homomorphism r ((vs,e),(vs,e)) f
                     ==> ?a. (!p q. p IN b /\ q IN b
                                    ==> a p q IN ring_carrier r) /\
                             !x. x IN group_carrier vs
                                 ==> f x =
                                     group_sum vs b
                                      (\p. group_sum vs b
                                            (\q. e (a p q) (m p q x))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP MODULE_BASIS_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    HOM_MODULE_MATRIX_UNITS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->B->B->B` (MP_TAC o CONJUNCT1)) THEN
  ASM_SIMP_TAC[IN_HOM_MODULE_ENDOMORPHISMS] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `!p q. p IN b /\ q IN b
            ==> module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
                  ((m:B->B->B->B) p q)`
    (LABEL_TAC "mh") THENL [SIMP_TAC[th]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!p q w. p IN b /\ q IN b /\ w IN b
              ==> (m:B->B->B->B) p q w = if w = q then p else group_id vs`
    (LABEL_TAC "mb") THENL [SIMP_TAC[th]; ALL_TAC]) THEN
  EXISTS_TAC `m:B->B->B->B` THEN
  SUBGOAL_THEN
   `!p q. p IN b /\ q IN b ==> (m:B->B->B->B) p q (group_id vs) = group_id vs`
  (LABEL_TAC "m0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mh" (MP_TAC o SPECL [`p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[endomorphism_matrix_units] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:B`; `q:B`; `p':B`; `q':B`; `x:B`] THEN
      STRIP_TAC THEN ASM_CASES_TAC `q:B = p'` THEN ASM_REWRITE_TAC[] THENL
       [UNDISCH_THEN `q:B = p'` (SUBST_ALL_TAC o SYM) THEN
        MP_TAC(ISPECL
         [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
          `\x:B. (m:B->B->B->B) p q (m q q' x)`; `(m:B->B->B->B) p q'`;
          `b:B->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [MODULE_ENDOMORPHISM_TAC;
            USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            X_GEN_TAC `w:B` THEN STRIP_TAC THEN
            LABEL_SIMP_TAC ["mb"] [] THEN
            COND_CASES_TAC THEN LABEL_SIMP_TAC ["mb"; "m0"] []];
          DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]];
        MP_TAC(ISPECL
         [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
          `\x:B. (m:B->B->B->B) p q (m p' q' x)`;
          `\x:B. group_id (vs:B group)`;
          `b:B->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [MODULE_ENDOMORPHISM_TAC;
            MODULE_ENDOMORPHISM_TAC;
            X_GEN_TAC `w:B` THEN STRIP_TAC THEN
            LABEL_SIMP_TAC ["mb"] [] THEN
            COND_CASES_TAC THEN LABEL_SIMP_TAC ["mb"; "m0"] [] THEN
            ASM_MESON_TAC[]];
          DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
        `\x:B. group_sum vs b (\p. (m:B->B->B->B) p p x)`; `\x:B. x`;
        `b:B->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [MODULE_ENDOMORPHISM_TAC; ALL_TAC] THEN
        X_GEN_TAC `w:B` THEN STRIP_TAC THEN
        TRANS_TAC EQ_TRANS
         `group_sum vs b (\p:B. if p = w then w else group_id vs)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN LABEL_SIMP_TAC ["mb"] [] THEN
          GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[]];
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[]]];
    USE_THEN "mb" ACCEPT_TAC;
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!q:B. q IN b
            ==> ?c. (!p. p IN b ==> c p IN ring_carrier r) /\
                    (f:B->B) q = group_sum vs b (\p. (e:A->B->B) (c p) p)`
    MP_TAC THENL
     [X_GEN_TAC `q:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(vs:B group,e:A->B->B)`; `b:B->bool`;
                     `(f:B->B) q`] MODULE_BASIS_COORDINATES) THEN
      ASM_REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
      MODULE_CARRIER_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->B->A` (LABEL_TAC "co")) THEN
    EXISTS_TAC `\(p:B) (q:B). (c:B->B->A) q p` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!p q:B. p IN b /\ q IN b ==> (c:B->B->A) q p IN ring_carrier r`
    (LABEL_TAC "ck") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "co" (MP_TAC o SPEC `q:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "ck" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `vs:B group`; `e:A->B->B`;
      `f:B->B`;
      `\x:B. group_sum vs b
               (\p:B. group_sum vs b
                        (\q:B. (e:A->B->B) ((c:B->B->A) q p)
                                 ((m:B->B->B->B) p q x)))`;
      `b:B->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MODULE_ENDOMORPHISM_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:B` THEN STRIP_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `w:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `group_sum vs b
        (\q:B. if q = w then (e:A->B->B) ((c:B->B->A) w p) p
               else group_id vs)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN LABEL_SIMP_TAC ["mb"] [] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
      USE_THEN "ck" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[] THEN
      MODULE_CARRIER_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A subalgebra l of End(V), V finite dimensional over an algebraically      *)
(* closed field, such that V is irreducible under l together with a set s of *)
(* endomorphisms that commute with l, is a full matrix algebra: it is        *)
(* spanned by a system of matrix units. Proof: on a stable subspace t on     *)
(* which l is irreducible, l restricts onto End(t) (Burnside); an element of *)
(* l that vanishes on t vanishes everywhere, since the vectors killed by all *)
(* such elements form a subspace stable under l and s; so the standard       *)
(* matrix units of a basis of t lift to l with their relations.              *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_SUBALGEBRA_MATRIX_UNITS = prove
 (`!k vs (e:A->B->B) l s.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\
        endomorphism_subalgebra k (vs,e) l /\
        (!h. h IN s ==> module_homomorphism k ((vs,e),(vs,e)) h) /\
        (!f h x. f IN l /\ h IN s /\ x IN group_carrier vs
                 ==> f(h x) = h(f x)) /\
        irreducible_endomorphisms k (vs,e) (l UNION s)
        ==> ?(d:B->bool) m.
                  endomorphism_matrix_units k (vs,e) d m /\ ~(d = {}) /\
                  (!p q. p IN d /\ q IN d ==> m p q IN l) /\
                  (!f. f IN l
                       ==> ?a. (!p q. p IN d /\ q IN d
                                      ==> a p q IN ring_carrier k) /\
                               !x. x IN group_carrier vs
                                   ==> f x =
                                       group_sum vs d
                                        (\p. group_sum vs d
                                              (\q. e (a p q) (m p q x))))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC ["ac"; "mod"; "fg"; "sub"; "sh"; "com"; "irr"] THEN
  USE_THEN "ac" (LABEL_TAC "fld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  USE_THEN "irr" (fun th ->
    let th' = GEN_REWRITE_RULE I [irreducible_endomorphisms] th in
    LABEL_TAC "nt" (CONJUNCT1 th') THEN LABEL_TAC "irr2" (CONJUNCT2 th')) THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l
             ==> module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) f`
  (LABEL_TAC "lh") THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l
             ==> (!y. y IN group_carrier vs ==> f y IN group_carrier vs) /\
                 f(group_id vs) = group_id vs /\
                 (!y. y IN group_carrier vs
                      ==> f(group_inv vs y) = group_inv vs (f y)) /\
                 (!y y'. y IN group_carrier vs /\ y' IN group_carrier vs
                         ==> f(group_mul vs y y') =
                             group_mul vs (f y) (f y')) /\
                 (!a y. a IN ring_carrier k /\ y IN group_carrier vs
                        ==> f((e:A->B->B) a y) = e a (f y))`
  (LABEL_TAC "fa") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "lh" (MP_TAC o SPEC `f:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* A stable subspace t on which l is irreducible. *)
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    IRREDUCIBLE_ENDOMORPHISMS_SUBMODULE_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "lh" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "ts")
   (CONJUNCTS_THEN2 (LABEL_TAC "tst") (LABEL_TAC "tirr")))) THEN
  USE_THEN "ts" (LABEL_TAC "tsg" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "ts" (LABEL_TAC "tc" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  USE_THEN "tsg" (LABEL_TAC "tcar" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN `module k (subgroup_generated vs (t:B->bool),(e:A->B->B))`
  (LABEL_TAC "tmod") THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(t:B->bool = {group_id vs})` (LABEL_TAC "tnz") THENL
   [USE_THEN "tirr" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [irreducible_endomorphisms]) THEN
    ASM_REWRITE_TAC[trivial_group; CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module k
      (subgroup_generated vs (t:B->bool),(e:A->B->B))`
  (LABEL_TAC "tfg") THENL
   [MP_TAC(ISPECL [`k:A ring`; `(vs:B group,e:A->B->B)`; `t:B->bool`;
                   `t:B->bool`] MODULE_DIMENSION_SUBMODULE_MONO) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; FST; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* Burnside on t. *)
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated vs (t:B->bool)`; `e:A->B->B`;
    `IMAGE (RESTRICTION (t:B->bool)) (l:(B->B)->bool)`]
   BURNSIDE_THEOREM_ENDOMORPHISMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ENDOMORPHISM_SUBALGEBRA_RESTRICTION THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `subgroup_generated vs (t:B->bool)`; `e:A->B->B`;
        `l:(B->B)->bool`] IRREDUCIBLE_ENDOMORPHISMS_IMAGE_RESTRICTION) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "bur")] THEN
  (* A basis of t and its matrix units. *)
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated vs (t:B->bool)`;
                 `e:A->B->B`] FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated vs (t:B->bool)`;
                 `e:A->B->B`; `d:B->bool`]
    ENDOMORPHISM_MATRIX_UNITS_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:B->B->B->B` (CONJUNCTS_THEN2
   (MP_TAC o GEN_REWRITE_RULE I [endomorphism_matrix_units])
   (LABEL_TAC "sp0" o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h0") (CONJUNCTS_THEN2
   (LABEL_TAC "r0") (LABEL_TAC "s0"))) THEN
  SUBGOAL_THEN
   `!p q y:B. p IN d /\ q IN d /\ y IN t ==> (m0:B->B->B->B) p q y IN t`
  (LABEL_TAC "h0t") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "h0" (MP_TAC o SPECL [`p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o
      MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* Lift the units to l. *)
  SUBGOAL_THEN
   `!p q:B. p IN d /\ q IN d
            ==> ?f:B->B. f IN l /\ !y. y IN t ==> f y = (m0:B->B->B->B) p q y`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `subgroup_generated vs (t:B->bool)`; `e:A->B->B`;
      `subgroup_generated vs (t:B->bool)`; `e:A->B->B`;
      `(m0:B->B->B->B) p q`] IN_HOM_MODULE_RESTRICTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "h0" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "bur" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[IN_IMAGE; RESTRICTION_EXTENSION] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:B->B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->B->B->B` (LABEL_TAC "ml")) THEN
  SUBGOAL_THEN `!p q:B. p IN d /\ q IN d ==> (m:B->B->B->B) p q IN l`
  (LABEL_TAC "mil") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ml" (MP_TAC o SPECL [`p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q y:B. p IN d /\ q IN d /\ y IN t
              ==> (m:B->B->B->B) p q y = (m0:B->B->B->B) p q y`
  (LABEL_TAC "mv") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ml" (MP_TAC o SPECL [`p:B`; `q:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ml" (K ALL_TAC) THEN
  (* An element of l that vanishes on t vanishes. *)
  SUBGOAL_THEN
   `!f:B->B. f IN l /\ (!y. y IN t ==> f y = group_id vs)
             ==> !x. x IN group_carrier vs ==> f x = group_id vs`
  (LABEL_TAC "ann") THENL
   [USE_THEN "irr2" (MP_TAC o SPEC
     `{x:B | x IN group_carrier vs /\
             !f:B->B. f IN l /\ (!y. y IN t ==> f y = group_id vs)
                      ==> f x = group_id vs}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
        REPEAT CONJ_TAC THENL
         [SIMP_TAC[];
          REWRITE_TAC[GROUP_ID];
          LABEL_SIMP_TAC ["fa"] [];
          X_GEN_TAC `x:B` THEN STRIP_TAC THEN
          ASM_SIMP_TAC[GROUP_INV] THEN
          X_GEN_TAC `f:B->B` THEN
          DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th) THEN
                               ASSUME_TAC(CONJUNCT1 th)) THEN
          LABEL_SIMP_TAC ["fa"] [GROUP_INV_ID];
          MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
          ASM_SIMP_TAC[GROUP_MUL] THEN
          X_GEN_TAC `f:B->B` THEN
          DISCH_THEN(fun th ->
            REPEAT(FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
            ASSUME_TAC(CONJUNCT1 th)) THEN
          LABEL_SIMP_TAC ["fa"] [GROUP_MUL_LID; GROUP_ID];
          MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
          CONJ_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC] THEN
          X_GEN_TAC `f:B->B` THEN
          DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th) THEN
                               ASSUME_TAC(CONJUNCT1 th)) THEN
          USE_THEN "mod" (fun th ->
            LABEL_SIMP_TAC ["fa"] [MATCH_MP MODULE_SMUL_ID th])];
        REWRITE_TAC[IN_ELIM_THM; IN_UNION] THEN
        MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xk"))) THENL
         [CONJ_TAC THENL [LABEL_SIMP_TAC ["fa"] []; ALL_TAC] THEN
          X_GEN_TAC `f:B->B` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fk")) THEN
          REMOVE_THEN "xk" (MP_TAC o SPEC
           `RESTRICTION (group_carrier vs) (\x. (f:B->B) ((h:B->B) x))`) THEN
          ASM_REWRITE_TAC[RESTRICTION] THEN DISCH_THEN MATCH_MP_TAC THEN
          CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
          X_GEN_TAC `y:B` THEN DISCH_TAC THEN
          LABEL_SIMP_TAC ["tc"] [] THEN
          USE_THEN "fk" MATCH_MP_TAC THEN
          USE_THEN "tst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN
           `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) (h:B->B)`
          (STRIP_ASSUME_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THENL
           [USE_THEN "sh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
          USE_THEN "com" (MP_TAC o SPECL [`f:B->B`; `h:B->B`; `x:B`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          REMOVE_THEN "xk" (MP_TAC o SPEC `f:B->B`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
      USE_THEN "tnz" MP_TAC THEN
      REWRITE_TAC[CONTRAPOS_THM; EXTENSION; IN_ELIM_THM; IN_SING] THEN
      DISCH_TAC THEN X_GEN_TAC `y:B` THEN EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        LABEL_SIMP_TAC ["tc"] [] THEN SIMP_TAC[] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN
        USE_THEN "tsg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
        REWRITE_TAC[]];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1 f2:B->B. f1 IN l /\ f2 IN l /\ (!y. y IN t ==> f1 y = f2 y)
                 ==> !x. x IN group_carrier vs ==> f1 x = f2 x`
  (LABEL_TAC "fai") THENL
   [MAP_EVERY X_GEN_TAC [`f1:B->B`; `f2:B->B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq"))) THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "ann" (MP_TAC o SPEC
     `RESTRICTION (group_carrier vs)
        (\x. group_mul vs ((f1:B->B) x)
               (RESTRICTION (group_carrier vs)
                  (\x. group_inv vs ((f2:B->B) x)) x))`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      LABEL_SIMP_TAC ["tc"; "eq"] [RESTRICTION] THEN
      MATCH_MP_TAC GROUP_MUL_RINV THEN
      LABEL_SIMP_TAC ["tc"; "fa"] [];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
      ASM_REWRITE_TAC[RESTRICTION; GSYM group_div] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN
      LABEL_SIMP_TAC ["fa"] []];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`d:B->bool`; `m:B->B->B->B`] THEN
  ASM_REWRITE_TAC[endomorphism_matrix_units] THEN
  SUBGOAL_THEN
   `!p q y:B. p IN d /\ q IN d /\ y IN t ==> (m:B->B->B->B) p q y IN t`
  (LABEL_TAC "mt") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mv" (MP_TAC o SPECL [`p:B`; `q:B`; `y:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "h0t" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "lh" MATCH_MP_TAC THEN
    USE_THEN "mil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:B`; `q:B`; `p':B`; `q':B`; `x:B`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `q:B = p'` THENL
     [UNDISCH_THEN `q:B = p'` SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
      MAP_EVERY (fun t ->
        SUBGOAL_THEN t ASSUME_TAC THENL
         [USE_THEN "mil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
       [`(m:B->B->B->B) p p' IN l`; `(m:B->B->B->B) p' q' IN l`;
        `(m:B->B->B->B) p q' IN l`] THEN
      USE_THEN "fai" (MP_TAC o SPECL
       [`RESTRICTION (group_carrier vs)
           (\x. (m:B->B->B->B) p p' ((m:B->B->B->B) p' q' x))`;
        `(m:B->B->B->B) p q'`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        LABEL_SIMP_TAC ["tc"; "mv"; "h0t"; "r0"] [RESTRICTION];
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[RESTRICTION]];
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY (fun t ->
        SUBGOAL_THEN t ASSUME_TAC THENL
         [USE_THEN "mil" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
       [`(m:B->B->B->B) p q IN l`; `(m:B->B->B->B) p' q' IN l`] THEN
      USE_THEN "fai" (MP_TAC o SPECL
       [`RESTRICTION (group_carrier vs)
           (\x. (m:B->B->B->B) p q ((m:B->B->B->B) p' q' x))`;
        `RESTRICTION (group_carrier vs) (\x:B. group_id (vs:B group))`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] [ETA_AX]; ALL_TAC] THEN
        CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
        X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        LABEL_SIMP_TAC ["tc"; "mv"; "h0t"; "r0"] [RESTRICTION];
        DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[RESTRICTION]]];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "fai" (MP_TAC o SPECL
     [`RESTRICTION (group_carrier vs)
         (\x. group_sum vs d (\p. (m:B->B->B->B) p p x))`;
      `RESTRICTION (group_carrier vs) (\x:B. x)`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
          `\p:B. (m:B->B->B->B) p p`; `d:B->bool`]
         ENDOMORPHISM_SUBALGEBRA_GROUP_SUM) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      LABEL_SIMP_TAC ["tc"] [RESTRICTION] THEN
      TRANS_TAC EQ_TRANS
       `group_sum (subgroup_generated vs t) d
          (\p:B. (m0:B->B->B->B) p p y)` THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `group_sum vs d (\p:B. (m0:B->B->B->B) p p y)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN USE_THEN "mv" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
          ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [USE_THEN "mod" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
            REPEAT STRIP_TAC THEN USE_THEN "h0t" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[]]];
        USE_THEN "s0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[RESTRICTION]];
    DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "tnz" MP_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "s0" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS);
                  CONJUNCT2 SUBGROUP_GENERATED] THEN
      DISCH_THEN(ACCEPT_TAC o SYM);
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "tsg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN REWRITE_TAC[]];
    X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    USE_THEN "sp0" (MP_TAC o SPEC `RESTRICTION (t:B->bool) (f:B->B)`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `subgroup_generated vs (t:B->bool)`; `e:A->B->B`;
        `RESTRICTION (t:B->bool) (f:B->B)`] IN_HOM_MODULE_ENDOMORPHISMS) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "bur" (SUBST1_TAC o SYM) THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `f:B->B` THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B->B->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "fv")) THEN
    CONJ_TAC THENL [USE_THEN "ak" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "fai" (MP_TAC o SPECL
     [`f:B->B`;
      `RESTRICTION (group_carrier vs)
         (\x. group_sum vs d
                (\p. group_sum vs d
                       (\q. (e:A->B->B) (a p q)
                              ((m:B->B->B->B) p q x))))`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ENDOMORPHISM_SUBALGEBRA_COMBINATION THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      LABEL_SIMP_TAC ["tc"] [RESTRICTION] THEN
      USE_THEN "fv" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[RESTRICTION]] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `abelian_group (vs:B group)` ASSUME_TAC THENL
       [USE_THEN "mod" (ACCEPT_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!p q:B. p IN d /\ q IN d
                ==> (e:A->B->B) (a p q) ((m0:B->B->B->B) p q y) IN t`
      (LABEL_TAC "et") THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `t:B->bool`]
          SUBMODULE_CLOSED) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
        LABEL_SIMP_TAC ["ak"; "h0t"] [];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `group_sum vs d
          (\p:B. group_sum (subgroup_generated vs t) d
                   (\q:B. (e:A->B->B) (a p q) ((m0:B->B->B->B) p q y)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
        MP_TAC(ISPECL
         [`subgroup_generated vs (t:B->bool)`; `d:B->bool`;
          `\q:B. (e:A->B->B) (a (p:B) q) ((m0:B->B->B->B) p q y)`]
         GROUP_SUM) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `group_sum vs d
          (\q:B. (e:A->B->B) (a (p:B) q) ((m0:B->B->B->B) p q y))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUBGROUP_GENERATED THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        USE_THEN "et" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:B` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        USE_THEN "mv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[RESTRICTION]]]);;

(* ------------------------------------------------------------------------- *)
(* Skolem-Noether for a matrix algebra. Computations with a system of        *)
(* matrix units m: the coefficient a p q of a combination f is read off by   *)
(* m s p o f o m q t = a p q m s t; hence two systems m, m' with the same    *)
(* index set, each in the span of the other, are conjugate by an element of  *)
(* the span: with m_oa m'_oo m_bo = kap m_oo, kap not 0,                     *)
(*   u = sum_p m'_po m_bp,   u' = kap^-1 sum_p m_pa m'_op                    *)
(* are inverse to each other and m'_pq u = u m_pq.                           *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_GROUP_SUM_SMUL = prove
 (`!r vs (e:A->B->B) h (d:K->bool) a (z:K->K->B).
        module r (vs,e) /\ module_homomorphism r ((vs,e),(vs,e)) h /\
        FINITE d /\
        (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r) /\
        (!p q. p IN d /\ q IN d ==> z p q IN group_carrier vs)
        ==> h(group_sum vs d (\p. group_sum vs d (\q. e (a p q) (z p q)))) =
            group_sum vs d (\p. group_sum vs d (\q. e (a p q) (h(z p q))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `h:B->B`; `d:K->bool`;
    `\p:K. group_sum vs d (\q:K. (e:A->B->B) (a p q) ((z:K->K->B) p q))`]
   MODULE_ENDOMORPHISM_GROUP_SUM) THEN
  ASM_REWRITE_TAC[GROUP_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `h:B->B`; `d:K->bool`;
    `\q:K. (e:A->B->B) (a (p:K) q) ((z:K->K->B) p q)`]
   MODULE_ENDOMORPHISM_GROUP_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `q:K` THEN DISCH_TAC THEN MODULE_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_SIMP_TAC[]);;

let ENDOMORPHISM_MATRIX_UNITS_NONZERO = prove
 (`!r vs (e:A->B->B) (d:K->bool) m.
        module r (vs,e) /\ ~trivial_group vs /\
        endomorphism_matrix_units r (vs,e) d m
        ==> ~(d = {}) /\
            !p. p IN d
                ==> ?x. x IN group_carrier vs /\ ~(m p p x = group_id vs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[endomorphism_matrix_units] THEN
  LABEL_CONJUNCTS_TAC ["mod"; "nt"; "fd"; "mh"; "mr"; "ms"] THEN
  CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "nt" MP_TAC THEN
    REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "ms" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "z" o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
  USE_THEN "nt" MP_TAC THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; SUBSET; IN_SING] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  USE_THEN "ms" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `q:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  USE_THEN "mr" (MP_TAC o SPECL [`q:K`; `p:K`; `p:K`; `q:K`; `x:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(m:K->K->B->B) p q x = group_id vs` SUBST1_TAC THENL
   [USE_THEN "mr" (MP_TAC o SPECL [`p:K`; `p:K`; `p:K`; `q:K`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN USE_THEN "z" MATCH_MP_TAC THEN
    MODULE_CARRIER_TAC;
    USE_THEN "mh" (MP_TAC o SPECL [`q:K`; `p:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    SIMP_TAC[]]);;

let ENDOMORPHISM_MATRIX_UNITS_LEFT = prove
 (`!r vs (e:A->B->B) (d:K->bool) m p q t z.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        p IN d /\ q IN d /\ t IN d /\
        (!i. i IN d ==> z i IN group_carrier vs)
        ==> m p q (group_sum vs d (\i. m i t (z i))) = m p t (z q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[endomorphism_matrix_units] THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fd"; "mh"; "mr"; "ms"; "pd"; "qd"; "td"; "zc"] THEN
  SUBGOAL_THEN
   `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((m:K->K->B->B) p q)`
  ASSUME_TAC THENL
   [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `(m:K->K->B->B) p q`;
    `d:K->bool`; `\i:K. (m:K->K->B->B) i t ((z:K->B) i)`]
   MODULE_ENDOMORPHISM_GROUP_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:K->B) i IN group_carrier vs` ASSUME_TAC THENL
     [USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MODULE_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum vs d
      (\i:K. if i = q then (m:K->K->B->B) p t ((z:K->B) q)
             else group_id vs)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "mr" (MP_TAC o SPECL
     [`p:K`; `q:K`; `i:K`; `t:K`; `(z:K->B) i`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "zc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:K->B) q IN group_carrier vs` ASSUME_TAC THENL
     [USE_THEN "zc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MODULE_CARRIER_TAC]);;

let ENDOMORPHISM_MATRIX_UNITS_RIGHT = prove
 (`!r vs (e:A->B->B) (d:K->bool) m (h:K->B->B) p q t x.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        (!i. i IN d ==> module_homomorphism r ((vs,e),(vs,e)) (h i)) /\
        p IN d /\ q IN d /\ t IN d /\ x IN group_carrier vs
        ==> group_sum vs d (\i. h i (m t i (m p q x))) = h p (m t q x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[endomorphism_matrix_units] THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fd"; "mh"; "mr"; "ms"; "hh"; "pd"; "qd"; "td"; "xc"] THEN
  TRANS_TAC EQ_TRANS
   `group_sum vs d
      (\i:K. if i = p then (h:K->B->B) p ((m:K->K->B->B) t q x)
             else group_id vs)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "mr" (MP_TAC o SPECL [`t:K`; `i:K`; `p:K`; `q:K`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "hh" (MP_TAC o SPEC `i:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
    SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((h:K->B->B) p) /\
      module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((m:K->K->B->B) t q)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "hh" MATCH_MP_TAC; USE_THEN "mh" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      MODULE_CARRIER_TAC]]);;

let ENDOMORPHISM_MATRIX_UNITS_COEFFICIENT = prove
 (`!r vs (e:A->B->B) (d:K->bool) m f a s p q t x.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        (!i j. i IN d /\ j IN d ==> a i j IN ring_carrier r) /\
        (!x. x IN group_carrier vs
             ==> f x = group_sum vs d
                         (\i. group_sum vs d (\j. e (a i j) (m i j x)))) /\
        s IN d /\ p IN d /\ q IN d /\ t IN d /\ x IN group_carrier vs
        ==> m s p (f(m q t x)) = e (a p q) (m s t x)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "mu"; "ak"; "fv"; "sd"; "pd"; "qd"; "td"; "xc"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mr") (LABEL_TAC "ms")))) THEN
  SUBGOAL_THEN
   `!i j:K. i IN d /\ j IN d
            ==> module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
                  ((m:K->K->B->B) i j)`
  ASSUME_TAC THENL [USE_THEN "mh" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m:K->K->B->B) q t x IN group_carrier vs` ASSUME_TAC THENL
   [MODULE_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->B) ((m:K->K->B->B) q t x) =
    group_sum vs d (\i:K. (e:A->B->B) (a i q) (m i t x))`
  SUBST1_TAC THENL
   [USE_THEN "fv" (MP_TAC o SPEC `(m:K->K->B->B) q t x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `group_sum vs d
        (\j:K. if j = q then (e:A->B->B) (a (i:K) q) ((m:K->K->B->B) i t x)
               else group_id vs)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "mr" (MP_TAC o SPECL [`i:K`; `j:K`; `q:K`; `t:K`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
      USE_THEN "ak" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(a:K->K->A) i q IN ring_carrier r` ASSUME_TAC THENL
       [USE_THEN "ak" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MODULE_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:K. i IN d ==> (a:K->K->A) i q IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ak" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `(m:K->K->B->B) s p`;
    `d:K->bool`; `\i:K. (e:A->B->B) (a i (q:K)) ((m:K->K->B->B) i t x)`]
   MODULE_ENDOMORPHISM_GROUP_SUM) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN MODULE_CARRIER_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `group_sum vs d
      (\i:K. if i = p then (e:A->B->B) (a p (q:K)) ((m:K->K->B->B) s t x)
             else group_id vs)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(m:K->K->B->B) s p ((e:A->B->B) (a (i:K) (q:K)) (m i t x)) =
      e (a i q) (m s p (m i t x))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
          ((m:K->K->B->B) s p)`
      (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; MODULE_CARRIER_TAC];
      ALL_TAC] THEN
    USE_THEN "mr" (MP_TAC o SPECL [`s:K`; `p:K`; `i:K`; `t:K`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_ID th)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC GROUP_SUM_DELTA THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:K->K->A) p q IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MODULE_CARRIER_TAC]);;

let MODULE_ENDOMORPHISM_SMUL = prove
 (`!r vs (e:A->B->B) h c y.
        module_homomorphism r ((vs,e),(vs,e)) h /\
        c IN ring_carrier r /\ y IN group_carrier vs
        ==> h(e c y) = e c (h y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let ENDOMORPHISM_MATRIX_UNITS_CONJUGATE = prove
 (`!k vs (e:A->B->B) (d:K->bool) m m'.
        field k /\ module k (vs,e) /\ ~trivial_group vs /\
        endomorphism_matrix_units k (vs,e) d m /\
        endomorphism_matrix_units k (vs,e) d m' /\
        (!p q. p IN d /\ q IN d
               ==> ?a. (!i j. i IN d /\ j IN d ==> a i j IN ring_carrier k) /\
                       !x. x IN group_carrier vs
                           ==> m' p q x =
                               group_sum vs d
                                (\i. group_sum vs d
                                      (\j. e (a i j) (m i j x)))) /\
        (!p q. p IN d /\ q IN d
               ==> ?a. (!i j. i IN d /\ j IN d ==> a i j IN ring_carrier k) /\
                       !x. x IN group_carrier vs
                           ==> m p q x =
                               group_sum vs d
                                (\i. group_sum vs d
                                      (\j. e (a i j) (m' i j x))))
        ==> ?p0 a b c u u'.
               p0 IN d /\ a IN d /\ b IN d /\ c IN ring_carrier k /\
               u = (\x. group_sum vs d (\p. m' p p0 (m b p x))) /\
               u' = (\x. e c (group_sum vs d (\p. m p a (m' p0 p x)))) /\
               (!x. x IN group_carrier vs ==> u(u' x) = x /\ u'(u x) = x) /\
               (!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                        ==> m' p q (u x) = u(m p q x))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC ["fld"; "mod"; "nt"; "mu"; "mu'"; "sp"; "sp'"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mr") (LABEL_TAC "ms")))) THEN
  USE_THEN "mu'" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "nh") (CONJUNCTS_THEN2 (LABEL_TAC "nr") (LABEL_TAC "ns")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
                 `m:K->K->B->B`] ENDOMORPHISM_MATRIX_UNITS_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `p0:K` o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY])
   (LABEL_TAC "mnz")) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
                 `m':K->K->B->B`] ENDOMORPHISM_MATRIX_UNITS_NONZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "nnz" o CONJUNCT2) THEN
  USE_THEN "nnz" (MP_TAC o SPEC `p0:K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  USE_THEN "sp" (MP_TAC o SPECL [`p0:K`; `p0:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:K->K->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "phk") (LABEL_TAC "phv"))) THEN
  SUBGOAL_THEN
   `?a b:K. a IN d /\ b IN d /\ ~((ph:K->K->A) a b = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "allz" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`]) THEN
    UNDISCH_TAC `~((m':K->K->B->B) p0 p0 x0 = group_id vs)` THEN
    REWRITE_TAC[] THEN
    USE_THEN "phv" (MP_TAC o SPEC `x0:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ_ID THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "allz" (MP_TAC o SPECL [`i:K`; `j:K`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL th)) THEN
    MODULE_CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `kap:A = (ph:K->K->A) a b` THEN
  SUBGOAL_THEN `(kap:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "kap" THEN USE_THEN "phk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p x:B. p IN d /\ x IN group_carrier vs
            ==> (m:K->K->B->B) p a ((m':K->K->B->B) p0 p0 (m b p x)) =
                (e:A->B->B) kap (m p p x)`
  (LABEL_TAC "ki") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "kap" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`; `m:K->K->B->B`;
      `(m':K->K->B->B) p0 p0`; `ph:K->K->A`; `p:K`; `a:K`; `b:K`; `p:K`;
      `x:B`] ENDOMORPHISM_MATRIX_UNITS_COEFFICIENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "phk" ACCEPT_TAC; USE_THEN "phv" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "sp'" (MP_TAC o SPECL [`b:K`; `a:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:K->K->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "psk") (LABEL_TAC "psv"))) THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier vs
          ==> (m':K->K->B->B) p0 p0 ((m:K->K->B->B) b a (m' p0 p0 y)) =
              (e:A->B->B) (ps p0 p0) (m' p0 p0 y)`
  (LABEL_TAC "k3") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`; `m':K->K->B->B`;
      `(m:K->K->B->B) b a`; `ps:K->K->A`; `p0:K`; `p0:K`; `p0:K`; `p0:K`;
      `y:B`] ENDOMORPHISM_MATRIX_UNITS_COEFFICIENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [USE_THEN "psk" ACCEPT_TAC; USE_THEN "psv" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ps:K->K->A) p0 p0 IN ring_carrier k` ASSUME_TAC THENL
   [USE_THEN "psk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun t ->
    SUBGOAL_THEN t ASSUME_TAC THENL
     [(USE_THEN "mh" MATCH_MP_TAC ORELSE USE_THEN "nh" MATCH_MP_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC])
   [`module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) p0 a)`;
    `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) b a)`;
    `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) b p0)`;
    `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
       ((m:K->K->B->B) p0 p0)`;
    `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
       ((m':K->K->B->B) p0 p0)`] THEN
  (* The coefficient ps p0 p0 is kap. *)
  SUBGOAL_THEN `(ps:K->K->A) p0 p0 = kap` (LABEL_TAC "pk") THENL
   [USE_THEN "mnz" (MP_TAC o SPEC `p0:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:B` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `y1:B = (m':K->K->B->B) p0 p0 ((m:K->K->B->B) b p0 w1)` THEN
    ABBREV_TAC `t1:B = (m:K->K->B->B) p0 a y1` THEN
    SUBGOAL_THEN `(y1:B) IN group_carrier vs` ASSUME_TAC THENL
     [EXPAND_TAC "y1" THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(t1:B) IN group_carrier vs` ASSUME_TAC THENL
     [EXPAND_TAC "t1" THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(t1:B = group_id vs)` ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["t1"; "y1"] THEN
      USE_THEN "ki" (MP_TAC o SPECL [`p0:K`; `w1:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `kap:A`;
                     `(m:K->K->B->B) p0 p0 w1`] FIELD_MODULE_SMUL_EQ_ID) THEN
      ASM_REWRITE_TAC[] THEN MODULE_CARRIER_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(m':K->K->B->B) p0 p0 y1 = y1` ASSUME_TAC THENL
     [EXPAND_TAC "y1" THEN
      USE_THEN "nr" (MP_TAC o SPECL
       [`p0:K`; `p0:K`; `p0:K`; `p0:K`; `(m:K->K->B->B) b p0 w1`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MODULE_CARRIER_TAC; REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SMUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `t1:B`] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(m:K->K->B->B) p0 a ((m':K->K->B->B) p0 p0 (m b a y1))` THEN
    CONJ_TAC THENL
     [USE_THEN "k3" (MP_TAC o SPEC `y1:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
      DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "t1" THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC MODULE_ENDOMORPHISM_SMUL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `vs:B group`] THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(m:K->K->B->B) b a y1 = m b p0 (m p0 a y1)`
      SUBST1_TAC THENL
       [USE_THEN "mr" (MP_TAC o SPECL
         [`b:K`; `p0:K`; `p0:K`; `a:K`; `y1:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ki" (MP_TAC o SPECL [`p0:K`; `t1:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN EXPAND_TAC "t1" THEN
      USE_THEN "mr" (MP_TAC o SPECL
       [`p0:K`; `p0:K`; `p0:K`; `a:K`; `y1:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
    ALL_TAC] THEN
  REMOVE_THEN "pk" SUBST_ALL_TAC THEN
  ABBREV_TAC `c:A = ring_inv k kap` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_mul k c kap = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier vs ==> (e:A->B->B) c (e kap y) = y`
  (LABEL_TAC "ck") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mod" (fun th ->
      MP_TAC(SPECL [`c:A`; `kap:A`; `y:B`] (MATCH_MP MODULE_MUL_SMUL th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "mod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_1_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`p0:K`; `a:K`; `b:K`; `c:A`;
    `\x:B. group_sum vs d
             (\p:K. (m':K->K->B->B) p p0 ((m:K->K->B->B) b p x))`;
    `\x:B. (e:A->B->B) c
             (group_sum vs d
               (\p:K. (m:K->K->B->B) p a ((m':K->K->B->B) p0 p x)))`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!p q x:B. p IN d /\ q IN d /\ x IN group_carrier vs
              ==> (m':K->K->B->B) p q
                    (group_sum vs d (\i. m' i p0 ((m:K->K->B->B) b i x))) =
                  m' p p0 (m b q x)`
  (LABEL_TAC "va") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`; `m':K->K->B->B`;
      `p:K`; `q:K`; `p0:K`; `\i:K. (m:K->K->B->B) b i x`]
     ENDOMORPHISM_MATRIX_UNITS_LEFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q x:B. p IN d /\ q IN d /\ x IN group_carrier vs
              ==> group_sum vs d
                    (\i. (m':K->K->B->B) i p0
                           ((m:K->K->B->B) b i (m p q x))) =
                  m' p p0 (m b q x)`
  (LABEL_TAC "vb") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`; `m:K->K->B->B`;
      `\i:K. (m':K->K->B->B) i p0`; `p:K`; `q:K`; `b:K`; `x:B`]
     ENDOMORPHISM_MATRIX_UNITS_RIGHT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "nh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ABBREV_TAC
       `sx:B = group_sum vs d
                 (\q:K. (m:K->K->B->B) q a ((m':K->K->B->B) p0 q x))` THEN
      SUBGOAL_THEN `(sx:B) IN group_carrier vs` ASSUME_TAC THENL
       [EXPAND_TAC "sx" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `group_sum vs d (\p:K. (m':K->K->B->B) p p x)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        MAP_EVERY (fun t ->
          SUBGOAL_THEN t ASSUME_TAC THENL
           [(USE_THEN "mh" MATCH_MP_TAC ORELSE USE_THEN "nh" MATCH_MP_TAC)
            THEN ASM_REWRITE_TAC[];
            ALL_TAC])
         [`module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
             ((m:K->K->B->B) b p)`;
          `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
             ((m':K->K->B->B) p p0)`;
          `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
             ((m':K->K->B->B) p0 p)`] THEN
        SUBGOAL_THEN
         `(m:K->K->B->B) b p ((e:A->B->B) c sx) =
          e c (m b a ((m':K->K->B->B) p0 p x))`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL
           [`k:A ring`; `vs:B group`; `e:A->B->B`; `(m:K->K->B->B) b p`;
            `c:A`; `sx:B`] MODULE_ENDOMORPHISM_SMUL) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          AP_TERM_TAC THEN EXPAND_TAC "sx" THEN
          MP_TAC(ISPECL
           [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
            `m:K->K->B->B`; `b:K`; `p:K`; `a:K`;
            `\q:K. (m':K->K->B->B) p0 q x`]
           ENDOMORPHISM_MATRIX_UNITS_LEFT) THEN
          REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(m':K->K->B->B) p0 p x IN group_carrier vs /\
          (m:K->K->B->B) b a ((m':K->K->B->B) p0 p x) IN group_carrier vs`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
        MP_TAC(ISPECL
         [`k:A ring`; `vs:B group`; `e:A->B->B`; `(m':K->K->B->B) p p0`;
          `c:A`; `(m:K->K->B->B) b a ((m':K->K->B->B) p0 p x)`]
         MODULE_ENDOMORPHISM_SMUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        SUBGOAL_THEN
         `(m':K->K->B->B) p p0 ((m:K->K->B->B) b a (m' p0 p x)) =
          (e:A->B->B) kap (m' p p x)`
        SUBST1_TAC THENL
         [SUBGOAL_THEN
           `(m':K->K->B->B) p0 p0 ((m:K->K->B->B) b a (m' p0 p x)) =
            (e:A->B->B) kap (m' p0 p x)`
          ASSUME_TAC THENL
           [USE_THEN "k3" (MP_TAC o SPEC `(m':K->K->B->B) p0 p x`) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
            USE_THEN "nr" (MP_TAC o SPECL
             [`p0:K`; `p0:K`; `p0:K`; `p:K`; `x:B`]) THEN
            ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
            DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
            ALL_TAC] THEN
          USE_THEN "nr" (MP_TAC o SPECL
           [`p:K`; `p0:K`; `p0:K`; `p0:K`;
            `(m:K->K->B->B) b a ((m':K->K->B->B) p0 p x)`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL
           [`k:A ring`; `vs:B group`; `e:A->B->B`; `(m':K->K->B->B) p p0`;
            `kap:A`; `(m':K->K->B->B) p0 p x`] MODULE_ENDOMORPHISM_SMUL) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          AP_TERM_TAC THEN
          USE_THEN "nr" (MP_TAC o SPECL
           [`p:K`; `p0:K`; `p0:K`; `p:K`; `x:B`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
          USE_THEN "ck" MATCH_MP_TAC THEN MODULE_CARRIER_TAC];
        USE_THEN "ns" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SUBGOAL_THEN
       `group_sum vs d
          (\q:K. (m:K->K->B->B) q a
                   ((m':K->K->B->B) p0 q
                      (group_sum vs d (\i. m' i p0 (m b i x))))) =
        group_sum vs d (\q. (e:A->B->B) kap (m q q x))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "va" (MP_TAC o SPECL [`p0:K`; `q:K`; `x:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "ki" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `vs:B group`; `e:A->B->B`; `(e:A->B->B) kap`;
        `d:K->bool`; `\q:K. (m:K->K->B->B) q q x`]
       MODULE_ENDOMORPHISM_GROUP_SUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
        REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "ms" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ck" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:K`; `q:K`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "va" (MP_TAC o SPECL [`p:K`; `q:K`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "vb" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The normalizer of a matrix algebra. If l is spanned by a system of matrix *)
(* units and conjugation by an automorphism j of the space maps l into l,    *)
(* in both directions, then conjugation by j on l is conjugation by an       *)
(* invertible element u of l (Skolem-Noether for the automorphism f |-> j f  *)
(* j^-1 of l); so j = u c with c commuting with l.                           *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_SUBALGEBRA_NORMALIZER = prove
 (`!k vs (e:A->B->B) l (d:K->bool) m j j'.
        field k /\ module k (vs,e) /\
        endomorphism_subalgebra k (vs,e) l /\
        endomorphism_matrix_units k (vs,e) d m /\
        (!p q. p IN d /\ q IN d ==> m p q IN l) /\
        (!f. f IN l
             ==> ?a. (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier k) /\
                     !x. x IN group_carrier vs
                         ==> f x =
                             group_sum vs d
                              (\p. group_sum vs d
                                    (\q. e (a p q) (m p q x)))) /\
        module_homomorphism k ((vs,e),(vs,e)) j /\
        module_homomorphism k ((vs,e),(vs,e)) j' /\
        (!x. x IN group_carrier vs ==> j(j' x) = x /\ j'(j x) = x) /\
        (!f. f IN l
             ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x))) IN l) /\
        (!f. f IN l
             ==> RESTRICTION (group_carrier vs) (\x. j'(f(j x))) IN l)
        ==> ?u u'. u IN l /\ u' IN l /\
                   (!x. x IN group_carrier vs
                        ==> u(u' x) = x /\ u'(u x) = x) /\
                   (!f x. f IN l /\ x IN group_carrier vs
                          ==> j(f(j' x)) = u(f(u' x)))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["fld"; "mod"; "sub"; "mu"; "mil"; "span"; "hj"; "hj'"; "jj"; "nl";
    "nl'"] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`]
    ENDOMORPHISM_SUBALGEBRA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cl") THEN
  SUBGOAL_THEN
   `!f:B->B. f IN l
             ==> module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) f`
  (LABEL_TAC "lh") THENL [LABEL_SIMP_TAC ["cl"] []; ALL_TAC] THEN
  ASM_CASES_TAC `trivial_group(vs:B group)` THENL
   [SUBGOAL_THEN
     `!y z:B. y IN group_carrier vs /\ z IN group_carrier vs ==> y = z`
    (LABEL_TAC "one") THENL
     [FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [trivial_group]) THEN
      REWRITE_TAC[IN_SING] THEN MESON_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION (group_carrier vs) (\x:B. x)`;
      `RESTRICTION (group_carrier vs) (\x:B. x)`] THEN
    LABEL_SIMP_TAC ["cl"] [] THEN SIMP_TAC[RESTRICTION] THEN
    MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
    ASSUME_TAC THENL
     [USE_THEN "lh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "one" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MODULE_CARRIER_TAC;
    ALL_TAC] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mr") (LABEL_TAC "ms")))) THEN
  USE_THEN "hj" (LABEL_TAC "fj" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  ABBREV_TAC
   `m':K->K->B->B =
    \p q. RESTRICTION (group_carrier vs)
            (\x:B. (j:B->B) ((m:K->K->B->B) p q ((j':B->B) x)))` THEN
  SUBGOAL_THEN
   `!p q x:B. p IN d /\ q IN d /\ x IN group_carrier vs
              ==> (m':K->K->B->B) p q x =
                  (j:B->B) ((m:K->K->B->B) p q ((j':B->B) x))`
  (LABEL_TAC "mv'") THENL
   [EXPAND_TAC "m'" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `!p q:K. p IN d /\ q IN d ==> (m':K->K->B->B) p q IN l`
  (LABEL_TAC "ml'") THENL
   [EXPAND_TAC "m'" THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "nl" (MP_TAC o SPEC `(m:K->K->B->B) p q`) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "mil" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q:K. p IN d /\ q IN d
            ==> module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
                  ((m':K->K->B->B) p q)`
  (LABEL_TAC "nh") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "lh" MATCH_MP_TAC THEN
    USE_THEN "ml'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `endomorphism_matrix_units k (vs,(e:A->B->B)) d (m':K->K->B->B)`
  (LABEL_TAC "mu'") THENL
   [REWRITE_TAC[endomorphism_matrix_units] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:K`; `q:K`; `p':K`; `q':K`; `x:B`] THEN
      STRIP_TAC THEN
      MAP_EVERY (fun t ->
        SUBGOAL_THEN t ASSUME_TAC THENL
         [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
       [`module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
           ((m:K->K->B->B) p q)`;
        `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
           ((m:K->K->B->B) p' q')`;
        `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
           ((m:K->K->B->B) p q')`] THEN
      MAP_EVERY (fun t ->
        SUBGOAL_THEN t ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC])
       [`(j':B->B) x IN group_carrier vs`;
        `(m:K->K->B->B) p' q' ((j':B->B) x) IN group_carrier vs`;
        `(j:B->B) ((m:K->K->B->B) p' q' ((j':B->B) x)) IN group_carrier vs`]
      THEN
      INST_SUBST_TAC "mv'" [`p:K`; `q':K`; `x:B`] THEN
      INST_SUBST_TAC "mv'" [`p':K`; `q':K`; `x:B`] THEN
      USE_THEN "mv'" (MP_TAC o SPECL
       [`p:K`; `q:K`;
        `(j:B->B) ((m:K->K->B->B) p' q' ((j':B->B) x))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "jj" (MP_TAC o SPEC
       `(m:K->K->B->B) p' q' ((j':B->B) x)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      USE_THEN "mr" (MP_TAC o SPECL
       [`p:K`; `q:K`; `p':K`; `q':K`; `(j':B->B) x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "fj" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]);
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j':B->B) x IN group_carrier vs` ASSUME_TAC THENL
       [MODULE_CARRIER_TAC; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `group_sum vs d
          (\p:K. (j:B->B) ((m:K->K->B->B) p p ((j':B->B) x)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN USE_THEN "mv'" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `vs:B group`; `e:A->B->B`; `j:B->B`; `d:K->bool`;
        `\p:K. (m:K->K->B->B) p p ((j':B->B) x)`]
       MODULE_ENDOMORPHISM_GROUP_SUM) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "ms" (MP_TAC o SPEC `(j':B->B) x`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "jj" (MP_TAC o SPEC `x:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`; `m:K->K->B->B`;
    `m':K->K->B->B`] ENDOMORPHISM_MATRIX_UNITS_CONJUGATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
      USE_THEN "span" (MP_TAC o SPEC `(m':K->K->B->B) p q`) THEN
      ANTS_TAC THENL
       [USE_THEN "ml'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC
     `RESTRICTION (group_carrier vs)
        (\x:B. (j':B->B) ((m:K->K->B->B) p q ((j:B->B) x)))`) THEN
    ANTS_TAC THENL
     [USE_THEN "nl'" (MP_TAC o SPEC `(m:K->K->B->B) p q`) THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "mil" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:K->K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "gv")) THEN
    CONJ_TAC THENL [USE_THEN "ak" ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
        ((m:K->K->B->B) p q)`
    ASSUME_TAC THENL
     [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY (fun t ->
      SUBGOAL_THEN t ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC])
     [`(j':B->B) x IN group_carrier vs`;
      `(m:K->K->B->B) p q x IN group_carrier vs`] THEN
    SUBGOAL_THEN
     `(j:B->B) ((j':B->B) x) = x /\
      j (j' ((m:K->K->B->B) p q x)) = m p q x`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "jj" (MP_TAC o SPEC `x:B`);
        USE_THEN "jj" (MP_TAC o SPEC `(m:K->K->B->B) p q x`)] THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
      ALL_TAC] THEN
    USE_THEN "gv" (MP_TAC o SPEC `(j':B->B) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[RESTRICTION]] THEN
    DISCH_THEN(MP_TAC o AP_TERM `j:B->B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `j:B->B`; `d:K->bool`;
      `a:K->K->A`; `\(i:K) (i':K). (m:K->K->B->B) i i' ((j':B->B) x)`]
     MODULE_ENDOMORPHISM_GROUP_SUM_SMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i':K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "mv'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:K` (X_CHOOSE_THEN `a0:K`
   (X_CHOOSE_THEN `b0:K` (X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `u:B->B`
     (X_CHOOSE_THEN `u':B->B` MP_TAC)))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ud") (CONJUNCTS_THEN2 (LABEL_TAC "ud'")
       (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "int")))))))) THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) (u:B->B) /\
    module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) (u':B->B)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ud" SUBST1_TAC THEN USE_THEN "ud'" SUBST1_TAC THEN
    CONJ_TAC THEN MODULE_ENDOMORPHISM_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION (group_carrier vs) (u:B->B)`;
    `RESTRICTION (group_carrier vs) (u':B->B)`] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier vs
          ==> (u:B->B) x IN group_carrier vs /\
              (u':B->B) x IN group_carrier vs`
  (LABEL_TAC "uc") THENL
   [REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ud" SUBST1_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier vs)
        (\x:B. group_sum vs d
                 (\p:K. (m':K->K->B->B) p p0 ((m:K->K->B->B) b0 p x))) =
      RESTRICTION (group_carrier vs)
        (\x. group_sum vs d
               (\p. RESTRICTION (group_carrier vs)
                      (\x. m' p p0 (m b0 p x)) x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
      `\p:K. RESTRICTION (group_carrier vs)
               (\x:B. (m':K->K->B->B) p p0 ((m:K->K->B->B) b0 p x))`;
      `d:K->bool`] ENDOMORPHISM_SUBALGEBRA_GROUP_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:K` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPECL
     [`(m':K->K->B->B) p p0`; `(m:K->K->B->B) b0 p`] o last o CONJUNCTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "ml'" MATCH_MP_TAC; USE_THEN "mil" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "ud'" SUBST1_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION (group_carrier vs)
        (\x:B. (e:A->B->B) c
                (group_sum vs d
                  (\p:K. (m:K->K->B->B) p a0 ((m':K->K->B->B) p0 p x)))) =
      RESTRICTION (group_carrier vs)
        (\x. e c
              (RESTRICTION (group_carrier vs)
                 (\x. group_sum vs d
                        (\p. RESTRICTION (group_carrier vs)
                               (\x. m p a0 (m' p0 p x)) x)) x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "cl" (MP_TAC o SPECL
     [`c:A`;
      `RESTRICTION (group_carrier vs)
         (\x:B. group_sum vs d
                  (\p:K. RESTRICTION (group_carrier vs)
                           (\x. (m:K->K->B->B) p a0
                                  ((m':K->K->B->B) p0 p x)) x))`] o
      el 5 o CONJUNCTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `l:(B->B)->bool`;
      `\p:K. RESTRICTION (group_carrier vs)
               (\x:B. (m:K->K->B->B) p a0 ((m':K->K->B->B) p0 p x))`;
      `d:K->bool`] ENDOMORPHISM_SUBALGEBRA_GROUP_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:K` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPECL
     [`(m:K->K->B->B) p a0`; `(m':K->K->B->B) p0 p`] o last o CONJUNCTS) THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "mil" MATCH_MP_TAC; USE_THEN "ml'" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "ud" (K ALL_TAC) THEN REMOVE_THEN "ud'" (K ALL_TAC) THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "uc" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "ud" (K ALL_TAC) THEN REMOVE_THEN "ud'" (K ALL_TAC) THEN
    MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) (f:B->B)`
    ASSUME_TAC THENL
     [USE_THEN "lh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "uc" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `(f:B->B) ((u':B->B) x) IN group_carrier vs`
    ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "span" (MP_TAC o SPEC `f:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:K->K->A`
     (CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "fv"))) THEN
    (* f (j' (u y)) = j' (u (f y)) at y = u' x *)
    SUBGOAL_THEN
     `(f:B->B) ((j':B->B) ((u:B->B) ((u':B->B) x))) =
      j' (u (f (u' x)))`
    MP_TAC THENL
     [ABBREV_TAC `y:B = (u':B->B) x` THEN
      SUBGOAL_THEN
       `(u:B->B) y IN group_carrier vs /\
        (j':B->B) ((u:B->B) y) IN group_carrier vs`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
      INST_SUBST_TAC "fv" [`(j':B->B) ((u:B->B) y)`] THEN
      INST_SUBST_TAC "fv" [`y:B`] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `vs:B group`; `e:A->B->B`;
        `\z:B. (j':B->B) ((u:B->B) z)`; `d:K->bool`;
        `a:K->K->A`; `\(i:K) (i':K). (m:K->K->B->B) i i' y`]
       MODULE_ENDOMORPHISM_GROUP_SUM_SMUL) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MODULE_ENDOMORPHISM_TAC;
          REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i':K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      (* m i i' (j' (u y)) = j' (u (m i i' y)) *)
      SUBGOAL_THEN
       `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
          ((m:K->K->B->B) i i')`
      ASSUME_TAC THENL
       [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(m:K->K->B->B) i i' ((j':B->B) ((u:B->B) y)) IN group_carrier vs`
      ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC] THEN
      USE_THEN "int" (MP_TAC o SPECL [`i:K`; `i':K`; `y:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "mv'" (MP_TAC o SPECL [`i:K`; `i':K`; `(u:B->B) y`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `j':B->B`) THEN
      USE_THEN "jj" (MP_TAC o SPEC
       `(m:K->K->B->B) i i' ((j':B->B) ((u:B->B) y))`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "inv" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "jj" (MP_TAC o SPEC `(u:B->B) ((f:B->B) ((u':B->B) x))`) THEN
    ANTS_TAC THENL [MODULE_CARRIER_TAC; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Conjugates of a system of matrix units, and the corner of a system: for   *)
(* matrix units m and a subspace t stable under them and under a set s1 of   *)
(* endomorphisms commuting with them, if t has no proper nonzero subspace    *)
(* stable under the units and s1, then the corner {w in t | m p0 p0 w = w}   *)
(* has none stable under s1.                                                 *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_MATRIX_UNITS_CONJUGATION = prove
 (`!r vs (e:A->B->B) (d:K->bool) m j j'.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        module_homomorphism r ((vs,e),(vs,e)) j' /\
        (!x. x IN group_carrier vs ==> j(j' x) = x /\ j'(j x) = x)
        ==> endomorphism_matrix_units r (vs,e) d
              (\p q. RESTRICTION (group_carrier vs) (\x. j(m p q (j' x))))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC ["mod"; "mu"; "hj"; "hj'"; "jj"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mr") (LABEL_TAC "ms")))) THEN
  USE_THEN "hj" (LABEL_TAC "fj" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  REWRITE_TAC[endomorphism_matrix_units] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_ENDOMORPHISM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
    MODULE_ENDOMORPHISM_TAC;
    MAP_EVERY X_GEN_TAC [`p:K`; `q:K`; `p':K`; `q':K`; `x:B`] THEN
    STRIP_TAC THEN
    MAP_EVERY (fun t ->
      SUBGOAL_THEN t ASSUME_TAC THENL
       [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC])
     [`module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
         ((m:K->K->B->B) p q)`;
      `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
         ((m:K->K->B->B) p' q')`;
      `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
         ((m:K->K->B->B) p q')`] THEN
    MAP_EVERY (fun t ->
      SUBGOAL_THEN t ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC])
     [`(j':B->B) x IN group_carrier vs`;
      `(m:K->K->B->B) p' q' ((j':B->B) x) IN group_carrier vs`;
      `(j:B->B) ((m:K->K->B->B) p' q' ((j':B->B) x)) IN group_carrier vs`]
    THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "jj" (MP_TAC o SPEC `(m:K->K->B->B) p' q' ((j':B->B) x)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    INST_SUBST_TAC "mr" [`p:K`; `q:K`; `p':K`; `q':K`; `(j':B->B) x`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "fj" (fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]);
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j':B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `j:B->B`; `d:K->bool`;
      `\p:K. (m:K->K->B->B) p p ((j':B->B) x)`]
     MODULE_ENDOMORPHISM_GROUP_SUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MODULE_CARRIER_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    INST_SUBST_TAC "ms" [`(j':B->B) x`] THEN
    USE_THEN "jj" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

let ENDOMORPHISM_MATRIX_UNITS_CORNER = prove
 (`!r vs (e:A->B->B) (d:K->bool) m s1 t p0.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        p0 IN d /\
        (!h. h IN s1 ==> module_homomorphism r ((vs,e),(vs,e)) h) /\
        (!h p q x. h IN s1 /\ p IN d /\ q IN d /\ x IN group_carrier vs
                   ==> h(m p q x) = m p q (h x)) /\
        submodule r (vs,e) t /\
        (!p q x. p IN d /\ q IN d /\ x IN t ==> m p q x IN t) /\
        (!h x. h IN s1 /\ x IN t ==> h x IN t) /\
        (!u. submodule r (vs,e) u /\ u SUBSET t /\
             (!h x. h IN s1 /\ x IN u ==> h x IN u) /\
             (!p q x. p IN d /\ q IN d /\ x IN u ==> m p q x IN u)
             ==> u = {group_id vs} \/ u = t)
        ==> submodule r (vs,e) {w | w IN t /\ m p0 p0 w = w} /\
            (!h x. h IN s1 /\ x IN {w | w IN t /\ m p0 p0 w = w}
                   ==> h x IN {w | w IN t /\ m p0 p0 w = w}) /\
            (~(t = {group_id vs})
             ==> ~({w | w IN t /\ m p0 p0 w = w} = {group_id vs})) /\
            (!u. submodule r (vs,e) u /\
                 u SUBSET {w | w IN t /\ m p0 p0 w = w} /\
                 (!h x. h IN s1 /\ x IN u ==> h x IN u)
                 ==> u = {group_id vs} \/
                     u = {w | w IN t /\ m p0 p0 w = w})`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "mu"; "p0d"; "sh"; "sc"; "ts"; "tm"; "tst"; "irr"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd") (CONJUNCTS_THEN2
   (LABEL_TAC "mh") (CONJUNCTS_THEN2 (LABEL_TAC "mr") (LABEL_TAC "ms")))) THEN
  USE_THEN "ts" (LABEL_TAC "tc" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `t:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t0") (LABEL_TAC "tcl")) THEN
  SUBGOAL_THEN
   `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((m:K->K->B->B) p0 p0)`
  (LABEL_TAC "h00") THENL
   [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "h00" (LABEL_TAC "f00" o
    MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
  (* The corner is a submodule. *)
  SUBGOAL_THEN
   `submodule r (vs,(e:A->B->B)) {w:B | w IN t /\ (m:K->K->B->B) p0 p0 w = w}`
  (LABEL_TAC "ws") THENL
   [SUBGOAL_THEN
     `{w:B | w IN t /\ (m:K->K->B->B) p0 p0 w = w} =
      t INTER {x | x IN group_carrier vs /\ m p0 p0 x = x}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
      USE_THEN "tc" (fun th -> MESON_TAC[th]);
      MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`r:A ring`; `(vs:B group,e:A->B->B)`; `(vs:B group,e:A->B->B)`;
        `(m:K->K->B->B) p0 p0`; `\x:B. x`] SUBMODULE_EQUALIZER) THEN
      ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; FST]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "tst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "sc" (MP_TAC o SPECL [`h:B->B`; `p0:K`; `p0:K`; `x:B`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN
    SUBGOAL_THEN `?y:B. y IN t /\ ~(y = group_id vs)` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
      UNDISCH_TAC `~(t:B->bool = {group_id vs})` THEN
      REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `y:B` THEN
      EQ_TAC THENL
       [FIRST_ASSUM MATCH_ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN USE_THEN "t0" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier vs` ASSUME_TAC THENL
     [USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?p:K. p IN d /\ ~((m:K->K->B->B) p p y = group_id vs)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE
       [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
      UNDISCH_TAC `~(y:B = group_id vs)` THEN REWRITE_TAC[] THEN
      USE_THEN "ms" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      MATCH_MP_TAC GROUP_SUM_EQ_ID THEN REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `(m:K->K->B->B) p0 p y`) THEN
    MATCH_MP_TAC(TAUT `(a /\ b) /\ ~c ==> ((a /\ b <=> c) ==> F)`) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "tm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mr" (MP_TAC o SPECL
       [`p0:K`; `p0:K`; `p0:K`; `p:K`; `y:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      DISCH_TAC THEN
      UNDISCH_TAC `~((m:K->K->B->B) p p y = group_id vs)` THEN
      REWRITE_TAC[] THEN
      USE_THEN "mr" (MP_TAC o SPECL [`p:K`; `p0:K`; `p0:K`; `p:K`; `y:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
          ((m:K->K->B->B) p p0)`
      (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THENL
       [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    X_GEN_TAC `u:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "us") (CONJUNCTS_THEN2
     (LABEL_TAC "ut" o REWRITE_RULE[SUBSET; IN_ELIM_THM])
     (LABEL_TAC "ust"))) THEN
    MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `u:B->bool`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u0")
     (LABEL_TAC "ucl" o CONJUNCT2)) THEN
    (* y in t with all components m p0 p y in u *)
    USE_THEN "irr" (MP_TAC o SPEC
     `{y:B | y IN t /\ !p:K. p IN d ==> (m:K->K->B->B) p0 p y IN u}`) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
        SUBGOAL_THEN
         `!p:K. p IN d
                ==> (m:K->K->B->B) p0 p (group_id vs) = group_id vs /\
                    (!x. x IN group_carrier vs
                         ==> m p0 p (group_inv vs x) =
                             group_inv vs (m p0 p x)) /\
                    (!x y. x IN group_carrier vs /\ y IN group_carrier vs
                           ==> m p0 p (group_mul vs x y) =
                               group_mul vs (m p0 p x) (m p0 p y)) /\
                    (!a x. a IN ring_carrier r /\ x IN group_carrier vs
                           ==> m p0 p ((e:A->B->B) a x) = e a (m p0 p x))`
        (LABEL_TAC "fm") THENL
         [X_GEN_TAC `p:K` THEN DISCH_TAC THEN
          SUBGOAL_THEN
           `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
              ((m:K->K->B->B) p0 p)`
          (MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THENL
           [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "tc" (fun th -> SIMP_TAC[th]);
          USE_THEN "t0" ACCEPT_TAC;
          LABEL_SIMP_TAC ["fm"] [] THEN USE_THEN "u0" (fun th -> SIMP_TAC[th]);
          X_GEN_TAC `x:B` THEN STRIP_TAC THEN
          CONJ_TAC THENL [LABEL_SIMP_TAC ["tcl"] []; ALL_TAC] THEN
          X_GEN_TAC `p:K` THEN DISCH_TAC THEN
          LABEL_SIMP_TAC ["fm"; "tc"] [] THEN
          USE_THEN "ucl" (MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
          MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
          CONJ_TAC THENL [LABEL_SIMP_TAC ["tcl"] []; ALL_TAC] THEN
          X_GEN_TAC `p:K` THEN DISCH_TAC THEN
          LABEL_SIMP_TAC ["fm"; "tc"] [] THEN
          USE_THEN "ucl" (MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
          ASM_SIMP_TAC[];
          MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
          CONJ_TAC THENL [LABEL_SIMP_TAC ["tcl"] []; ALL_TAC] THEN
          X_GEN_TAC `p:K` THEN DISCH_TAC THEN
          LABEL_SIMP_TAC ["fm"; "tc"] [] THEN
          USE_THEN "ucl" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
          ASM_SIMP_TAC[]];
        SIMP_TAC[SUBSET; IN_ELIM_THM];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [USE_THEN "tst" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `p:K` THEN DISCH_TAC THEN
        USE_THEN "sc" (MP_TAC o SPECL [`h:B->B`; `p0:K`; `p:K`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        USE_THEN "ust" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [`q:K`; `q':K`; `x:B`] THEN STRIP_TAC THEN
        CONJ_TAC THENL
         [USE_THEN "tm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `p:K` THEN DISCH_TAC THEN
        USE_THEN "mr" (MP_TAC o SPECL
         [`p0:K`; `p:K`; `q:K`; `q':K`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        COND_CASES_TAC THENL
         [ASM_SIMP_TAC[]; USE_THEN "u0" ACCEPT_TAC]];
      ALL_TAC] THEN
    (* u is inside that set *)
    SUBGOAL_THEN
     `!y:B. y IN u
            ==> y IN t /\ !p:K. p IN d ==> (m:K->K->B->B) p0 p y IN u`
    (LABEL_TAC "sub") THENL
     [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
      USE_THEN "ut" (MP_TAC o SPEC `y:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
      USE_THEN "mr" (MP_TAC o SPECL
       [`p0:K`; `p:K`; `p0:K`; `p0:K`; `y:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]] THEN
      DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
       [USE_THEN "mr" (MP_TAC o SPECL
         [`p0:K`; `p0:K`; `p0:K`; `p0:K`; `y:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
        USE_THEN "u0" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN DISCH_TAC THEN
      DISJ1_TAC THEN X_GEN_TAC `y:B` THEN EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN USE_THEN "u0" ACCEPT_TAC];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN DISCH_TAC THEN
      DISJ2_TAC THEN X_GEN_TAC `w:B` THEN EQ_TAC THENL
       [USE_THEN "ut" (fun th -> SIMP_TAC[th]);
        STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `p0:K`) THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The joint corner of n commuting systems of matrix units m 0, .., m (n-1)  *)
(* with the same index set: if the space has no proper nonzero subspace      *)
(* stable under all the units and a set s of endomorphisms commuting with    *)
(* them, then the subspace of the vectors fixed by all m i p0 p0 is not zero *)
(* and has no proper nonzero subspace stable under s (induction on n with    *)
(* ENDOMORPHISM_MATRIX_UNITS_CORNER).                                        *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_MATRIX_UNITS_JOINT_CORNER = prove
 (`!r vs (e:A->B->B) (d:K->bool) (m:num->K->K->B->B) n s p0.
        module r (vs,e) /\ ~trivial_group vs /\ p0 IN d /\
        (!i. i < n ==> endomorphism_matrix_units r (vs,e) d (m i)) /\
        (!i i' p q p' q' x.
            i < n /\ i' < n /\ ~(i = i') /\ p IN d /\ q IN d /\
            p' IN d /\ q' IN d /\ x IN group_carrier vs
            ==> m i p q (m i' p' q' x) = m i' p' q' (m i p q x)) /\
        (!h. h IN s ==> module_homomorphism r ((vs,e),(vs,e)) h) /\
        (!h i p q x. h IN s /\ i < n /\ p IN d /\ q IN d /\
                     x IN group_carrier vs
                     ==> h(m i p q x) = m i p q (h x)) /\
        (!u. submodule r (vs,e) u /\
             (!h x. h IN s /\ x IN u ==> h x IN u) /\
             (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN u
                        ==> m i p q x IN u)
             ==> u = {group_id vs} \/ u = group_carrier vs)
        ==> submodule r (vs,e)
              {w | w IN group_carrier vs /\ !i. i < n ==> m i p0 p0 w = w} /\
            (!h x. h IN s /\
                   x IN {w | w IN group_carrier vs /\
                             !i. i < n ==> m i p0 p0 w = w}
                   ==> h x IN {w | w IN group_carrier vs /\
                                   !i. i < n ==> m i p0 p0 w = w}) /\
            ~({w | w IN group_carrier vs /\ !i. i < n ==> m i p0 p0 w = w} =
              {group_id vs}) /\
            (!u. submodule r (vs,e) u /\
                 u SUBSET {w | w IN group_carrier vs /\
                               !i. i < n ==> m i p0 p0 w = w} /\
                 (!h x. h IN s /\ x IN u ==> h x IN u)
                 ==> u = {group_id vs} \/
                     u = {w | w IN group_carrier vs /\
                              !i. i < n ==> m i p0 p0 w = w})`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "nt"; "p0d"; "mu"; "ecom"; "sh"; "scom"; "irr"] THEN
  SUBGOAL_THEN
   `!i p q. i < n /\ p IN d /\ q IN d
            ==> module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
                  ((m:num->K->K->B->B) i p q)`
  (LABEL_TAC "mh") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mu" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[endomorphism_matrix_units] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `wk = \k. {w:B | w IN group_carrier vs /\
                    !i. i < k ==> (m:num->K->K->B->B) i p0 p0 w = w}` THEN
  ABBREV_TAC
   `sk = \k. (s:(B->B)->bool) UNION
             {(m:num->K->K->B->B) i p q | i,p,q |
              k <= i /\ i < n /\ p IN d /\ q IN d}` THEN
  SUBGOAL_THEN
   `(!k h:B->B. h IN (sk:num->(B->B)->bool) k
                ==> h IN s \/
                    ?i p q. (k <= i /\ i < n /\ p IN d /\ q IN d) /\
                            h = (m:num->K->K->B->B) i p q) /\
    (!k h:B->B. h IN s ==> h IN (sk:num->(B->B)->bool) k) /\
    (!k i p q. k <= i /\ i < n /\ p IN d /\ q IN d
               ==> (m:num->K->K->B->B) i p q IN (sk:num->(B->B)->bool) k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "sk1") (CONJUNCTS_THEN2 (LABEL_TAC "sk2")
     (LABEL_TAC "sk3"))) THENL
   [EXPAND_TAC "sk" THEN REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k w:B. w IN (wk:num->B->bool) k
             ==> w IN group_carrier vs /\
                 !i. i < k ==> (m:num->K->K->B->B) i p0 p0 w = w) /\
    (!k w:B. w IN group_carrier vs /\
             (!i. i < k ==> (m:num->K->K->B->B) i p0 p0 w = w)
             ==> w IN (wk:num->B->bool) k)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wk1") (LABEL_TAC "wk2")) THENL
   [EXPAND_TAC "wk" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:B->B k. h IN (sk:num->(B->B)->bool) k
               ==> module_homomorphism r ((vs:B group,e:A->B->B),(vs,e)) h`
  (LABEL_TAC "skh") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "sk1" (MP_TAC o C MATCH_MP th)) THEN
    STRIP_TAC THENL
     [USE_THEN "sh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN USE_THEN "mh" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "mh" (K ALL_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `sk:num->(B->B)->bool`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `wk:num->B->bool`)) THEN
  SUBGOAL_THEN
   `!k. k <= n
        ==> submodule r (vs,(e:A->B->B)) ((wk:num->B->bool) k) /\
            (!h x. h IN (sk:num->(B->B)->bool) k /\ x IN wk k
                   ==> h x IN wk k) /\
            ~(wk k = {group_id vs}) /\
            (!u. submodule r (vs,e) u /\ u SUBSET wk k /\
                 (!h x. h IN sk k /\ x IN u ==> h x IN u)
                 ==> u = {group_id vs} \/ u = wk k)`
  (LABEL_TAC "inv") THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `(wk:num->B->bool) 0 = group_carrier vs` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `w:B` THEN EQ_TAC THENL
         [DISCH_THEN(fun th -> USE_THEN "wk1" (MP_TAC o C MATCH_MP th)) THEN
          SIMP_TAC[];
          DISCH_TAC THEN USE_THEN "wk2" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[LT]];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_CARRIER THEN USE_THEN "mod" ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN STRIP_TAC THEN
        USE_THEN "skh" (MP_TAC o SPECL [`h:B->B`; `0`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP MODULE_ENDOMORPHISM_GROUP_FACTS) THEN
        ASM_SIMP_TAC[];
        USE_THEN "nt" MP_TAC THEN REWRITE_TAC[trivial_group];
        X_GEN_TAC `u:B->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "ust"))) THEN
        USE_THEN "irr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN USE_THEN "ust" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN USE_THEN "sk2" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          REPEAT STRIP_TAC THEN USE_THEN "ust" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN USE_THEN "sk3" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[LE_0]]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `k < n /\ k <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ws") (CONJUNCTS_THEN2
     (LABEL_TAC "wst") (CONJUNCTS_THEN2 (LABEL_TAC "wnz")
       (LABEL_TAC "wirr")))) THEN
    SUBGOAL_THEN
     `!h:B->B. h IN (sk:num->(B->B)->bool) (SUC k) ==> h IN sk k`
    (LABEL_TAC "skm") THENL
     [GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "sk1" (MP_TAC o C MATCH_MP th)) THEN
      STRIP_TAC THENL
       [USE_THEN "sk2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN USE_THEN "sk3" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
      `(m:num->K->K->B->B) k`; `(sk:num->(B->B)->bool) (SUC k)`;
      `(wk:num->B->bool) k`; `p0:K`] ENDOMORPHISM_MATRIX_UNITS_CORNER) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "mod" ACCEPT_TAC;
        USE_THEN "mu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "p0d" ACCEPT_TAC;
        GEN_TAC THEN DISCH_TAC THEN USE_THEN "skh" MATCH_MP_TAC THEN
        EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`h:B->B`; `p:K`; `q:K`; `x:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (fun th -> USE_THEN "sk1" (MP_TAC o C MATCH_MP th))
         STRIP_ASSUME_TAC) THEN
        STRIP_TAC THENL
         [USE_THEN "scom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN USE_THEN "ecom" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
        USE_THEN "ws" ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`p:K`; `q:K`; `x:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (fun th -> USE_THEN "wk1" (STRIP_ASSUME_TAC o C MATCH_MP th)))) THEN
        USE_THEN "wk2" MATCH_MP_TAC THEN
        SUBGOAL_THEN
         `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
            ((m:num->K->K->B->B) k p q)`
        ASSUME_TAC THENL
         [USE_THEN "skh" MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN
          USE_THEN "sk3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
          ALL_TAC] THEN
        CONJ_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        USE_THEN "ecom" (MP_TAC o SPECL
         [`i:num`; `k:num`; `p0:K`; `p0:K`; `p:K`; `q:K`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "wst" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "skm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `u:B->bool` THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "us1") (LABEL_TAC "usm")))) THEN
        USE_THEN "wirr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN
        DISCH_THEN(CONJUNCTS_THEN2
         (fun th -> USE_THEN "sk1" (MP_TAC o C MATCH_MP th)) ASSUME_TAC) THEN
        STRIP_TAC THENL
         [USE_THEN "us1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "sk2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_CASES_TAC `i:num = k` THENL
           [ASM_REWRITE_TAC[] THEN USE_THEN "usm" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[];
            ASM_REWRITE_TAC[] THEN USE_THEN "us1" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[] THEN USE_THEN "sk3" MATCH_MP_TAC THEN
            ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{w:B | w IN (wk:num->B->bool) k /\
             (m:num->K->K->B->B) k p0 p0 w = w} = wk(SUC k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:B` THEN
      EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2
         (fun th -> USE_THEN "wk1" (STRIP_ASSUME_TAC o C MATCH_MP th))
         ASSUME_TAC) THEN
        USE_THEN "wk2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT] THEN
        ASM_SMT_TAC[];
        DISCH_THEN(fun th ->
          USE_THEN "wk1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
        CONJ_TAC THENL
         [USE_THEN "wk2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]];
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "inv" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
  SUBGOAL_THEN
   `(wk:num->B->bool) n =
    {w:B | w IN group_carrier vs /\
           !i. i < n ==> (m:num->K->K->B->B) i p0 p0 w = w}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:B` THEN EQ_TAC THENL
     [DISCH_THEN(fun th -> USE_THEN "wk1" (ACCEPT_TAC o C MATCH_MP th));
      DISCH_TAC THEN USE_THEN "wk2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "st")
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fin")))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "st" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "sk2" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `u:B->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "us1"))) THEN
    USE_THEN "fin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> USE_THEN "sk1" (MP_TAC o C MATCH_MP th)) ASSUME_TAC) THEN
    STRIP_TAC THENL
     [USE_THEN "us1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The trace of a cyclic permutation of n commuting matrix algebras.         *)
(* First for systems of matrix units m 0, .., m n (m n = m 0) with a map j   *)
(* that carries m i to m (i + 1): if the space is irreducible under the      *)
(* units and a set s of maps commuting with them and with j, and j^n is the  *)
(* scalar lam, then for f in the span of m 0                                 *)
(*   (CARD d)^(n - 1) trace(j o f) = c trace f,   c^n = lam.                 *)
(* Proof: trace(j o m 0 p q) = [p = q] t and trace(m 0 p q) = [p = q] t'     *)
(* by the rotation; on the joint corner W = {w | m i p0 p0 w = w, i < n}     *)
(* the map j is a scalar c (Schur), and with the projections                 *)
(* pp i = m i p0 p0 o .. o m 0 p0 p0: t = trace(j o pp i) for all i, t' =    *)
(* (CARD d)^i trace(pp i), and j o pp (n - 1) = c pp (n - 1).                *)
(* ------------------------------------------------------------------------- *)

let MODULE_TRACE_MATRIX_UNITS_IDEMPOTENT = prove
 (`!r vs (e:A->B->B) b (d:K->bool) m h p0.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\
        endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) h /\ p0 IN d /\
        (!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                 ==> h(m p q x) = m p q (h x))
        ==> module_trace r (vs,e) h =
            ring_mul r (ring_of_num r (CARD d))
                       (module_trace r (vs,e) (\x. h(m p0 p0 x)))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC ["mod"; "fin"; "bas"; "mu"; "hh"; "p0d"; "com"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(LABEL_TAC "mh" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((m:K->K->B->B) p0 p0)`
  ASSUME_TAC THENL
   [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
    `m:K->K->B->B`; `h:B->B`; `\(p:K) (q:K). ring_0 r:A`;
    `module_trace r (vs,(e:A->B->B))
       (\x:B. (h:B->B) ((m:K->K->B->B) p0 p0 x))`]
   MODULE_TRACE_MATRIX_UNITS_COMBINATION) THEN
  REWRITE_TAC[RING_0] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE THEN EXISTS_TAC `b:B->bool` THEN
      ASM_REWRITE_TAC[] THEN MODULE_ENDOMORPHISM_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((m:K->K->B->B) p p0)`
    ASSUME_TAC THENL
     [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
      `m:K->K->B->B`; `1`; `h:B->B`; `\i:num. (m:K->K->B->B) p p0`;
      `p:K`; `q:K`; `p0:K`]
     MODULE_TRACE_TWISTED_MATRIX_UNIT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "com" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      MATCH_MP_TAC(TAUT `~(a /\ b) ==> (a /\ b /\ c ==> d)`) THEN
      ARITH_TAC];
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

let ENDOMORPHISM_MATRIX_UNITS_JOINT_PROJECTION = prove
 (`!r vs (e:A->B->B) (d:K->bool) (m:num->K->K->B->B) n p0.
        module r (vs,e) /\ p0 IN d /\
        (!i. i < n ==> endomorphism_matrix_units r (vs,e) d (m i)) /\
        (!i i' p q p' q' x.
            i < n /\ i' < n /\ ~(i = i') /\ p IN d /\ q IN d /\
            p' IN d /\ q' IN d /\ x IN group_carrier vs
            ==> m i p q (m i' p' q' x) = m i' p' q' (m i p q x))
        ==> ?pp. (!x. pp 0 x = m 0 p0 p0 x) /\
                 (!i x. pp (SUC i) x = m (SUC i) p0 p0 (pp i x)) /\
                 (!i. i < n
                      ==> module_homomorphism r ((vs,e),(vs,e)) (pp i)) /\
                 (!i i' p q x.
                      i < i' /\ i' < n /\ p IN d /\ q IN d /\
                      x IN group_carrier vs
                      ==> pp i (m i' p q x) = m i' p q (pp i x)) /\
                 (!i i' x. i' <= i /\ i < n /\ x IN group_carrier vs
                           ==> m i' p0 p0 (pp i x) = pp i x)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC ["mod"; "p0d"; "mu"; "ecom"] THEN
  SUBGOAL_THEN
   `!i p q. i < n /\ p IN d /\ q IN d
            ==> module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
                  ((m:num->K->K->B->B) i p q)`
  (LABEL_TAC "mh") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mu" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[endomorphism_matrix_units] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i < n /\ x IN group_carrier vs
          ==> (m:num->K->K->B->B) i p0 p0 (m i p0 p0 x) = m i p0 p0 x`
  (LABEL_TAC "idem") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mu" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[endomorphism_matrix_units] THEN
    DISCH_THEN(MP_TAC o SPECL [`p0:K`; `p0:K`; `p0:K`; `p0:K`; `x:B`] o
      CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(pp 0 = (m:num->K->K->B->B) 0 p0 p0) /\
    (!i. pp (SUC i) = \x:B. m (SUC i) p0 p0 (pp i x))`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `pp:num->B->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pp0") (LABEL_TAC "pps")) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
              ((pp:num->B->B) i)`
  (LABEL_TAC "ph") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [DISCH_TAC THEN USE_THEN "pp0" SUBST1_TAC THEN
      USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
      USE_THEN "pps" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN
       `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
          ((pp:num->B->B) i) /\
        module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
          ((m:num->K->K->B->B) (SUC i) p0 p0)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "ih" MATCH_MP_TAC THEN ASM_ARITH_TAC;
          USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        MODULE_ENDOMORPHISM_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. SUC i < n /\ x IN group_carrier vs
          ==> (pp:num->B->B) i x IN group_carrier vs`
  (LABEL_TAC "pk") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
        ((pp:num->B->B) i)`
    ASSUME_TAC THENL
     [USE_THEN "ph" MATCH_MP_TAC THEN ASM_ARITH_TAC; MODULE_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i i' p q x.
        i < i' /\ i' < n /\ p IN d /\ q IN d /\ x IN group_carrier vs
        ==> (pp:num->B->B) i ((m:num->K->K->B->B) i' p q x) =
            m i' p q (pp i x)`
  (LABEL_TAC "pc") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "pp0" SUBST1_TAC THEN
      USE_THEN "ecom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
      MAP_EVERY X_GEN_TAC [`i':num`; `p:K`; `q:K`; `x:B`] THEN STRIP_TAC THEN
      USE_THEN "pps" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "ih" (MP_TAC o SPECL [`i':num`; `p:K`; `q:K`; `x:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN `(pp:num->B->B) i x IN group_carrier vs` ASSUME_TAC THENL
       [USE_THEN "pk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "ecom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i i' x. i' <= i /\ i < n /\ x IN group_carrier vs
             ==> (m:num->K->K->B->B) i' p0 p0 ((pp:num->B->B) i x) = pp i x`
  (LABEL_TAC "pf") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[LE] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "idem" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
      MAP_EVERY X_GEN_TAC [`i':num`; `x:B`] THEN STRIP_TAC THEN
      USE_THEN "pps" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(pp:num->B->B) i x IN group_carrier vs` ASSUME_TAC THENL
       [USE_THEN "pk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `i':num = SUC i` THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "idem" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ecom" (MP_TAC o SPECL
         [`i':num`; `SUC i`; `p0:K`; `p0:K`; `p0:K`; `p0:K`;
          `(pp:num->B->B) i x`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
        AP_TERM_TAC THEN USE_THEN "ih" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The traces along the projections pp i: each further idempotent divides    *)
(* the trace by CARD d, and it does not change the trace of j o pp i if j    *)
(* carries m i p0 p0 to m (i + 1) p0 p0.                                     *)

let MODULE_TRACE_JOINT_PROJECTION = prove
 (`!r vs (e:A->B->B) b (d:K->bool) (m:num->K->K->B->B) n p0 pp j.
        module r (vs,e) /\ FINITE b /\ module_basis r (vs,e) b /\ p0 IN d /\
        (!i. i < n ==> endomorphism_matrix_units r (vs,e) d (m i)) /\
        (!i x. pp (SUC i) x = m (SUC i) p0 p0 (pp i x)) /\
        (!i. i < n ==> module_homomorphism r ((vs,e),(vs,e)) (pp i)) /\
        (!i i' p q x.
             i < i' /\ i' < n /\ p IN d /\ q IN d /\ x IN group_carrier vs
             ==> pp i (m i' p q x) = m i' p q (pp i x)) /\
        (!i i' x. i' <= i /\ i < n /\ x IN group_carrier vs
                  ==> m i' p0 p0 (pp i x) = pp i x) /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        (!i x. SUC i < n /\ x IN group_carrier vs
               ==> j(m i p0 p0 x) = m (SUC i) p0 p0 (j x))
        ==> !i. i < n
                ==> module_trace r (vs,e) (pp 0) =
                    ring_mul r (ring_of_num r (CARD d EXP i))
                               (module_trace r (vs,e) (pp i)) /\
                    module_trace r (vs,e) (\x. j(pp i x)) =
                    module_trace r (vs,e) (\x. j(pp 0 x))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "fin"; "bas"; "p0d"; "mu"; "qs"; "ph"; "pc"; "pf"; "hj";
    "shift"] THEN
  MP_TAC(ISPECL [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc")
   (LABEL_TAC "ty" o last o CONJUNCTS)) THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[EXP; RING_OF_NUM_1] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
    USE_THEN "tc" MATCH_MP_TAC THEN USE_THEN "ph" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `i < n /\
    module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((pp:num->B->B) i) /\
    module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((pp:num->B->B) (SUC i)) /\
    module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((m:num->K->K->B->B) (SUC i) p0 p0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      USE_THEN "ph" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      USE_THEN "ph" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mu" (MP_TAC o SPEC `SUC i`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[endomorphism_matrix_units] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ih" MP_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
      `(m:num->K->K->B->B) (SUC i)`; `(pp:num->B->B) i`; `p0:K`]
     MODULE_TRACE_MATRIX_UNITS_IDEMPOTENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "mu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "pc" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `module_trace r (vs,(e:A->B->B))
        (\x:B. (pp:num->B->B) i ((m:num->K->K->B->B) (SUC i) p0 p0 x)) =
      module_trace r (vs,e) (pp (SUC i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "qs" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXP; RING_OF_NUM_MUL] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (a:A) c t.
          a IN ring_carrier r /\ c IN ring_carrier r /\ t IN ring_carrier r
          ==> ring_mul r c (ring_mul r a t) =
              ring_mul r (ring_mul r a c) t`) THEN
    REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "tc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS
     `module_trace r (vs,(e:A->B->B))
        (\x:B. (j:B->B) ((pp:num->B->B) i
                           ((m:num->K->K->B->B) (SUC i) p0 p0 x)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "qs" (fun th -> REWRITE_TAC[th]) THEN CONV_TAC SYM_CONV THEN
      USE_THEN "pc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ALL_TAC] THEN
    TRACE_INST_TAC "ty"
     [`\x:B. (j:B->B) ((pp:num->B->B) i x)`;
      `(m:num->K->K->B->B) (SUC i) p0 p0`] THEN
    MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(pp:num->B->B) i x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    USE_THEN "shift" (MP_TAC o SPECL [`i:num`; `(pp:num->B->B) i x`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN USE_THEN "pf" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LE_REFL]]);;

(* An endomorphism that maps a submodule into itself is an endomorphism of   *)
(* the submodule.                                                            *)

let MODULE_ENDOMORPHISM_SUBMODULE = prove
 (`!r vs (e:A->B->B) t f.
        submodule r (vs,e) t /\
        module_homomorphism r ((vs,e),(vs,e)) f /\
        (!x. x IN t ==> f x IN t)
        ==> module_homomorphism r
              ((subgroup_generated vs t,e),(subgroup_generated vs t,e)) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated vs (t:B->bool),(e:A->B->B))`;
    `(vs:B group,e:A->B->B)`; `t:B->bool`; `f:B->B`]
   MODULE_HOMOMORPHISM_INTO_SUBMODULE) THEN
  REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
               FORALL_IN_IMAGE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(vs:B group,e:A->B->B)`; `(vs:B group,e:A->B->B)`;
    `t:B->bool`; `f:B->B`] MODULE_HOMOMORPHISM_FROM_SUBMODULE) THEN
  ASM_REWRITE_TAC[FST; SND]);;

(* The scalar of j on the joint corner (Schur), and c^n = lam.               *)

let ENDOMORPHISM_MATRIX_UNITS_CYCLIC_SCALAR = prove
 (`!k vs (e:A->B->B) (d:K->bool) (m:num->K->K->B->B) n s j lam p0.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\ ~trivial_group vs /\
        ~(n = 0) /\ p0 IN d /\
        (!i. i <= n ==> endomorphism_matrix_units k (vs,e) d (m i)) /\
        (!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                 ==> m n p q x = m 0 p q x) /\
        (!i i' p q p' q' x.
            i < n /\ i' < n /\ ~(i = i') /\ p IN d /\ q IN d /\
            p' IN d /\ q' IN d /\ x IN group_carrier vs
            ==> m i p q (m i' p' q' x) = m i' p' q' (m i p q x)) /\
        (!h. h IN s ==> module_homomorphism k ((vs,e),(vs,e)) h) /\
        (!h i p q x. h IN s /\ i < n /\ p IN d /\ q IN d /\
                     x IN group_carrier vs
                     ==> h(m i p q x) = m i p q (h x)) /\
        (!u. submodule k (vs,e) u /\
             (!h x. h IN s /\ x IN u ==> h x IN u) /\
             (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN u
                        ==> m i p q x IN u)
             ==> u = {group_id vs} \/ u = group_carrier vs) /\
        module_homomorphism k ((vs,e),(vs,e)) j /\
        (!h x. h IN s /\ x IN group_carrier vs ==> j(h x) = h(j x)) /\
        (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN group_carrier vs
                   ==> j(m i p q x) = m (SUC i) p q (j x)) /\
        lam IN ring_carrier k /\
        (!x. x IN group_carrier vs ==> ITER n j x = e lam x)
        ==> ?c. c IN ring_carrier k /\ ring_pow k c n = lam /\
                !w. w IN group_carrier vs /\
                    (!i. i < n ==> m i p0 p0 w = w)
                    ==> j w = e c w`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ack"; "mod"; "fg"; "nt"; "n0"; "p0d"; "mu"; "wrap"; "ecom"; "sh";
    "scom"; "irr"; "hj"; "js"; "shift"; "lk"; "jn"] THEN
  USE_THEN "ack" (LABEL_TAC "fld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
    `m:num->K->K->B->B`; `n:num`; `s:(B->B)->bool`; `p0:K`]
   ENDOMORPHISM_MATRIX_UNITS_JOINT_CORNER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "mu" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `wc = {w:B | w IN group_carrier vs /\
                !i. i < n ==> (m:num->K->K->B->B) i p0 p0 w = w}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ws") (CONJUNCTS_THEN2
   (LABEL_TAC "wst") (CONJUNCTS_THEN2 (LABEL_TAC "wnz")
     (LABEL_TAC "wirr")))) THEN
  SUBGOAL_THEN
   `(!w:B. w IN wc
           ==> w IN group_carrier vs /\
               !i. i < n ==> (m:num->K->K->B->B) i p0 p0 w = w) /\
    (!w:B. w IN group_carrier vs /\
           (!i. i < n ==> (m:num->K->K->B->B) i p0 p0 w = w)
           ==> w IN wc)`
  (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")) THENL
   [EXPAND_TAC "wc" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `wc:B->bool`)) THEN
  SUBGOAL_THEN `!w:B. w IN wc ==> w IN group_carrier vs`
  (LABEL_TAC "wsub") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "w1" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* j maps the corner into itself. *)
  SUBGOAL_THEN `!w:B. w IN wc ==> (j:B->B) w IN wc` (LABEL_TAC "jw") THENL
   [X_GEN_TAC `w:B` THEN
    DISCH_THEN(fun th -> USE_THEN "w1" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wf")) THEN
    USE_THEN "w2" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(j:B->B) w IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `i':num` SUBST1_TAC)
     (SPEC `i:num` num_CASES) THEN
    DISCH_TAC THENL
     [USE_THEN "wrap" (MP_TAC o SPECL [`p0:K`; `p0:K`; `(j:B->B) w`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 < n /\ SUC(n - 1) = n`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sn")) THEN
      USE_THEN "shift" (MP_TAC o SPECL
       [`n - 1`; `p0:K`; `p0:K`; `w:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "sn" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      USE_THEN "wf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "shift" (MP_TAC o SPECL
       [`i':num`; `p0:K`; `p0:K`; `w:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN USE_THEN "wf" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* Schur's lemma on the corner. *)
  USE_THEN "ws" (LABEL_TAC "wsg" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  USE_THEN "wsg" (LABEL_TAC "wcar" o
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated vs (wc:B->bool)`; `e:A->B->B`;
    `s:(B->B)->bool`; `j:B->B`] SCHUR_LEMMA_ENDOMORPHISMS) THEN
  USE_THEN "wcar" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SUBMODULE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `(vs:B group,e:A->B->B)`; `wc:B->bool`;
                     `wc:B->bool`] MODULE_DIMENSION_SUBMODULE_MONO) THEN
      ASM_REWRITE_TAC[SUBSET_REFL; FST; SND] THEN SIMP_TAC[];
      REWRITE_TAC[irreducible_endomorphisms; trivial_group] THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED;
                   SUBMODULE_OF_SUBGROUP_GENERATED] THEN
      X_GEN_TAC `t:B->bool` THEN STRIP_TAC THEN
      USE_THEN "wirr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `h:B->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC MODULE_ENDOMORPHISM_SUBMODULE THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [USE_THEN "sh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "wst" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC MODULE_ENDOMORPHISM_SUBMODULE THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`h:B->B`; `x:B`] THEN STRIP_TAC THEN
      USE_THEN "js" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "jc"))) THEN
  EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `w:B` THEN STRIP_TAC THEN USE_THEN "jc" MATCH_MP_TAC THEN
    USE_THEN "w2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  (* c^n = lam, on a nonzero vector of the corner. *)
  SUBGOAL_THEN `?w:B. w IN wc /\ ~(w = group_id vs)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    USE_THEN "wnz" MP_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [FIRST_ASSUM MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN group_carrier vs` ASSUME_TAC THENL
   [USE_THEN "wsub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `ring_pow k (c:A) n`; `lam:A`;
    `w:B`] MODULE_SMUL_RCANCEL) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN MATCH_MP_TAC THEN
  USE_THEN "jn" (MP_TAC o SPEC `w:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`wc:B->bool`; `j:B->B`; `(e:A->B->B) c`] ITER_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "jc" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
    USE_THEN "jw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `w:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `c:A`; `w:B`]
    MODULE_ITER_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_ACCEPT_TAC);;

(* The key identity for one diagonal unit:                                   *)
(*   (CARD d)^(n - 1) trace(j o m 0 p0 p0) = c trace(m 0 p0 p0).             *)

let MODULE_TRACE_CYCLIC_MATRIX_UNITS_DIAGONAL = prove
 (`!k vs (e:A->B->B) (d:K->bool) (m:num->K->K->B->B) n s j lam p0.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\ ~trivial_group vs /\
        ~(n = 0) /\ p0 IN d /\
        (!i. i <= n ==> endomorphism_matrix_units k (vs,e) d (m i)) /\
        (!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                 ==> m n p q x = m 0 p q x) /\
        (!i i' p q p' q' x.
            i < n /\ i' < n /\ ~(i = i') /\ p IN d /\ q IN d /\
            p' IN d /\ q' IN d /\ x IN group_carrier vs
            ==> m i p q (m i' p' q' x) = m i' p' q' (m i p q x)) /\
        (!h. h IN s ==> module_homomorphism k ((vs,e),(vs,e)) h) /\
        (!h i p q x. h IN s /\ i < n /\ p IN d /\ q IN d /\
                     x IN group_carrier vs
                     ==> h(m i p q x) = m i p q (h x)) /\
        (!u. submodule k (vs,e) u /\
             (!h x. h IN s /\ x IN u ==> h x IN u) /\
             (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN u
                        ==> m i p q x IN u)
             ==> u = {group_id vs} \/ u = group_carrier vs) /\
        module_homomorphism k ((vs,e),(vs,e)) j /\
        (!h x. h IN s /\ x IN group_carrier vs ==> j(h x) = h(j x)) /\
        (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN group_carrier vs
                   ==> j(m i p q x) = m (SUC i) p q (j x)) /\
        lam IN ring_carrier k /\
        (!x. x IN group_carrier vs ==> ITER n j x = e lam x)
        ==> ?c. c IN ring_carrier k /\ ring_pow k c n = lam /\
                ring_mul k (ring_of_num k (CARD d EXP (n - 1)))
                  (module_trace k (vs,e) (\x. j(m 0 p0 p0 x))) =
                ring_mul k c (module_trace k (vs,e) (m 0 p0 p0))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ack"; "mod"; "fg"; "nt"; "n0"; "p0d"; "mu"; "wrap"; "ecom"; "sh";
    "scom"; "irr"; "hj"; "js"; "shift"; "lk"; "jn"] THEN
  USE_THEN "ack" (LABEL_TAC "fld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "fin") (LABEL_TAC "bas"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
    `m:num->K->K->B->B`; `n:num`; `s:(B->B)->bool`; `j:B->B`; `lam:A`;
    `p0:K`] ENDOMORPHISM_MATRIX_UNITS_CYCLIC_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ck") (CONJUNCTS_THEN2
   (LABEL_TAC "cn") (LABEL_TAC "jc"))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tc") (CONJUNCTS_THEN2
   (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "tm") (K ALL_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
    `m:num->K->K->B->B`; `n:num`; `p0:K`]
   ENDOMORPHISM_MATRIX_UNITS_JOINT_PROJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "mu" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pp:num->B->B` (CONJUNCTS_THEN2 (LABEL_TAC "q0")
   (CONJUNCTS_THEN2 (LABEL_TAC "qs") (CONJUNCTS_THEN2 (LABEL_TAC "ph")
     (CONJUNCTS_THEN2 (LABEL_TAC "pc") (LABEL_TAC "pf")))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
    `m:num->K->K->B->B`; `n:num`; `p0:K`; `pp:num->B->B`; `j:B->B`]
   MODULE_TRACE_JOINT_PROJECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "mu" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "shift" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n - 1`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
      ((pp:num->B->B) (n - 1))`
  (LABEL_TAC "hp") THENL
   [USE_THEN "ph" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* pp 0 = m 0 p0 p0 in the two traces. *)
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B)) ((pp:num->B->B) 0) =
    module_trace k (vs,e) ((m:num->K->K->B->B) 0 p0 p0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    REPEAT STRIP_TAC THEN USE_THEN "q0" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "q0" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (SUBST1_TAC o SYM)) THEN
  (* j o pp (n - 1) = c pp (n - 1). *)
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B))
      (\x:B. (j:B->B) ((pp:num->B->B) (n - 1) x)) =
    ring_mul k c (module_trace k (vs,e) (pp (n - 1)))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `module_trace k (vs,(e:A->B->B))
        (\x:B. (e:A->B->B) c ((pp:num->B->B) (n - 1) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      USE_THEN "jc" MATCH_MP_TAC THEN
      CONJ_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "pf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      TRACE_INST_TAC "tm" [`c:A`; `(pp:num->B->B) (n - 1)`] THEN REFL_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!r (a:A) c t.
        a IN ring_carrier r /\ c IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_mul r a (ring_mul r c t) =
            ring_mul r c (ring_mul r a t)`) THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN USE_THEN "tc" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MODULE_TRACE_CYCLIC_MATRIX_UNITS = prove
 (`!k vs (e:A->B->B) (d:K->bool) (m:num->K->K->B->B) n s j lam.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\ ~trivial_group vs /\
        ~(n = 0) /\
        (!i. i <= n ==> endomorphism_matrix_units k (vs,e) d (m i)) /\
        (!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                 ==> m n p q x = m 0 p q x) /\
        (!i i' p q p' q' x.
            i < n /\ i' < n /\ ~(i = i') /\ p IN d /\ q IN d /\
            p' IN d /\ q' IN d /\ x IN group_carrier vs
            ==> m i p q (m i' p' q' x) = m i' p' q' (m i p q x)) /\
        (!h. h IN s ==> module_homomorphism k ((vs,e),(vs,e)) h) /\
        (!h i p q x. h IN s /\ i < n /\ p IN d /\ q IN d /\
                     x IN group_carrier vs
                     ==> h(m i p q x) = m i p q (h x)) /\
        (!u. submodule k (vs,e) u /\
             (!h x. h IN s /\ x IN u ==> h x IN u) /\
             (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN u
                        ==> m i p q x IN u)
             ==> u = {group_id vs} \/ u = group_carrier vs) /\
        module_homomorphism k ((vs,e),(vs,e)) j /\
        (!h x. h IN s /\ x IN group_carrier vs ==> j(h x) = h(j x)) /\
        (!i p q x. i < n /\ p IN d /\ q IN d /\ x IN group_carrier vs
                   ==> j(m i p q x) = m (SUC i) p q (j x)) /\
        lam IN ring_carrier k /\
        (!x. x IN group_carrier vs ==> ITER n j x = e lam x)
        ==> ?c. c IN ring_carrier k /\ ring_pow k c n = lam /\
                !a f. (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier k) /\
                      (!x. x IN group_carrier vs
                           ==> f x = group_sum vs d
                                      (\p. group_sum vs d
                                             (\q. e (a p q) (m 0 p q x))))
                      ==> ring_mul k (ring_of_num k (CARD d EXP (n - 1)))
                            (module_trace k (vs,e) (\x. j(f x))) =
                          ring_mul k c (module_trace k (vs,e) f)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ack"; "mod"; "fg"; "nt"; "n0"; "mu"; "wrap"; "ecom"; "sh"; "scom";
    "irr"; "hj"; "js"; "shift"; "lk"; "jn"] THEN
  USE_THEN "ack" (LABEL_TAC "fld" o
    MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`]
    FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "fin") (LABEL_TAC "bas"))) THEN
  SUBGOAL_THEN
   `endomorphism_matrix_units k (vs,(e:A->B->B)) (d:K->bool)
      ((m:num->K->K->B->B) 0)`
  (LABEL_TAC "mu0") THENL
   [USE_THEN "mu" MATCH_MP_TAC THEN REWRITE_TAC[LE_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
    `(m:num->K->K->B->B) 0`] ENDOMORPHISM_MATRIX_UNITS_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:K` (LABEL_TAC "p0d")) THEN
  SUBGOAL_THEN
   `!i p q. i <= n /\ p IN d /\ q IN d
            ==> module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
                  ((m:num->K->K->B->B) i p q)`
  (LABEL_TAC "mh") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "mu" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[endomorphism_matrix_units] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
      ((m:num->K->K->B->B) 0 p0 p0)`
  ASSUME_TAC THENL
   [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
    `m:num->K->K->B->B`; `n:num`; `s:(B->B)->bool`; `j:B->B`; `lam:A`;
    `p0:K`] MODULE_TRACE_CYCLIC_MATRIX_UNITS_DIAGONAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ck") (CONJUNCTS_THEN2
   (LABEL_TAC "cn") (LABEL_TAC "key"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:K->K->A`; `f:B->B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "fv")) THEN
  MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_TRACE_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tc" o CONJUNCT1) THEN
  (* The traces of j o m 0 p q and of m 0 p q. *)
  SUBGOAL_THEN
   `!p q. p IN d /\ q IN d
          ==> module_trace k (vs,(e:A->B->B))
                (\x:B. (j:B->B) ((m:num->K->K->B->B) 0 p q x)) =
              if p = q then module_trace k (vs,e) (\x. j(m 0 p0 p0 x))
              else ring_0 k`
  (LABEL_TAC "trj") THENL
   [MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
      `(m:num->K->K->B->B) 0`; `n:num`; `j:B->B`;
      `\i:num. (m:num->K->K->B->B) i p p0`; `p:K`; `q:K`; `p0:K`]
     MODULE_TRACE_TWISTED_MATRIX_UNIT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "mh" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "wrap" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "shift" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "ecom" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q. p IN d /\ q IN d
          ==> module_trace k (vs,(e:A->B->B))
                (\x:B. (m:num->K->K->B->B) 0 p q x) =
              if p = q then module_trace k (vs,e) (\x. m 0 p0 p0 x)
              else ring_0 k`
  (LABEL_TAC "trm") THENL
   [MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
      `(m:num->K->K->B->B) 0`; `1`; `\x:B. x`;
      `\i:num. (m:num->K->K->B->B) 0 p p0`; `p:K`; `q:K`; `p0:K`]
     MODULE_TRACE_TWISTED_MATRIX_UNIT) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "mh" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[LE_0];
      REPEAT GEN_TAC THEN
      MATCH_MP_TAC(TAUT `~(a /\ b) ==> (a /\ b /\ c ==> d)`) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  (* The two traces as multiples of these. *)
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
    `(m:num->K->K->B->B) 0`; `j:B->B`; `a:K->K->A`;
    `module_trace k (vs,(e:A->B->B))
       (\x:B. (j:B->B) ((m:num->K->K->B->B) 0 p0 p0 x))`]
   MODULE_TRACE_MATRIX_UNITS_COMBINATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
    MODULE_ENDOMORPHISM_TAC;
    DISCH_THEN(LABEL_TAC "cj" o CONJUNCT1)] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `b:B->bool`; `d:K->bool`;
    `(m:num->K->K->B->B) 0`; `\x:B. x`; `a:K->K->A`;
    `module_trace k (vs,(e:A->B->B))
       (\x:B. (m:num->K->K->B->B) 0 p0 p0 x)`]
   MODULE_TRACE_MATRIX_UNITS_COMBINATION) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "tc" MATCH_MP_TAC THEN
    MODULE_ENDOMORPHISM_TAC;
    DISCH_THEN(LABEL_TAC "cf" o REWRITE_RULE[ETA_AX] o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `module_trace k (vs,(e:A->B->B)) (\x:B. (j:B->B) ((f:B->B) x)) =
    module_trace k (vs,e)
      (\x. j(group_sum vs d
               (\p:K. group_sum vs d
                        (\q:K. e (a p q)
                                 ((m:num->K->K->B->B) 0 p q x))))) /\
    module_trace k (vs,(e:A->B->B)) (f:B->B) =
    module_trace k (vs,e)
      (\x. group_sum vs d
             (\p:K. group_sum vs d
                      (\q:K. e (a p q) ((m:num->K->K->B->B) 0 p q x))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_TRACE_EQ THEN REWRITE_TAC[FST] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "fv" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "cj" SUBST1_TAC THEN USE_THEN "cf" SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r (a:A) c s t t'.
        a IN ring_carrier r /\ c IN ring_carrier r /\ s IN ring_carrier r /\
        t IN ring_carrier r /\ t' IN ring_carrier r /\
        ring_mul r a t = ring_mul r c t'
        ==> ring_mul r a (ring_mul r s t) =
            ring_mul r c (ring_mul r s t')`) THEN
  ASM_REWRITE_TAC[RING_OF_NUM; RING_SUM] THEN
  CONJ_TAC THEN USE_THEN "tc" MATCH_MP_TAC THEN MODULE_ENDOMORPHISM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The same for subalgebras l 0, .., l (n - 1) that commute with each        *)
(* other, where conjugation by an invertible j maps l i onto l (i + 1).      *)
(* First: if l is spanned by matrix units m and conjugation by j maps l      *)
(* onto l', then l' is spanned by the conjugates of the units.               *)
(* ------------------------------------------------------------------------- *)

let ENDOMORPHISM_MATRIX_UNITS_CONJUGATE_SPAN = prove
 (`!r vs (e:A->B->B) l l' (d:K->bool) m j j'.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        (!p q. p IN d /\ q IN d ==> m p q IN l) /\
        (!f. f IN l
             ==> ?a. (!p q. p IN d /\ q IN d ==> a p q IN ring_carrier r) /\
                     !x. x IN group_carrier vs
                         ==> f x = group_sum vs d
                                    (\p. group_sum vs d
                                           (\q. e (a p q) (m p q x)))) /\
        (!f. f IN l' ==> module_homomorphism r ((vs,e),(vs,e)) f) /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        module_homomorphism r ((vs,e),(vs,e)) j' /\
        (!x. x IN group_carrier vs ==> j(j' x) = x /\ j'(j x) = x) /\
        (!f. f IN l
             ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x))) IN l') /\
        (!f. f IN l'
             ==> RESTRICTION (group_carrier vs) (\x. j'(f(j x))) IN l)
        ==> (!p q. p IN d /\ q IN d
                   ==> RESTRICTION (group_carrier vs)
                         (\x. j(m p q (j' x))) IN l') /\
            (!f. f IN l'
                 ==> ?a. (!p q. p IN d /\ q IN d
                                ==> a p q IN ring_carrier r) /\
                         !x. x IN group_carrier vs
                             ==> f x =
                                 group_sum vs d
                                  (\p. group_sum vs d
                                        (\q. e (a p q)
                                               (RESTRICTION
                                                 (group_carrier vs)
                                                 (\x. j(m p q (j' x)))
                                                 x))))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["mod"; "mu"; "ml"; "sp"; "lh"; "hj"; "hj'"; "jj"; "fw"; "bw"] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd")
   (LABEL_TAC "mh" o CONJUNCT1)) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
    USE_THEN "fw" (MP_TAC o SPEC `(m:K->K->B->B) p q`) THEN
    ANTS_TAC THENL
     [USE_THEN "ml" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
  USE_THEN "lh" (MP_TAC o SPEC `f:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "bw" (MP_TAC o SPEC `f:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "sp" (MP_TAC o C MATCH_MP th)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:K->K->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ak") (LABEL_TAC "gv")) THEN
  CONJ_TAC THENL [USE_THEN "ak" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(j':B->B) x IN group_carrier vs /\ (f:B->B) x IN group_carrier vs`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MODULE_CARRIER_TAC; ALL_TAC] THEN
  USE_THEN "jj" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "gv" (MP_TAC o SPEC `(j':B->B) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  DISCH_THEN(MP_TAC o AP_TERM `j:B->B`) THEN
  USE_THEN "jj" (MP_TAC o SPEC `(f:B->B) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `vs:B group`; `e:A->B->B`; `j:B->B`; `d:K->bool`;
    `a:K->K->A`; `\(p:K) (q:K). (m:K->K->B->B) p q ((j':B->B) x)`]
   MODULE_ENDOMORPHISM_GROUP_SUM_SMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:K`; `q:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r ((vs:B group,e:A->B->B),(vs,e))
      ((m:K->K->B->B) p q)`
  ASSUME_TAC THENL
   [USE_THEN "mh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MODULE_CARRIER_TAC]);;

(* The chain of the iterated conjugates of a system of matrix units.         *)

let ENDOMORPHISM_MATRIX_UNITS_ITERATED_CONJUGATION = prove
 (`!r vs (e:A->B->B) (d:K->bool) m j j'.
        module r (vs,e) /\ endomorphism_matrix_units r (vs,e) d m /\
        module_homomorphism r ((vs,e),(vs,e)) j /\
        module_homomorphism r ((vs,e),(vs,e)) j' /\
        (!x. x IN group_carrier vs ==> j(j' x) = x /\ j'(j x) = x)
        ==> ?mm. mm 0 = m /\
                 (!i p q. mm (SUC i) p q =
                          RESTRICTION (group_carrier vs)
                            (\x. j(mm i p q (j' x)))) /\
                 (!i. endomorphism_matrix_units r (vs,e) d (mm i)) /\
                 (!i p q x. x IN group_carrier vs
                            ==> j(mm i p q x) = mm (SUC i) p q (j x)) /\
                 (!i p q x. p IN d /\ q IN d /\ x IN group_carrier vs
                            ==> mm i p q x =
                                ITER i j (m p q (ITER i j' x)))`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC ["mod"; "mu"; "hj"; "hj'"; "jj"] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(mm 0 = (m:K->K->B->B)) /\
    (!i. mm (SUC i) =
         \(p:K) (q:K). RESTRICTION (group_carrier (vs:B group))
                         (\x:B. (j:B->B) (mm i p q ((j':B->B) x))))`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `mm:num->K->K->B->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "m0") (LABEL_TAC "ms")) THEN
  SUBGOAL_THEN
   `!i. endomorphism_matrix_units r (vs,(e:A->B->B)) (d:K->bool)
          ((mm:num->K->K->B->B) i)`
  (LABEL_TAC "mmu") THENL
   [INDUCT_TAC THENL
     [USE_THEN "m0" SUBST1_TAC THEN USE_THEN "mu" ACCEPT_TAC;
      MP_TAC(ISPECL
       [`r:A ring`; `vs:B group`; `e:A->B->B`; `d:K->bool`;
        `(mm:num->K->K->B->B) i`; `j:B->B`; `j':B->B`]
       ENDOMORPHISM_MATRIX_UNITS_CONJUGATION) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i p q x. x IN group_carrier vs
              ==> (j:B->B) ((mm:num->K->K->B->B) i p q x) =
                  mm (SUC i) p q (j x)`
  (LABEL_TAC "shift") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ms" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(j:B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [MODULE_CARRIER_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "jj" (MP_TAC o SPEC `x:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i p q x. p IN d /\ q IN d /\ x IN group_carrier vs
              ==> (mm:num->K->K->B->B) i p q x =
                  ITER i (j:B->B) (m p q (ITER i (j':B->B) x))`
  (LABEL_TAC "it") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ITER];
      X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
      MAP_EVERY X_GEN_TAC [`p:K`; `q:K`; `x:B`] THEN STRIP_TAC THEN
      USE_THEN "ms" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      TRANS_TAC EQ_TRANS
       `(j:B->B) (ITER i j ((m:K->K->B->B) p q
                    (ITER i (j':B->B) (j' (x:B)))))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN USE_THEN "ih" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN MODULE_CARRIER_TAC;
        REWRITE_TAC[ITER] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN REWRITE_TAC[GSYM(CONJUNCT2 ITER_ALT)] THEN
        REWRITE_TAC[ITER]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The trace of a cyclic permutation of n commuting subalgebras: l 0, ..,    *)
(* l (n - 1) commute with each other and with a set s; the space is          *)
(* irreducible under all of them; j commutes with s, conjugation by j maps   *)
(* l i onto l (i + 1) for i + 1 < n, and j^n is the scalar lam. Then for f   *)
(* in l 0:  d^(n - 1) trace(j o f) = c trace f  with c^n = lam, d the        *)
(* degree of l 0 (the number of its matrix units). In particular, with f =   *)
(* the identity: d^(n - 1) trace j = c dim V.                                *)

let MODULE_TRACE_CYCLIC_PERMUTATION = prove
 (`!k vs (e:A->B->B) (l:num->(B->B)->bool) n s j j' lam.
        algebraically_closed_field k /\ module k (vs,e) /\
        finitely_generated_module k (vs,e) /\ ~(n = 0) /\
        (!i. i < n ==> endomorphism_subalgebra k (vs,e) (l i)) /\
        (!i i' f h x.
            i < n /\ i' < n /\ ~(i = i') /\ f IN l i /\ h IN l i' /\
            x IN group_carrier vs
            ==> f(h x) = h(f x)) /\
        (!h. h IN s ==> module_homomorphism k ((vs,e),(vs,e)) h) /\
        (!i f h x. i < n /\ f IN l i /\ h IN s /\ x IN group_carrier vs
                   ==> f(h x) = h(f x)) /\
        irreducible_endomorphisms k (vs,e)
          (s UNION UNIONS {l i | i < n}) /\
        module_homomorphism k ((vs,e),(vs,e)) j /\
        module_homomorphism k ((vs,e),(vs,e)) j' /\
        (!x. x IN group_carrier vs ==> j(j' x) = x /\ j'(j x) = x) /\
        (!h x. h IN s /\ x IN group_carrier vs ==> j(h x) = h(j x)) /\
        (!i f. SUC i < n /\ f IN l i
               ==> RESTRICTION (group_carrier vs) (\x. j(f(j' x)))
                   IN l (SUC i)) /\
        (!i f. SUC i < n /\ f IN l (SUC i)
               ==> RESTRICTION (group_carrier vs) (\x. j'(f(j x)))
                   IN l i) /\
        lam IN ring_carrier k /\
        (!x. x IN group_carrier vs ==> ITER n j x = e lam x)
        ==> ?c d. c IN ring_carrier k /\ ring_pow k c n = lam /\
                  ~(d = 0) /\
                  !f. f IN l 0
                      ==> ring_mul k (ring_of_num k (d EXP (n - 1)))
                            (module_trace k (vs,e) (\x. j(f x))) =
                          ring_mul k c (module_trace k (vs,e) f)`,
  REPEAT GEN_TAC THEN
  LABEL_CONJUNCTS_TAC
   ["ack"; "mod"; "fg"; "n0"; "la"; "lcom"; "sh"; "lscom"; "irr"; "hj";
    "hj'"; "jj"; "js"; "fw"; "bw"; "lk"; "jn"] THEN
  USE_THEN "irr" (fun th ->
    let th' = GEN_REWRITE_RULE I [irreducible_endomorphisms] th in
    LABEL_TAC "nt" (CONJUNCT1 th') THEN LABEL_TAC "irr2" (CONJUNCT2 th')) THEN
  SUBGOAL_THEN
   `!i f:B->B. i < n /\ f IN l i
               ==> module_homomorphism k ((vs:B group,e:A->B->B),(vs,e)) f`
  (LABEL_TAC "lh") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "la" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`;
                   `(l:num->(B->B)->bool) i`] ENDOMORPHISM_SUBALGEBRA) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* Matrix units of l 0. *)
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `(l:num->(B->B)->bool) 0`;
    `{h:B->B | h IN s \/ ?i. 0 < i /\ i < n /\ h IN l i}`]
   ENDOMORPHISM_SUBALGEBRA_MATRIX_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "la" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      X_GEN_TAC `h:B->B` THEN STRIP_TAC THENL
       [USE_THEN "sh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "lh" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
        ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`f:B->B`; `h:B->B`; `x:B`] THEN STRIP_TAC THENL
       [USE_THEN "lscom" (MP_TAC o SPECL
         [`0`; `f:B->B`; `h:B->B`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
        USE_THEN "lcom" (MP_TAC o SPECL
         [`0`; `i:num`; `f:B->B`; `h:B->B`; `x:B`]) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC]];
      MATCH_MP_TAC IRREDUCIBLE_ENDOMORPHISMS_MONO THEN
      EXISTS_TAC `(s:(B->B)->bool) UNION UNIONS {l i | i < n}` THEN
      CONJ_TAC THENL [USE_THEN "irr" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_UNIONS; EXISTS_IN_GSPEC;
                  IN_ELIM_THM] THEN
      MESON_TAC[LT_NZ]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` (X_CHOOSE_THEN `m:B->B->B->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "mu") (CONJUNCTS_THEN2 (LABEL_TAC "dne")
     (CONJUNCTS_THEN2 (LABEL_TAC "ml") (LABEL_TAC "sp")))))) THEN
  (* The chain of the conjugate systems. *)
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:B->bool`; `m:B->B->B->B`;
    `j:B->B`; `j':B->B`] ENDOMORPHISM_MATRIX_UNITS_ITERATED_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:num->B->B->B->B` (CONJUNCTS_THEN2
   (LABEL_TAC "m0") (CONJUNCTS_THEN2 (LABEL_TAC "ms") (CONJUNCTS_THEN2
     (LABEL_TAC "mmu") (CONJUNCTS_THEN2 (LABEL_TAC "shift")
       (LABEL_TAC "it")))))) THEN
  REMOVE_THEN "m0" (SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> (!p q. p IN d /\ q IN d
                   ==> (mm:num->B->B->B->B) i p q IN l i) /\
            (!f. f IN l i
                 ==> ?a. (!p q. p IN d /\ q IN d
                                ==> a p q IN ring_carrier k) /\
                         !x. x IN group_carrier vs
                             ==> f x =
                                 group_sum vs d
                                  (\p. group_sum vs d
                                        (\q. (e:A->B->B) (a p q)
                                               (mm i p q x))))`
  (LABEL_TAC "chain") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [USE_THEN "ml" ACCEPT_TAC; USE_THEN "sp" ACCEPT_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
    USE_THEN "ih" MP_TAC THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im") (LABEL_TAC "is")) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `(l:num->(B->B)->bool) i`;
      `(l:num->(B->B)->bool) (SUC i)`; `d:B->bool`;
      `(mm:num->B->B->B->B) i`; `j:B->B`; `j':B->B`]
     ENDOMORPHISM_MATRIX_UNITS_CONJUGATE_SPAN) THEN
    USE_THEN "ms" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "lh" MATCH_MP_TAC THEN
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      USE_THEN "fw" (MP_TAC o SPECL [`i:num`; `f:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      USE_THEN "bw" (MP_TAC o SPECL [`i:num`; `f:B->B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
    ALL_TAC] THEN
  REMOVE_THEN "ms" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!i p q. i < n /\ p IN d /\ q IN d
            ==> (mm:num->B->B->B->B) i p q IN l i`
  (LABEL_TAC "mml") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "chain" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mu" (fun th ->
    MP_TAC(GEN_REWRITE_RULE I [endomorphism_matrix_units] th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fd")
   (LABEL_TAC "mh0" o CONJUNCT1)) THEN
  (* The n-th conjugate is the system itself, because j^n is a scalar. *)
  SUBGOAL_THEN
   `!i x. x IN group_carrier vs ==> ITER i (j':B->B) x IN group_carrier vs`
  (LABEL_TAC "i1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
        (ITER i (j':B->B))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_ENDOMORPHISM_ITER THEN ASM_REWRITE_TAC[];
      MODULE_CARRIER_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN group_carrier vs
          ==> ITER i (j:B->B) (ITER i (j':B->B) x) = x`
  (LABEL_TAC "i2") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ITER]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ITER] THEN
    GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER_ALT] THEN
    SUBGOAL_THEN `ITER i (j':B->B) x IN group_carrier vs` ASSUME_TAC THENL
     [USE_THEN "i1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "jj" (MP_TAC o SPEC `ITER i (j':B->B) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p q x. p IN d /\ q IN d /\ x IN group_carrier vs
            ==> (mm:num->B->B->B->B) n p q x = mm 0 p q x`
  (LABEL_TAC "wrap") THENL
   [MAP_EVERY X_GEN_TAC [`p:B`; `q:B`; `x:B`] THEN STRIP_TAC THEN
    USE_THEN "it" (MP_TAC o SPECL [`n:num`; `p:B`; `q:B`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `module_homomorphism k ((vs:B group,e:A->B->B),(vs,e))
        ((mm:num->B->B->B->B) 0 p q) /\
      ITER n (j':B->B) x IN group_carrier vs`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "mh0" MATCH_MP_TAC; USE_THEN "i1" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(mm:num->B->B->B->B) 0 p q (ITER n (j':B->B) x) IN group_carrier vs`
    ASSUME_TAC THENL [MODULE_CARRIER_TAC; ALL_TAC] THEN
    INST_SUBST_TAC "jn"
     [`(mm:num->B->B->B->B) 0 p q (ITER n (j':B->B) x)`] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vs:B group`; `e:A->B->B`; `(mm:num->B->B->B->B) 0 p q`;
      `lam:A`; `ITER n (j':B->B) x`] MODULE_ENDOMORPHISM_SMUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN
    USE_THEN "jn" (MP_TAC o SPEC `ITER n (j':B->B) x`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "i2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The theorem for the systems of units. *)
  MP_TAC(ISPECL
   [`k:A ring`; `vs:B group`; `e:A->B->B`; `d:B->bool`;
    `mm:num->B->B->B->B`; `n:num`; `s:(B->B)->bool`; `j:B->B`; `lam:A`]
   MODULE_TRACE_CYCLIC_MATRIX_UNITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`i:num`; `i':num`; `p:B`; `q:B`; `p':B`; `q':B`; `x:B`] THEN
      STRIP_TAC THEN
      USE_THEN "lcom" (MP_TAC o SPECL
       [`i:num`; `i':num`; `(mm:num->B->B->B->B) i p q`;
        `(mm:num->B->B->B->B) i' p' q'`; `x:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
        USE_THEN "mml" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`h:B->B`; `i:num`; `p:B`; `q:B`; `x:B`] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "lscom" (MP_TAC o SPECL
       [`i:num`; `(mm:num->B->B->B->B) i p q`; `h:B->B`; `x:B`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "mml" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC];
      X_GEN_TAC `u:B->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "us") (CONJUNCTS_THEN2
       (LABEL_TAC "ust") (LABEL_TAC "um"))) THEN
      USE_THEN "irr2" MATCH_MP_TAC THEN
      CONJ_TAC THENL [USE_THEN "us" ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_UNION; IN_UNIONS; EXISTS_IN_GSPEC] THEN
      MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (DISJ_CASES_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC))
       ASSUME_TAC) THENL
       [USE_THEN "ust" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `vs:B group`; `e:A->B->B`; `u:B->bool`]
        SUBMODULE_CLOSED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
       (LABEL_TAC "uc") (LABEL_TAC "usm" o CONJUNCT2 o CONJUNCT2))) THEN
      USE_THEN "us" (LABEL_TAC "usg" o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
      SUBGOAL_THEN `(x:B) IN group_carrier vs` ASSUME_TAC THENL
       [USE_THEN "uc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "chain" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B->B` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` (CONJUNCTS_THEN2
       (LABEL_TAC "ak") (MP_TAC o SPEC `x:B`))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_SUM THEN
      CONJ_TAC THENL [USE_THEN "usg" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `p:B` THEN REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC IN_SUBGROUP_SUM THEN
      CONJ_TAC THENL [USE_THEN "usg" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `q:B` THEN REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      USE_THEN "usm" MATCH_MP_TAC THEN CONJ_TAC THENL
       [USE_THEN "ak" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "um" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN USE_THEN "shift" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fin")))) THEN
  MAP_EVERY EXISTS_TAC [`c:A`; `CARD(d:B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0]; ALL_TAC] THEN
  X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
  USE_THEN "sp" (MP_TAC o SPEC `f:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->B->A` STRIP_ASSUME_TAC) THEN
  USE_THEN "fin" MATCH_MP_TAC THEN EXISTS_TAC `a:B->B->A` THEN
  ASM_REWRITE_TAC[]);;

the_interface := endomorphism_algebras_saved_interface;;
