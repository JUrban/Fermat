(* ========================================================================= *)
(* Finitely generated modules over a principal ideal domain.                 *)
(*                                                                           *)
(* Finitely generated modules over a principal ideal domain: structure and   *)
(* uniqueness.                                                               *)
(*                                                                           *)
(* Submodules of a finite free module are free of no larger rank, finitely   *)
(* generated torsion-free modules are free, the torsion submodule has a free *)
(* complement (PID_MODULE_TORSION_COMPLEMENT), and a finitely generated      *)
(* torsion module is the direct sum of cyclic primary modules: the structure *)
(* theorem PID_MODULE_STRUCTURE_THEOREM, M = r^n x r/(p_1^k_1) x ... x       *)
(* r/(p_m^k_m). The rank of the free part is unique                          *)
(* (PID_MODULE_RANK_UNIQUE), the invariant-factor form d_1 | ... | d_s       *)
(* (PID_MODULE_STRUCTURE_THEOREM_INVARIANT), and the elementary divisors and *)
(* invariant factors are unique (PID_MODULE_ELEMENTARY_DIVISORS_UNIQUE,      *)
(* PID_MODULE_INVARIANT_FACTORS_UNIQUE).                                     *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;

(* ------------------------------------------------------------------------- *)
(* Finitely generated modules over a principal ideal domain: submodules of a *)
(* finite free module (more generally, of the span of a finite independent   *)
(* set) are free of no larger rank, finitely generated torsion-free modules  *)
(* are free, and the torsion submodule of a finitely generated module has a  *)
(* free complement, so the module is isomorphic to torsion x free. A         *)
(* finitely generated torsion module is the direct sum of its primary        *)
(* components, each of which is a direct sum of cyclic modules r/(p^k).      *)
(* Hence the structure theorem PID_MODULE_STRUCTURE_THEOREM: M is            *)
(* isomorphic to r^n x r/(p_1^k_1) x ... x r/(p_m^k_m), each p_j prime.      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Independence and coordinates: adjoining an element that is independent of *)
(* the span of an independent set, uniqueness of the coefficient of an       *)
(* adjoined basis element, and the ideal of possible coefficients of x on a  *)
(* submodule.                                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_INDEPENDENT_INSERT = prove
 (`!r G (e:A->B->B) c v.
        module r (G,e) /\ module_independent r (G,e) c /\
        v IN group_carrier G /\
        (!k m. k IN ring_carrier r /\ m IN module_span r (G,e) c /\
               ~(k = ring_0 r)
               ==> ~(group_mul G (e k v) m = group_id G))
        ==> module_independent r (G,e) (v INSERT c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  GEN_REWRITE_TAC I [module_independent] THEN
  ASM_REWRITE_TAC[INSERT_SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`u:B->bool`; `f:B->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:B. y IN u ==> y IN group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`u SUBSET (v:B) INSERT c`; `(v:B) IN group_carrier G`;
      `(c:B->bool) SUBSET group_carrier G`] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(v:B) IN u` THENL
   [ALL_TAC;
    FIRST_ASSUM(MP_TAC o SPECL [`u:B->bool`; `f:B->A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_independent]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`u SUBSET (v:B) INSERT c`; `~((v:B) IN u)`] THEN
    SET_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `v:B`; `u DELETE (v:B)`;
                 `\y:B. (e:A->B->B) (f y) y`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_DELETE; INSERT_DELETE; IN_DELETE] THEN
  MODULE_ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) c subgroup_of G` ASSUME_TAC
  THENL
   [MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G (u DELETE v) (\y:B. (e:A->B->B) (f y) y) IN
    module_span r (G,e) c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                MATCH_MP MODULE_SPAN_CLOSED) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`u SUBSET (v:B) INSERT c`; `(y:B) IN u`; `~(y:B = v)`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->A) v = ring_0 r` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(f:B->A) v`;
      `group_sum G (u DELETE v) (\y:B. (e:A->B->B) (f y) y)`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `v:B`)) (concl th) &&
                       can (find_term ((=) `group_id(G:B group)`))
                           (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN u DELETE v ==> (f:B->A) y = ring_0 r` ASSUME_TAC
  THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`u DELETE (v:B)`; `f:B->A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [module_independent]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `u SUBSET (v:B) INSERT c` THEN SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul G ((e:A->B->B) (f v) v)
        (group_sum G (u DELETE v) (\y:B. e (f y) y)) = group_id G` THEN
    ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:B = v` THEN ASM_SIMP_TAC[IN_DELETE]);;

let MODULE_INDEPENDENT_INSERT_IMP = prove
 (`!r G (e:A->B->B) x t k m.
        module r (G,e) /\ FINITE t /\ ~(x IN t) /\
        module_independent r (G,e) (x INSERT t) /\
        k IN ring_carrier r /\ m IN module_span r (G,e) t /\
        group_mul G (e k x) m = group_id G
        ==> k = ring_0 r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN t ==> z IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:B->bool) SUBSET group_carrier G` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
    `(m:B) IN module_span r (G,(e:A->B->B)) t` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`(x:B) INSERT t`; `\z:B. if z = (x:B) then (k:A) else (c:B->A) z`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [module_independent]) THEN
  REWRITE_TAC[FINITE_INSERT; SUBSET_REFL; FORALL_IN_INSERT] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> q`) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z:B = x)` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `x:B`; `t:B->bool`;
                 `\z:B. (e:A->B->B)
                       (if z = (x:B) then (k:A) else (c:B->A) z) z`]
    ABELIAN_GROUP_SUM_CLAUSES) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN MODULE_ASM_SIMP_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `group_sum G t
     (\x':B. (e:A->B->B) (if x' = x then (k:A) else (c:B->A) x') x') = m`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(z:B = x)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let MODULE_COORDINATE_IDEAL = prove
 (`!r G (e:A->B->B) s t x.
        module r (G,e) /\ submodule r (G,e) s /\ x IN group_carrier G
        ==> ring_ideal r {a | a IN ring_carrier r /\
                              ?m. m IN module_span r (G,e) t /\
                                  group_mul G (e a x) m IN s}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `s subgroup_of (G:B group) /\
    (!a y. a IN ring_carrier r /\ y IN s ==> (e:A->B->B) a y IN s)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) t subgroup_of G /\
    (!a y. a IN ring_carrier r /\ y IN module_span r (G,e) t
           ==> e a y IN module_span r (G,e) t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule; SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN module_span r (G,(e:A->B->B)) t ==> y IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
  REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[RING_0];
    EXISTS_TAC `group_id G:B` THEN
    MODULE_ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
    ASM_SMT_TAC[subgroup_of];
    X_GEN_TAC `a:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `group_inv G m:B` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_neg r a) x) (group_inv G m) =
      group_inv G (group_mul G (e a x) m)`
    SUBST1_TAC THENL
     [MODULE_ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV]; ALL_TAC] THEN
    ASM_SMT_TAC[subgroup_of];
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `group_mul G m n:B` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_add r a b) x) (group_mul G m n) =
      group_mul G (group_mul G (e a x) m) (group_mul G (e b x) n)`
    SUBST1_TAC THENL
     [MODULE_ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    ASM_SMT_TAC[subgroup_of];
    MAP_EVERY X_GEN_TAC [`c:A`; `a:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `(e:A->B->B) c m` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_mul r c a) x) (e c m) =
      e c (group_mul G (e a x) m)`
    SUBST1_TAC THENL [MODULE_ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Over a PID, a submodule of the span of a finite independent set b has a   *)
(* finite independent spanning set of size <= CARD b; in particular          *)
(* submodules of a finite free module are free of no larger rank.            *)
(* ------------------------------------------------------------------------- *)

let PID_SUBMODULE_SPAN_INDEPENDENT = prove
 (`!r G (e:A->B->B) b.
        PID r /\ module r (G,e) /\ FINITE b /\ module_independent r (G,e) b
        ==> !s. submodule r (G,e) s /\ s SUBSET module_span r (G,e) b
                ==> ?c. FINITE c /\ c SUBSET s /\ CARD c <= CARD b /\
                        module_independent r (G,e) c /\
                        module_span r (G,e) c = s`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `s:B->bool` THEN REPEAT DISCH_TAC THEN
    EXISTS_TAC `{}:B->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET; CARD_CLAUSES; LE_REFL;
                MODULE_INDEPENDENT_EMPTY] THEN
    SUBGOAL_THEN
     `module_span r (G,e) {} SUBSET {group_id G} /\
      group_id G IN module_span r (G,(e:A->B->B)) {} /\ group_id G IN s`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
        ASM_SIMP_TAC[MODULE_SPAN_0];
        ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; subgroup_of]];
      UNDISCH_TAC `(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) {}` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `t:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN X_GEN_TAC `s:B->bool` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_independent r (G,(e:A->B->B)) t /\ x IN group_carrier G /\
    t SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN
      EXISTS_TAC `(x:B) INSERT t` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
      SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (fun th -> MP_TAC(SPEC
   `s INTER module_span r (G,(e:A->B->B)) t`
   (MP th (ASSUME `module_independent r (G,(e:A->B->B)) t`)))) THEN
  ASM_SIMP_TAC[SUBMODULE_INTER; SUBMODULE_MODULE_SPAN; INTER_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> ?a m. a IN ring_carrier r /\ m IN module_span r (G,e) t /\
                  w = group_mul G ((e:A->B->B) a x) m`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(w:B) IN module_span r (G,(e:A->B->B)) (x INSERT t)`
    MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) (x INSERT t)`;
        `(w:B) IN s`] THEN SET_TAC[];
      ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                 `t:B->bool`; `x:B`] MODULE_COORDINATE_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> DISCH_THEN(MP_TAC o MATCH_MP
    (CONJUNCT2(GEN_REWRITE_RULE I [PID] th)))) THEN
  REWRITE_TAC[principal_ideal] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o GSYM) THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) t subgroup_of G /\ s subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  ASM_CASES_TAC `d = ring_0 (r:A ring)` THENL
   [SUBGOAL_THEN `(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) t`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_mul G ((e:A->B->B) a x) m`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `a = ring_0 (r:A ring)` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ring_divides:A ring->A->A->bool`))
              (concl th))) THEN
        ASM_REWRITE_TAC[RING_DIVIDES_ZERO] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        EXISTS_TAC `m:B` THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_LID];
      ALL_TAC] THEN
    EXISTS_TAC `c:B->bool` THEN
    SUBGOAL_THEN `s INTER module_span r (G,(e:A->B->B)) t = s` SUBST_ALL_TAC
    THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET module_span r (G,(e:A->B->B)) t` THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m0. m0 IN module_span r (G,(e:A->B->B)) t /\
         group_mul G (e d x) m0 IN s`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `d:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_divides:A ring->A->A->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m0:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `v = group_mul G ((e:A->B->B) d x) m0` THEN
  SUBGOAL_THEN `(v:B) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) c SUBSET module_span r (G,e) t`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[INTER_SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `(v:B) INSERT c` THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT];
    REWRITE_TAC[INSERT_SUBSET] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `c SUBSET s INTER module_span r (G,(e:A->B->B)) t` THEN
    SET_TAC[];
    ASM_SIMP_TAC[CARD_CLAUSES] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`k:A`; `n:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(n:B) IN module_span r (G,(e:A->B->B)) t /\
                  (n:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) k v) n =
      group_mul G (e (ring_mul r k d) x) (group_mul G (e k m0) n)`
    SUBST1_TAC THENL
     [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`; `t:B->bool`;
                   `ring_mul r k d:A`;
                   `group_mul G ((e:A->B->B) k m0) n`]
      MODULE_INDEPENDENT_INSERT_IMP) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `integral_domain (r:A ring)` THEN
      REWRITE_TAC[integral_domain] THEN ASM_SMT_TAC[]];
    X_GEN_TAC `w:B` THEN EQ_TAC THENL
     [SPEC_TAC(`w:B`,`w:B`) THEN REWRITE_TAC[GSYM SUBSET] THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `c SUBSET s INTER module_span r (G,(e:A->B->B)) t` THEN
      UNDISCH_TAC `(v:B) IN s` THEN SET_TAC[];
      DISCH_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC) o
      C MP (ASSUME `(w:B) IN s`) o SPEC `w:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_mul G ((e:A->B->B) a x) m`)) (concl th))) THEN
    SUBGOAL_THEN `group_mul G ((e:A->B->B) a x) m IN s` ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B) IN s` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_divides r d (a:A)` MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `a:A` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_divides:A ring->A->A->bool`))
            (concl th))) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `m:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)))] THEN
    SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) q (e d x) = e a x` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) q v = group_mul G (e a x) (e q m0)`
    ASSUME_TAC THENL [EXPAND_TAC "v" THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `w = group_mul G ((e:A->B->B) q v)
                      (group_mul G m (group_inv G (e q m0)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC ABELIAN_GROUP_MUL_CANCEL_LEMMA THEN
      MODULE_ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) q v IN s /\
      group_mul G m (group_inv G ((e:A->B->B) q m0)) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
      MODULE_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G m (group_inv G ((e:A->B->B) q m0)) IN s`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_mul G m (group_inv G ((e:A->B->B) q m0)) =
        group_mul G (group_inv G (e q v)) w`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM((fun th ->
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) o
          check (fun th -> is_eq(concl th) && lhand(concl th) = `w:B` &&
                           can (find_term ((=) `group_inv:B group->B->B`))
                               (concl th))) THEN
        SUBGOAL_THEN `(e:A->B->B) q v IN group_carrier G` ASSUME_TAC THENL
         [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID;
                     GROUP_INV];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC IN_SUBGROUP_INV THEN CONJ_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`; `v:B`]
      MODULE_SPAN_INSERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC
     [`q:A`; `group_mul G m (group_inv G ((e:A->B->B) q m0))`] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME
     `module_span r (G,(e:A->B->B)) c = s INTER module_span r (G,e) t`;
     IN_INTER] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[]]);;

let PID_SUBMODULE_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) s.
        PID r /\ FINITE k /\ submodule r (free_module r k) s
        ==> ?b. FINITE b /\ b SUBSET s /\ CARD b <= CARD k /\
                module_independent r (free_module r k) b /\
                module_span r (free_module r k) b = s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_BASIS_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  UNDISCH_TAC `submodule r (free_module (r:A ring) (k:K->bool)) s` THEN
  REWRITE_TAC[FREE_MODULE; module_basis] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `sum_group k (\i:K. ring_additive_group (r:A ring))`;
    `\a (x:K->A). RESTRICTION k (\i. ring_mul r a (x i))`;
    `IMAGE (free_module_basis (r:A ring) k) (k:K->bool)`]
   PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `s:(K->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (free_module_basis (r:A ring) k) (k:K->bool))` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE]);;

(* ------------------------------------------------------------------------- *)
(* Finitely generated torsion-free modules over a PID are free. Over a       *)
(* domain, a nonzero multiple of a finitely generated module lies in the     *)
(* span of an independent subset of the generators. So if M has a finite     *)
(* basis, a saturated submodule n (c x IN n for c nonzero only if x IN n) is *)
(* a retract of M (PID_SATURATED_SUBMODULE_RETRACTION).                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_INDEPENDENT_MULTIPLE = prove
 (`!r G (e:A->B->B) g.
        integral_domain r /\ module r (G,e) /\ FINITE g /\
        g SUBSET group_carrier G
        ==> ?s d. s SUBSET g /\ module_independent r (G,e) s /\
                  d IN ring_carrier r /\ ~(d = ring_0 r) /\
                  !x. x IN module_span r (G,e) g
                      ==> e d x IN module_span r (G,e) s`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`{}:B->bool`; `ring_1 r:A`] THEN
    REWRITE_TAC[EMPTY_SUBSET; MODULE_INDEPENDENT_EMPTY; RING_1] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[integral_domain]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `g:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
  REMOVE_THEN "IH"
   (MP_TAC o C MP (ASSUME `(g:B->bool) SUBSET group_carrier G`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `d:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!z:B. z IN g ==> z IN module_span r (G,(e:A->B->B)) g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(g:B->bool) SUBSET group_carrier G` THEN
    UNDISCH_TAC `(z:B) IN g` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(s:B->bool) SUBSET g`; `(g:B->bool) SUBSET group_carrier G`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `module_independent r (G,(e:A->B->B)) (y INSERT s)` THENL
   [MAP_EVERY EXISTS_TAC [`(y:B) INSERT s`; `d:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(s:B->bool) SUBSET g` THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `module_span r (G,e) (y INSERT g) SUBSET
      {w | w IN group_carrier G /\
           (e:A->B->B) d w IN module_span r (G,e) (y INSERT s)}`
    MP_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT; IN_ELIM_THM] THEN
      X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                    MATCH_MP MODULE_SPAN_CLOSED) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET; IN_INTER]
          MODULE_SPAN_SUPERSET_GEN) THEN
        ASM_REWRITE_TAC[IN_INSERT];
        SUBGOAL_THEN `module_span r (G,e) s SUBSET
                      module_span r (G,(e:A->B->B)) (y INSERT s)`
        MP_TAC THENL [MATCH_MP_TAC MODULE_SPAN_MONO THEN SET_TAC[];
                      ALL_TAC] THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`; `y:B`]
    MODULE_INDEPENDENT_INSERT) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A` (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(e:A->B->B) k y IN module_span r (G,e) s` ASSUME_TAC THENL
   [SUBGOAL_THEN `(m:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_inv G m = (e:A->B->B) k y` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC GROUP_RINV_UNIQUE THEN MODULE_ASM_SIMP_TAC[];
      FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`s:B->bool`; `ring_mul r d k:A`] THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN CONJ_TAC THENL
   [UNDISCH_TAC `(s:B->bool) SUBSET g` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e) (y INSERT g) SUBSET
    {w | w IN group_carrier G /\
         (e:A->B->B) (ring_mul r d k) w IN module_span r (G,e) s}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [MODULE_ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ring_mul r d k = ring_mul r k (d:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MODULE_ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
                  MATCH_MP MODULE_SPAN_CLOSED) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]]);;

let PID_TORSION_FREE_FREE = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = {group_id G}
        ==> ?b. FINITE b /\ module_basis r (G,e) b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC)
                    (LABEL_TAC "tor")))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`]
    MODULE_SPAN_INDEPENDENT_MULTIPLE) THEN
  ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->bool` (X_CHOOSE_THEN `d:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `group_homomorphism (G,G) ((e:A->B->B) d)` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `e:A->B->B`] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G /\ ~(x = y)
          ==> ~((e:A->B->B) d x = e d y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) d`]
      GROUP_MONOMORPHISM_ALT) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [REMOVE_THEN "tor" (MP_TAC o REWRITE_RULE
       [module_torsion; EXTENSION; IN_ELIM_THM; IN_SING]) THEN
      ASM_MESON_TAC[];
      MESON_TAC[]];
    REMOVE_THEN "tor" (K ALL_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE ((e:A->B->B) d) (group_carrier G)`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,
                      e:A->B->B)`;
                     `(e:A->B->B) d`; `group_carrier G:B->bool`]
        SUBMODULE_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; SUBMODULE_CARRIER];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!w. w IN c ==> ?x. x IN group_carrier G /\ (e:A->B->B) d x = w`
  MP_TAC THENL
   [UNDISCH_TAC `(c:B->bool) SUBSET IMAGE ((e:A->B->B) d) (group_carrier G)`
    THEN REWRITE_TAC[SUBSET; IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:B->B` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `IMAGE (p:B->B) c SUBSET group_carrier G /\
                IMAGE ((e:A->B->B) d) (IMAGE p c) = c`
  STRIP_ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (p:B->B) c` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; module_basis] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                   `e:A->B->B`; `(e:A->B->B) d`; `IMAGE (p:B->B) c`]
      MODULE_INDEPENDENT_INJECTIVE_PREIMAGE) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
                 `e:A->B->B`; `(e:A->B->B) d`; `IMAGE (p:B->B) c`]
    MODULE_SPAN_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `IMAGE (p:B->B) c`]
    MODULE_SPAN_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`!x y. x IN group_carrier G /\ y IN group_carrier G /\ ~(x = y)
           ==> ~((e:A->B->B) d x = e d y)`;
    `IMAGE ((e:A->B->B) d) (module_span r (G,e) (IMAGE (p:B->B) c)) =
     IMAGE (e d) (group_carrier G)`] THEN
  SET_TAC[]);;

let PID_SATURATED_SUBMODULE_RETRACTION = prove
 (`!(l:L ring) G (e:L->B->B) s n.
        PID l /\ module l (G,e) /\ FINITE s /\ module_basis l (G,e) s /\
        submodule l (G,e) n /\
        (!c x. c IN ring_carrier l /\ ~(c = ring_0 l) /\
               x IN group_carrier G /\ e c x IN n
               ==> x IN n)
        ==> ?r. module_homomorphism l ((G,e),(G,e)) r /\
                (!x. x IN group_carrier G ==> r x IN n) /\
                (!x. x IN n ==> r x = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_domain (l:L ring) /\ noetherian_ring l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING] THEN ASM_MESON_TAC[PID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(n:B->bool) subgroup_of G /\ n normal_subgroup_of G /\
    n SUBSET group_carrier G /\ abelian_group (G:B group)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abelian_group (G:B group)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `Mq = quotient_module (G:B group,(e:L->B->B)) n` THEN
  SUBGOAL_THEN
   `module l (Mq:(B->bool)group#(L->(B->bool)->(B->bool))) /\
    module l (FST Mq,SND Mq) /\
    group_id(FST Mq) = n /\
    group_carrier(FST Mq) = {right_coset G n x | x | x IN group_carrier G} /\
    (!a x. a IN ring_carrier l /\ x IN group_carrier G
           ==> SND Mq a (right_coset G n x) = right_coset G n (e a x)) /\
    module_epimorphism l ((G,e),Mq) (right_coset G n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Mq" THEN REWRITE_TAC[PAIR] THEN
    SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_EPIMORPHISM_RIGHT_COSET;
             ASSUME `module l (G:B group,(e:L->B->B))`;
             ASSUME `submodule l (G:B group,(e:L->B->B)) n`] THEN
    REWRITE_TAC[quotient_module; FST; SND] THEN
    SIMP_TAC[QUOTIENT_GROUP_ID; QUOTIENT_GROUP;
             ASSUME `(n:B->bool) normal_subgroup_of G`] THEN
    ACCEPT_TAC(MATCH_MP QUOTIENT_MODULE_SMUL (CONJ
      (ASSUME `module l (G:B group,(e:L->B->B))`)
      (ASSUME `submodule l (G:B group,(e:L->B->B)) n`)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier G ==> (right_coset G n x = n <=> x IN n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RIGHT_COSET_EQ_SUBGROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_torsion l
      (FST (Mq:(B->bool)group#(L->(B->bool)->(B->bool))),SND Mq) =
    {group_id(FST Mq)}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[module_torsion] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `q:B->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:B` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `a:L` STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `q:B->bool`)) THEN
      UNDISCH_TAC
       `SND (Mq:(B->bool)group#(L->(B->bool)->(B->bool))) a
          (right_coset G n (m:B)) = n` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(e:L->B->B) a m IN group_carrier G` ASSUME_TAC THENL
       [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
          `module l (G:B group,(e:L->B->B))`)) THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        EXISTS_TAC `a:L` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `?x:B. x IN group_carrier G /\ n = right_coset G n x`
      ASSUME_TAC THENL
       [EXISTS_TAC `group_id G:B` THEN REWRITE_TAC[GROUP_ID] THEN
        CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[GROUP_ID] THEN
        ASM_SMT_TAC[subgroup_of];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `ring_1 l:L` THEN REWRITE_TAC[RING_1] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[integral_domain]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:L ring`; `FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`;
        `SND(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`] MODULE_1_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`;
    `SND(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`]
   PID_TORSION_FREE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[PAIR] THEN EXPAND_TAC "Mq" THEN
    MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN
    ASM_REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ASSUME `module_basis l (G:B group,(e:L->B->B)) s`) THEN
    REWRITE_TAC[module_basis] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (ASSUME_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `bq:(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `(FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool))),SND Mq)`;
    `bq:(B->bool)->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[FST; SND] THEN REWRITE_TAC[PAIR] THEN
  ABBREV_TAC
   `iota = \c:(B->bool)->L.
             group_sum (FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))) bq
                       (\x. SND Mq (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `bq:(B->bool)->bool`;
                 `(G:B group,(e:L->B->B))`;
                   `(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`;
                 `right_coset (G:B group) n`; `iota:((B->bool)->L)->B->bool`]
    FREE_MODULE_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[FST] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:((B->bool)->L)->B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) (bq:(B->bool)->bool)`;
                 `(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`;
                   `iota:((B->bool)->L)->B->bool`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `kappa:(B->bool)->(B->bool)->L`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `module_homomorphism l
      ((G:B group,(e:L->B->B)),
       (Mq:(B->bool)group#(L->(B->bool)->(B->bool))))
      (right_coset G n) /\
    module_homomorphism l (Mq,free_module l (bq:(B->bool)->bool))
      (kappa:(B->bool)->(B->bool)->L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `module_epimorphism l
          ((G:B group,(e:L->B->B)),
           (Mq:(B->bool)group#(L->(B->bool)->(B->bool))))
          (right_coset G n)` THEN SIMP_TAC[MODULE_EPIMORPHISM_GEN];
      ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> right_coset G n x IN
            group_carrier(FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))) /\
            (h:((B->bool)->L)->B)
              ((kappa:(B->bool)->(B->bool)->L) (right_coset G n x)) IN
            group_carrier G /\
            right_coset G n (h (kappa (right_coset G n x))) =
            right_coset G n x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:B` THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `(kappa:(B->bool)->(B->bool)->L) (right_coset G n x) IN
      group_carrier(FST(free_module l (bq:(B->bool)->bool)))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
        check (fun th -> can (find_term ((=) `kappa:(B->bool)->(B->bool)->L`))
                           (concl th) &&
                         not(is_forall(concl th)))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `iota:((B->bool)->L)->B->bool`)) (concl th) &&
      can (find_term ((=) `kappa:(B->bool)->(B->bool)->L`)) (lhs(rand(snd(
        strip_forall(concl th))))))) THEN
    UNDISCH_TAC
     `right_coset G n (x:B) IN
      group_carrier(FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool))))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x. group_mul G x
          ((e:L->B->B) (ring_neg l (ring_1 l))
             ((h:((B->bool)->L)->B)
                ((kappa:(B->bool)->(B->bool)->L) (right_coset G n x))))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_neg l (ring_1 l):L IN ring_carrier l` ASSUME_TAC THENL
   [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier G
          ==> right_coset G n (group_mul G x y) =
              group_mul (FST (Mq:(B->bool)group#(L->(B->bool)->(B->bool))))
                (right_coset G n x) (right_coset G n y)`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `module_homomorphism l
        ((G:B group,(e:L->B->B)),
         (Mq:(B->bool)group#(L->(B->bool)->(B->bool))))
        (right_coset G n)`) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; group_homomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`l:L ring`; `G:B group`; `e:L->B->B`; `G:B group`; `e:L->B->B`;
      `\x:B. x`;
      `\x. (e:L->B->B) (ring_neg l (ring_1 l))
             ((h:((B->bool)->L)->B)
               ((kappa:(B->bool)->(B->bool)->L) (right_coset G n x)))`]
      MODULE_HOMOMORPHISM_GROUP_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
    EXISTS_TAC
     `(e:L->B->B) (ring_neg l (ring_1 l)) o (h:((B->bool)->L)->B) o
      (kappa:(B->bool)->(B->bool)->L) o right_coset (G:B group) n` THEN
    ASM_REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,(e:L->B->B))` THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (l:L ring) (bq:(B->bool)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))` THEN
      ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(x:B) IN group_carrier G`) o
      SPEC `x:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `kappa:(B->bool)->(B->bool)->L`)) (concl th) &&
        can (find_term ((=) `h:((B->bool)->L)->B`)) (concl th))) THEN
    ABBREV_TAC
     `y = (h:((B->bool)->L)->B)
            ((kappa:(B->bool)->(B->bool)->L) (right_coset G n x))` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(e:L->B->B) (ring_neg l (ring_1 l)) y IN group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(MATCH_MP MODULE_SMUL (ASSUME
        `module l (G:B group,(e:L->B->B))`)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G x ((e:L->B->B) (ring_neg l (ring_1 l)) y) IN
      group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset G n
        (group_mul G x ((e:L->B->B) (ring_neg l (ring_1 l)) y)) = n`
    MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `group_mul (FST (Mq:(B->bool)group#(L->(B->bool)->(B->bool))))
        (right_coset G n x)
        (SND Mq (ring_neg l (ring_1 l)) (right_coset G n x))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[ASSUME
       `!x y. x IN group_carrier G /\ y IN group_carrier G
              ==> right_coset G n (group_mul G x y) =
                  group_mul (FST (Mq:(B->bool)group#(L->(B->bool)->(B->bool))))
                    (right_coset G n x)
                    (right_coset G n y)`;
       ASSUME `(x:B) IN group_carrier G`;
       ASSUME `(e:L->B->B) (ring_neg l (ring_1 l)) y IN group_carrier G`] THEN
      AP_TERM_TAC THEN
      TRANS_TAC EQ_TRANS
       `SND (Mq:(B->bool)group#(L->(B->bool)->(B->bool)))
          (ring_neg l (ring_1 l)) (right_coset G n (y:B))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        SIMP_TAC[ASSUME
         `!a x. a IN ring_carrier l /\ x IN group_carrier G
                ==> SND (Mq:(B->bool)group#(L->(B->bool)->(B->bool))) a
                      (right_coset G n x) =
                    right_coset G n ((e:L->B->B) a x)`;
         ASSUME `ring_neg l (ring_1 l):L IN ring_carrier l`;
         ASSUME `(y:B) IN group_carrier G`];
        AP_TERM_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `SND (Mq:(B->bool)group#(L->(B->bool)->(B->bool))) (ring_neg l (ring_1 l))
       (right_coset G n x) =
      group_inv (FST Mq) (right_coset G n (x:B))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`l:L ring`; `FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`;
        `SND(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`]
       MODULE_NEG_SMUL) THEN
      MP_TAC(ISPECL
       [`l:L ring`; `FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`;
        `SND(Mq:(B->bool)group#(L->(B->bool)->(B->bool)))`] MODULE_1_SMUL) THEN
      REWRITE_TAC[ASSUME
       `module l
          (FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool))),SND Mq)`] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        SIMP_TAC[th1; th2; RING_1; ASSUME
         `right_coset G n (x:B) IN
          group_carrier(FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool))))`]));
      ALL_TAC] THEN
    SIMP_TAC[GROUP_MUL_RINV; ASSUME
     `right_coset G n (x:B) IN
      group_carrier(FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool))))`] THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset G n (x:B) =
      group_id(FST(Mq:(B->bool)group#(L->(B->bool)->(B->bool))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ASSUME
     `module_homomorphism l
       ((Mq:(B->bool)group#(L->(B->bool)->(B->bool))),free_module l
         (bq:(B->bool)->bool))
        (kappa:(B->bool)->(B->bool)->L)`) THEN
    MP_TAC(ASSUME
     `module_homomorphism l (free_module l (bq:(B->bool)->bool),
        (G:B group,(e:L->B->B))) (h:((B->bool)->L)->B)`) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism; FST] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID (ASSUME
      `module l (G:B group,(e:L->B->B))`)] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Over a PID, the torsion submodule of a finitely generated module has a    *)
(* free complement: lifting a basis of the (free) quotient by the torsion    *)
(* gives a finite independent b with M = torsion + span b, a direct sum.     *)
(* ------------------------------------------------------------------------- *)

let MODULE_SPAN_INDEPENDENT_INTER_TORSION = prove
 (`!r G (e:A->B->B) b.
        integral_domain r /\ module r (G,e) /\ module_independent r (G,e) b
        ==> module_span r (G,e) b INTER module_torsion r (G,e) =
            {group_id G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; module_torsion; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN EXISTS_TAC `ring_1 r:A` THEN
    MODULE_ASM_SIMP_TAC[RING_1] THEN ASM_MESON_TAC[integral_domain]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `b:B->bool`; `x:B`]
    MODULE_SPAN_FINITARY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y:B. y IN t ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
    MODULE_SPAN_FREE_MODULE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
    `(x:B) IN module_span r (G,(e:A->B->B)) t` THEN REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_IMAGE; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B->A`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `module_independent r (G,(e:A->B->B)) t` MP_TAC THENL
   [ASM_SMT_TAC[MODULE_INDEPENDENT_MONO]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`t:B->bool`; `\y. ring_mul r (a:A) ((c:B->A) y)`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [module_independent]) THEN
  ASM_SIMP_TAC[SUBSET_REFL; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ_ID THEN
    MODULE_ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`G:B group`; `G:B group`; `(e:A->B->B) a`; `t:B->bool`;
                 `\y. (e:A->B->B) (c y) y`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `e:A->B->B`] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[o_THM] THEN
  MODULE_ASM_SIMP_TAC[]);;

let PID_MODULE_TORSION_COMPLEMENT = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?b. FINITE b /\ module_independent r (G,e) b /\
                module_torsion r (G,e) INTER module_span r (G,e) b =
                {group_id G} /\
                group_setmul G (module_torsion r (G,e))
                               (module_span r (G,e) b) =
                group_carrier G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    SUBMODULE_MODULE_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `module_torsion r (G,(e:A->B->B)) subgroup_of G /\
                module_torsion r (G,(e:A->B->B)) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group G (module_torsion r (G,(e:A->B->B)))`;
    `\a c. group_setmul G (module_torsion r (G,(e:A->B->B)))
                          (IMAGE ((e:A->B->B) a) c)`]
    PID_TORSION_FREE_FREE) THEN
  REWRITE_TAC[GSYM quotient_module] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; FINITELY_GENERATED_QUOTIENT_MODULE;
               MODULE_TORSION_QUOTIENT_MODULE_TORSION; QUOTIENT_GROUP_ID] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`;
    `quotient_group G (module_torsion r (G,(e:A->B->B)))`;
    `\a c. group_setmul G (module_torsion r (G,(e:A->B->B)))
                          (IMAGE ((e:A->B->B) a) c)`;
    `right_coset G (module_torsion r (G,(e:A->B->B)))`;
    `q:(B->bool)->bool`]
    MODULE_EPIMORPHISM_LIFT_BASIS) THEN
  REWRITE_TAC[GSYM quotient_module] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_EPIMORPHISM_RIGHT_COSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMAGE_INJ_EQ) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[INTER_COMM] THEN
    MATCH_MP_TAC MODULE_SPAN_INDEPENDENT_INTER_TORSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; FORALL_IN_GSPEC] THEN
    ASM_SMT_TAC[GROUP_MUL; SUBMODULE_IMP_SUBSET; MODULE_SPAN_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `right_coset G (module_torsion r (G,(e:A->B->B))) x IN
    IMAGE (right_coset G (module_torsion r (G,e))) (module_span r (G,e) b)`
  MP_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:B group`; `module_torsion r (G,(e:A->B->B))`; `x:B`]
    IN_RIGHT_COSET_SELF) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[right_coset] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> (x:B) IN s ==> x IN t`) THEN
  MATCH_MP_TAC GROUP_SETMUL_MONO THEN
  ASM_REWRITE_TAC[SUBSET_REFL; SING_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphism forms: the span of a finite independent set is isomorphic to  *)
(* the free module on it, and so a finitely generated module over a PID is   *)
(* isomorphic to (torsion) x (span b) with span b free on b.                 *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_ISOMORPHIC_TORSION_FREE = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?b. FINITE b /\ b SUBSET group_carrier G /\
                isomorphic_module r
                 (prod_module
                   (subgroup_generated G (module_torsion r (G,e)),e)
                   (subgroup_generated G (module_span r (G,e) b),e),
                  (G,e)) /\
                isomorphic_module r
                 (free_module r b,
                  (subgroup_generated G (module_span r (G,e) b),e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_TORSION_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_SPAN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`;
                 `module_span r (G,(e:A->B->B)) b`]
    MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM) THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION; SUBMODULE_MODULE_SPAN;
               PID_IMP_INTEGRAL_DOMAIN] THEN
  REWRITE_TAC[isomorphic_module; prod_module; FREE_MODULE] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Towards the primary decomposition: a finitely generated torsion module    *)
(* over a domain has a nonzero annihilator, as has the torsion submodule of  *)
(* any finitely generated module over a domain                               *)
(* (FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR), and if ab annihilates M  *)
(* with a,b coprime in a Bezout ring then M is the direct sum of the         *)
(* kernels of a, b.                                                          *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_TORSION_MODULE_ANNIHILATOR = prove
 (`!r G (e:A->B->B).
        integral_domain r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = group_carrier G
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                !x. x IN group_carrier G ==> e a x = group_id G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC)
                    MP_TAC))) THEN
  SUBGOAL_THEN
   `!h. FINITE h
        ==> h SUBSET module_torsion r (G,e)
            ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                    !x. x IN h ==> (e:A->B->B) a x = group_id G`
  (MP_TAC o SPEC `g:B->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `ring_1 r:A` THEN
      REWRITE_TAC[NOT_IN_EMPTY; RING_1] THEN
      ASM_MESON_TAC[integral_domain];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:B`; `h:B->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[INSERT_SUBSET] THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(y:B) IN module_torsion r (G,(e:A->B->B))` THEN
    REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `ring_mul r a c:A` THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FORALL_IN_INSERT] THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(h:B->bool) SUBSET module_torsion r (G,(e:A->B->B))` THEN
      REWRITE_TAC[module_torsion; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul r a c = ring_mul r c (a:A)` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      MODULE_ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `module_span r (G,e) g SUBSET
    {x | x IN group_carrier G /\ (e:A->B->B) a x IN {group_id G}}`
  MP_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[SUBMODULE_SMUL_PREIMAGE; SUBMODULE_TRIVIAL] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN SIMP_TAC[]]);;

let FINITELY_GENERATED_MODULE_TORSION_ANNIHILATOR = prove
 (`!r G (e:A->B->B).
        integral_domain r /\ module r (G,e) /\
        finitely_generated_module r (G,e)
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                !x. x IN module_torsion r (G,e) ==> e a x = group_id G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [integral_domain]) THEN
  SUBGOAL_THEN `submodule r (G,e) (module_torsion r (G,(e:A->B->B)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET group_carrier G
            ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                    !x. x IN module_span r (G,e) t /\
                        x IN module_torsion r (G,(e:A->B->B))
                        ==> e a x = group_id G`
  (MP_TAC o SPEC `s:B->bool`) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
    REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 r:A` THEN ASM_REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `x:B = group_id G` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `{}:B->bool`;
                     `{group_id G:B}`] MODULE_SPAN_MINIMAL) THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET] THEN
      ASM SET_TAC[];
      ASM_MESON_TAC[MODULE_SMUL_ID; RING_1]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:B`; `t:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")))) THEN
  SUBGOAL_THEN `submodule r (G,e) (module_span r (G,(e:A->B->B)) t)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `?c. c IN ring_carrier r /\ ~(c = ring_0 r) /\
        (e:A->B->B) c m IN module_span r (G,e) t` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_mul r a c:A` THEN ASM_SIMP_TAC[RING_MUL] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `y:B`
      STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G /\ (x:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET];
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[MODULE_SMUL; GROUP_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) (ring_mul r a c) x = e a (e c x)`
    SUBST1_TAC THENL [ASM_SMT_TAC[MODULE_MUL_SMUL]; ALL_TAC] THEN
    USE_THEN "ih" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ALL_TAC;
      UNDISCH_TAC `submodule r (G,e) (module_torsion r (G,(e:A->B->B)))` THEN
      REWRITE_TAC[submodule] THEN ASM_MESON_TAC[]] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `x:B`)) THEN
    SUBGOAL_THEN
     `(e:A->B->B) c (group_mul G (e d m) y) =
      group_mul G (e d (e c m)) (e c y)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL_MUL; MODULE_SMUL; MODULE_SMUL_SMUL_SYM];
      ALL_TAC] THEN
    UNDISCH_TAC `submodule r (G,e) (module_span r (G,(e:A->B->B)) t)` THEN
    REWRITE_TAC[submodule] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `y:B`
    STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `submodule r (G,e) (module_span r (G,(e:A->B->B)) t)` THEN
  REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d:A = ring_0 r` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `group_mul G ((e:A->B->B) (ring_mul r b d) m) (e b y) = group_id G`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `group_id G:B`)) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
        MODULE_SMUL_MUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
        MODULE_MUL_SMUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_mul r b d) m IN group_carrier G /\
      (e:A->B->B) b y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SMUL; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) (ring_mul r b d) m IN module_span r (G,e) t`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:B group`; `(e:A->B->B) (ring_mul r b d) m`;
                     `(e:A->B->B) b y`] GROUP_RINV_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r b d:A` o
      REWRITE_RULE[NOT_EXISTS_THM] o check (is_neg o concl)) THEN
    ASM_SIMP_TAC[RING_MUL] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x:B = y` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th;
                                        GROUP_MUL_LID]);
    USE_THEN "ih" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULE_COPRIME_KERNEL_DECOMPOSITION = prove
 (`!r G (e:A->B->B) a b.
        bezout_ring r /\ module r (G,e) /\ ring_coprime r (a,b) /\
        (!x. x IN group_carrier G ==> e (ring_mul r a b) x = group_id G)
        ==> {x | x IN group_carrier G /\ e a x = group_id G} INTER
            {x | x IN group_carrier G /\ e b x = group_id G} =
            {group_id G} /\
            group_setmul G {x | x IN group_carrier G /\ e a x = group_id G}
                           {x | x IN group_carrier G /\ e b x = group_id G} =
            group_carrier G`,
  REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[BEZOUT_RING_COPRIME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier G ==> (e:A->B->B) a (e b y) = group_id G) /\
    (!y. y IN group_carrier G ==> e b (e a y) = group_id G)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THENL
     [MODULE_ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_mul r a b = ring_mul r b (a:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN EQ_TAC THENL
     [STRIP_TAC; DISCH_THEN SUBST1_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_ID]] THEN
    SUBGOAL_THEN
     `x = (e:A->B->B) (ring_add r (ring_mul r u a) (ring_mul r v b)) x`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_add r (ring_mul r u a) (ring_mul r v b) = ring_1 r:A`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]];
      MODULE_ASM_SIMP_TAC[RING_MUL; GROUP_MUL_LID; GROUP_ID]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    MESON_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G ((e:A->B->B) (ring_mul r b v) x) (e (ring_mul r a u) x) = x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `(e:A->B->B) (ring_add r (ring_mul r b v) (ring_mul r a u)) x` THEN
    CONJ_TAC THENL [MODULE_ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add r (ring_mul r b v) (ring_mul r a u) = ring_1 r:A`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[RING_ADD_SYM; RING_MUL]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(e:A->B->B) (ring_mul r b v) x`; `(e:A->B->B) (ring_mul r a u) x`] THEN
  ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Primary decomposition: a finitely generated torsion module over a PID is  *)
(* isomorphic to the direct sum of its p-primary components, for finitely    *)
(* many pairwise non-associate primes p. This goes via a decomposition for   *)
(* a family of pairwise coprime elements whose product annihilates M, and    *)
(* the factorization of a nonzero element of a UFD into prime powers.        *)
(* ------------------------------------------------------------------------- *)

let MODULE_COPRIME_KERNEL_TRIVIAL = prove
 (`!r G (e:A->B->B) a b x.
        bezout_ring r /\ module r (G,e) /\ ring_coprime r (a,b) /\
        x IN group_carrier G /\ e a x = group_id G /\ e b x = group_id G
        ==> x = group_id G`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `bezout_ring(r:A ring)` THEN
  ASM_SIMP_TAC[BEZOUT_RING_COPRIME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))))
   STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `x = (e:A->B->B) (ring_add r (ring_mul r a u) (ring_mul r b v)) x`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul r a u = ring_mul r u (a:A) /\
                ring_mul r b v = ring_mul r v (b:A)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [ASM_MESON_TAC[RING_MUL_SYM]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[RING_MUL; GROUP_MUL_LID; GROUP_ID]);;

let MODULE_COPRIME_FAMILY_UNIQUE = prove
 (`!r G (e:A->B->B) k (q:K->A) y.
        PID r /\ module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> q i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j) ==> ring_coprime r (q i,q j)) /\
        (!i. i IN k
             ==> y i IN group_carrier G /\ e (q i) (y i) = group_id G) /\
        group_sum G k y = group_id G
        ==> !i. i IN k ==> y i = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MATCH_MP_TAC MODULE_COPRIME_KERNEL_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `e:A->B->B`; `(q:K->A) i`;
    `ring_product r (k DELETE i) (q:K->A)`] THEN
  ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_COPRIME_PRODUCT THEN
    ASM_SIMP_TAC[PID_IMP_UFD; FINITE_DELETE; IN_DELETE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN k /\ ~(j = i)
        ==> (e:A->B->B) (ring_product r (k DELETE i) (q:K->A)) ((y:K->B) j) =
            group_id G`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k DELETE (i:K) = j INSERT ((k DELETE i) DELETE j)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    MP_TAC(ISPECL [`r:A ring`; `(q:K->A) j`;
                   `ring_product r ((k DELETE i) DELETE j) (q:K->A)`]
      RING_MUL_SYM) THEN
    ASM_SIMP_TAC[RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:B group`; `G:B group`;
                 `(e:A->B->B) (ring_product r (k DELETE i) (q:K->A))`;
                 `k:K->bool`; `y:K->B`] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`; `e:A->B->B`] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN
    ASM_REWRITE_TAC[RING_PRODUCT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_PRODUCT] THEN
  SUBGOAL_THEN
   `group_sum G k ((e:A->B->B) (ring_product r (k DELETE i) (q:K->A)) o
                   (y:K->B)) =
    group_sum G {i} (e (ring_product r (k DELETE i) (q:K->A)) o y)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
    ASM_SIMP_TAC[SING_SUBSET; IN_SING; o_THM];
    REWRITE_TAC[GROUP_SUM_SING; o_THM] THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT] THEN MESON_TAC[]]);;

let MODULE_COPRIME_FAMILY_EXISTS = prove
 (`!r G (e:A->B->B) k (q:K->A).
        PID r /\ module r (G,e) /\ FINITE k /\
        (!i. i IN k ==> q i IN ring_carrier r) /\
        (!i j. i IN k /\ j IN k /\ ~(i = j) ==> ring_coprime r (q i,q j))
        ==> !x. x IN group_carrier G /\ e (ring_product r k q) x = group_id G
                ==> ?y. (!i. i IN k ==> y i IN group_carrier G /\
                                        e (q i) (y i) = group_id G) /\
                        group_sum G k y = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  ONCE_REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`q:K->A`,`q:K->A`) THEN UNDISCH_TAC `FINITE(k:K->bool)` THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_PRODUCT_CLAUSES;
                GROUP_SUM_CLAUSES_EXISTS] THEN
    X_GEN_TAC `x:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MODULE_ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `k:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `q:K->A` THEN REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
   (free_in `ring_product r (j INSERT k) (q:K->A)` o concl)) THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN DISCH_TAC THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `q:K->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "IH") THEN
  SUBGOAL_THEN `ring_coprime r ((q:K->A) j,ring_product r k q)` MP_TAC THENL
   [MATCH_MP_TAC RING_COPRIME_PRODUCT THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING; RING_PRODUCT]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier r
        ==> (e:A->B->B) (ring_mul r ((q:K->A) j) (ring_product r k q))
                        (e c x) = group_id G /\
            e (ring_mul r (ring_product r k q) (q j)) (e c x) = group_id G`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul r (ring_product r k q) ((q:K->A) j) =
      ring_mul r (q j) (ring_product r k q)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[RING_PRODUCT];
      REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `ring_mul r ((q:K->A) j) (ring_product r k q)`;
                   `{group_id G:B}`] SUBMODULE_SMUL_PREIMAGE) THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL; RING_MUL; RING_PRODUCT] THEN
    REWRITE_TAC[submodule; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC
   `(e:A->B->B) ((q:K->A) j) (e u x)`) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      C MP (ASSUME `(u:A) IN ring_carrier r`) o SPEC `u:A`) THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT; RING_MUL];
    DISCH_THEN(X_CHOOSE_THEN `z:K->B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `\i. if i = j then (e:A->B->B) (ring_product r k (q:K->A)) (e v x)
        else (z:K->B) i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MODULE_ASM_SIMP_TAC[RING_PRODUCT];
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      C MP (ASSUME `(v:A) IN ring_carrier r`) o SPEC `v:A`) THEN
    MODULE_ASM_SIMP_TAC[RING_PRODUCT; RING_MUL];
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i:K = j)` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
    ABELIAN_GROUP_SUM_CLAUSES (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; DISCH_THEN SUBST1_TAC] THEN
  MODULE_ASM_SIMP_TAC[RING_PRODUCT] THEN
  SUBGOAL_THEN
   `group_sum G k
     (\i. if i = j then (e:A->B->B) (ring_product r k (q:K->A)) (e v x)
          else (z:K->B) i) =
    group_sum G k z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i:K = j)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `x = (e:A->B->B) (ring_add r (ring_mul r (ring_product r k (q:K->A)) v)
                               (ring_mul r (q j) u)) x`
  (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
  THENL
   [SUBGOAL_THEN
     `ring_add r (ring_mul r (ring_product r k (q:K->A)) v)
                 (ring_mul r (q j) u) = ring_1 r`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_ADD_SYM; RING_MUL; RING_PRODUCT];
      MODULE_ASM_SIMP_TAC[]];
    MODULE_ASM_SIMP_TAC[RING_MUL; RING_PRODUCT]]);;

let module_primary_component = new_definition
 `module_primary_component r (G:B group,e:A->B->B) p =
        {x | x IN group_carrier G /\ ?n. e (ring_pow r p n) x = group_id G}`;;

let SUBMODULE_MODULE_PRIMARY_COMPONENT = prove
 (`!r G (e:A->B->B) p.
        module r (G,e) /\ p IN ring_carrier r
        ==> submodule r (G,e) (module_primary_component r (G,e) p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[submodule; subgroup_of; module_primary_component; SUBSET;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    EXISTS_TAC `0` THEN MODULE_ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN EXISTS_TAC `n:num` THEN
    MODULE_ASM_SIMP_TAC[RING_POW; GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `m:num`))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN EXISTS_TAC `m + n:num` THEN
    SUBGOAL_THEN
     `(e:A->B->B) (ring_pow r p (m + n)) x = group_id G /\
      e (ring_pow r p (m + n)) y = group_id G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
        MODULE_ASM_SIMP_TAC[RING_POW];
        ASM_SIMP_TAC[RING_POW_ADD] THEN MODULE_ASM_SIMP_TAC[RING_POW]];
      MODULE_ASM_SIMP_TAC[RING_POW; GROUP_MUL_LID; GROUP_ID]];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`))) THEN
    MODULE_ASM_SIMP_TAC[] THEN EXISTS_TAC `n:num` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_pow r p n:A`; `a:A`; `x:B`] o
      MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[]]);;

let PID_TORSION_MODULE_PRIMARY_DECOMPOSITION = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        module_torsion r (G,e) = group_carrier G
        ==> ?P. FINITE P /\ (!p. p IN P ==> ring_prime r p) /\
                (!p q. p IN P /\ q IN P /\ ~(p = q)
                       ==> ~ring_associates r p q) /\
                module_isomorphism r
                 (sum_module P
                   (\p. subgroup_generated G
                         (module_primary_component r (G,e) p),e),
                  (G,e))
                 (\y. group_sum G P y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    FINITELY_GENERATED_TORSION_MODULE_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`] UFD_PRIME_POWER_FACTORIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_UFD] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `n:A->num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p:A. p IN P ==> p IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_PRIMARY_COMPONENT] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:A->bool`;
                   `\p:A. ring_pow r p ((n:A->num) p)`]
      MODULE_COPRIME_FAMILY_EXISTS) THEN
    ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_DIVIDES_ASSOCIATES) THEN
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r a c = ring_mul r c (a:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN
      REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
      MESON_TAC[]];
    X_GEN_TAC `y:A->B` THEN
    REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->num` o
      REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
      ASSUME_TAC) THEN
    MATCH_MP_TAC MODULE_COPRIME_FAMILY_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `e:A->B->B`; `\p:A. ring_pow r p ((m:A->num) p)`] THEN
    ASM_SIMP_TAC[RING_POW] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Towards the cyclic decomposition of p-primary modules: the order of a     *)
(* p-primary element, and the key splitting step: a maximal N with           *)
(* N INTER rx = {0} complements rx when x has maximal order p^n.             *)
(* ------------------------------------------------------------------------- *)

let PID_PRIMARY_ELEMENT_ORDER = prove
 (`!r G (e:A->B->B) p x.
        PID r /\ module r (G,e) /\ ring_prime r p /\
        x IN group_carrier G /\ (?n. e (ring_pow r p n) x = group_id G)
        ==> ?n. !a. a IN ring_carrier r
                    ==> (e a x = group_id G <=>
                         ring_divides r (ring_pow r p n) a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  EXISTS_TAC `n:num` THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
  EQ_TAC THENL
   [DISCH_TAC;
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r p n) c = ring_mul r (c:A) (ring_pow r p n)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      MODULE_ASM_SIMP_TAC[RING_POW]]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~ring_divides r (ring_pow r p 0) (a:A)` THEN
    ASM_REWRITE_TAC[ring_pow; RING_DIVIDES_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. ~ring_divides r (ring_pow r p (SUC j)) (a:A)` MP_TAC THENL
   [EXISTS_TAC `n - 1` THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "minj"))) THEN
  SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    REMOVE_THEN "minj" (MP_TAC o SPEC `n - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r p j) (a:A)` MP_TAC THENL
   [ASM_CASES_TAC `j = 0` THENL
     [ASM_REWRITE_TAC[ring_pow; RING_DIVIDES_1];
      REMOVE_THEN "minj" (MP_TAC o SPEC `j - 1`) THEN
      ASM_SIMP_TAC[ARITH_RULE `~(j = 0) ==> j - 1 < j /\ SUC(j - 1) = j`]];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':A` STRIP_ASSUME_TAC o
    CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `~ring_divides r p (a':A)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `~ring_divides r (ring_pow r p (SUC j)) (a:A)` THEN
    ASM_REWRITE_TAC[ring_divides; ring_pow] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN EXISTS_TAC `c:A` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime r (ring_pow r p n,a':A)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_COPRIME_LPOW THEN ASM_SIMP_TAC[PID_IMP_UFD] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `a':A`] RING_IRREDUCIBLE_COPRIME_EQ) THEN
    ASM_SMT_TAC[PID_IRREDUCIBLE_EQ_PRIME];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MODULE_COPRIME_KERNEL_TRIVIAL THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `e:A->B->B`; `ring_pow r p n:A`; `a':A`] THEN
  ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN MODULE_ASM_SIMP_TAC[RING_POW] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      SPECL [`ring_pow r p n:A`; `ring_pow r p j:A`; `x:B`] o
      MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_ASM_SIMP_TAC[RING_POW];
    FIRST_ASSUM(MP_TAC o SPECL [`a':A`; `ring_pow r p j:A`; `x:B`] o
      MATCH_MP MODULE_SMUL_SMUL_SYM) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`ring_pow r p j:A`; `a':A`; `x:B`] o
      MATCH_MP MODULE_MUL_SMUL) THEN
    ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[]]);;

let SUBMODULE_PRIME_POWER_STEP = prove
 (`!r G (e:A->B->B) p n s w.
        module r (G,e) /\ p IN ring_carrier r /\
        submodule r (G,e) s /\ submodule r (G,e) w /\ w SUBSET s /\
        ~(s SUBSET w) /\
        (!y. y IN s ==> e (ring_pow r p n) y = group_id G)
        ==> ?y. y IN s /\ ~(y IN w) /\ e p y IN w`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SUBSET] o check (is_neg o concl)) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `w:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?j. (e:A->B->B) (ring_pow r p j) y0 IN w` MP_TAC THENL
   [EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(e:A->B->B) (ring_pow r p 0) y0 IN w` THEN
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN `(y0:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r p j = ring_mul r (p:A) (ring_pow r p (j - 1))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [MATCH_MP (ARITH_RULE `~(j = 0) ==> j = SUC(j - 1)`) th]) THEN
    REWRITE_TAC[ring_pow];
    ALL_TAC] THEN
  EXISTS_TAC `(e:A->B->B) (ring_pow r p (j - 1)) y0` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW];
    REMOVE_THEN "min" (MP_TAC o SPEC `j - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(j = 0) ==> j - 1 < j`];
    UNDISCH_TAC `(e:A->B->B) (ring_pow r p j) y0 IN w` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y0:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; MODULE_ASM_SIMP_TAC[RING_POW]]]);;

let PID_PRIMARY_CYCLIC_COMPLEMENT_CORE = prove
 (`!r G (e:A->B->B) p s x n N W.
        PID r /\ module r (G,e) /\ ring_prime r p /\ submodule r (G,e) s /\
        x IN s /\ ~(n = 0) /\
        (!a. a IN ring_carrier r
             ==> (e a x = group_id G <=> ring_divides r (ring_pow r p n) a)) /\
        (!y. y IN s ==> e (ring_pow r p n) y = group_id G) /\
        submodule r (G,e) N /\ N SUBSET s /\
        N INTER module_span r (G,e) {x} = {group_id G} /\
        (!N'. submodule r (G,e) N' /\ N' SUBSET s /\
              N' INTER module_span r (G,e) {x} = {group_id G}
              ==> ~(N PSUBSET N')) /\
        submodule r (G,e) W /\ W SUBSET s /\ x IN W /\ N SUBSET W /\
        (!z. z IN W
             ==> ?a w. a IN ring_carrier r /\ w IN N /\
                       z = group_mul G (e a x) w)
        ==> W = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`]
    SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`]
    SUBMODULE_CLOSED) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `W:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:B. u IN group_carrier G /\ v IN group_carrier G
            ==> group_mul G (group_mul G u v) (group_inv G u) = v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G u v = group_mul G v (u:B)` SUBST1_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                   GROUP_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sing") THEN
  SUBGOAL_THEN
   `!t. t IN N /\ (?c. c IN ring_carrier r /\ t = (e:A->B->B) c x)
        ==> t = group_id G`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`; `n:num`;
                 `s:B->bool`; `W:B->bool`] SUBMODULE_PRIME_POWER_STEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `(W:B->bool) SUBSET s /\ ~(W = s) ==> ~(s SUBSET W)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:A->B->B) p y` o
    check (fun th -> is_exists(rand(snd(strip_forall(concl th)))))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r p n = ring_mul r (ring_pow r p (n - 1)) (p:A)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [MATCH_MP (ARITH_RULE `~(n = 0) ==> n = SUC(n - 1)`) th]) THEN
    REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((e:A->B->B) (ring_pow r p (n - 1)) (e a x))
                (e (ring_pow r p (n - 1)) z) = group_id G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(e:A->B->B) (ring_pow r p n) y` THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[RING_POW] THEN
      UNDISCH_TAC `(e:A->B->B) p y = group_mul G (e a x) z` THEN
      DISCH_THEN SUBST1_TAC THEN MODULE_ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->B->B) (ring_mul r (ring_pow r p (n - 1)) a) x = group_id G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:B group`;
                     `(e:A->B->B) (ring_pow r p (n - 1)) (e a x)`;
                     `(e:A->B->B) (ring_pow r p (n - 1)) z`]
        GROUP_RINV_UNIQUE) THEN
      MODULE_ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_POW];
      EXISTS_TAC `ring_mul r (ring_pow r p (n - 1)) a:A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides r p (a:A)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul r (ring_pow r p (n - 1)) a:A` o
      check (free_in `ring_divides r (ring_pow r (p:A) n)` o concl)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `ring_pow r p (n - 1):A`] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; INTEGRAL_DOMAIN_POW_EQ_0] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl) o
      check (free_in `c:A` o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_ASSOC; RING_POW];
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2)] THEN
  SUBGOAL_THEN `(e:A->B->B) b x IN group_carrier G` ASSUME_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?y'. y' IN s /\ (e:A->B->B) p y' IN N /\ ~(y' IN W)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `group_mul G (y:B) (group_inv G ((e:A->B->B) b x))` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MODULE_ASM_SIMP_TAC[GROUP_INV];
      DISCH_TAC THEN UNDISCH_TAC `~((y:B) IN W)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `y = group_mul G (group_mul G y (group_inv G ((e:A->B->B) b x)))
                        (e b x)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
          check (free_in `group_mul (G:B group)` o concl) o
          check (free_in `W:B->bool` o concl)) THEN
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y':B) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(module_span r (G,(e:A->B->B)) (y' INSERT N) INTER
      module_span r (G,e) {x} = {group_id G})`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `module_span r (G,(e:A->B->B)) (y' INSERT N)` o
     check (fun th -> is_neg(rand(snd(strip_forall(concl th)))))) THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q /\ s ==> ~r) ==> ~s`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `(y:B) IN s /\ N SUBSET s ==> c INTER (y INSERT N) SUBSET s`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[PSUBSET_ALT] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `group_carrier G INTER ((y':B) INSERT N)` THEN
        REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
        MATCH_MP_TAC(SET_RULE
         `N SUBSET c ==> N SUBSET c INTER ((y:B) INSERT N)`) THEN
        ASM_REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
        EXISTS_TAC `y':B` THEN CONJ_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
          ASM_REWRITE_TAC[IN_INTER; IN_INSERT];
          ASM_SMT_TAC[SUBSET]]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
   `~(A INTER B = {i:B}) ==> i IN A /\ i IN B
    ==> ?t. t IN A /\ t IN B /\ ~(t = i)`)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                 `y':B`] MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "sing" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) ASSUME_TAC))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `t:B` && free_in `c:A` (concl th))) THEN
  SUBGOAL_THEN
   `(w:B) IN group_carrier G /\ (e:A->B->B) d y' IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; MODULE_ASM_SIMP_TAC[]]; ALL_TAC] THEN
  ASM_CASES_TAC `ring_divides r p (d:A)` THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
    DISCH_THEN(X_CHOOSE_THEN `d':A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC) o CONJUNCT2 o CONJUNCT2) THEN
    UNDISCH_TAC `~((e:A->B->B) c x = group_id G)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (free_in `N:B->bool` o concl) o
      check (fun th -> is_eq(rand(snd(strip_forall(concl th)))))) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o check (is_eq o concl) o
        check (free_in `w:B` o concl) o check (free_in `c:A` o concl)) THEN
      SUBGOAL_THEN `(e:A->B->B) (ring_mul r p d') y' IN N`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      SUBGOAL_THEN `ring_mul r p d' = ring_mul r d' (p:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime r (p:A,d)` MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `p:A`; `d:A`] RING_IRREDUCIBLE_COPRIME_EQ) THEN
    ASM_SMT_TAC[PID_IRREDUCIBLE_EQ_PRIME];
    ASM_SIMP_TAC[BEZOUT_RING_COPRIME; PID_IMP_BEZOUT_RING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(e:A->B->B) d y' = group_mul G (e c x) (group_inv G w)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl) o
      check (free_in `c:A` o concl)) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_RID];
    UNDISCH_THEN `(e:A->B->B) c x = group_mul G (e d y') w` (K ALL_TAC)] THEN
  UNDISCH_TAC `~((y':B) IN W)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `y' = (e:A->B->B) (ring_add r (ring_mul r u p) (ring_mul r v d)) y'`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `ring_add r (ring_mul r u p) (ring_mul r v d) = ring_1 r:A`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[RING_MUL] THEN
  MP_TAC(ASSUME `(N:B->bool) SUBSET W`) THEN REWRITE_TAC[SUBSET] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) c x IN W /\ e v w IN W` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cyclic decomposition of a finitely generated p-primary module over a PID: *)
(* it is the internal direct sum of cyclic submodules r x_i, where x_i is    *)
(* nonzero with annihilator (p^n_i). Induction on the number of generators   *)
(* inside the fixed ambient module (no change of type).                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_CYCLIC_DECOMPOSITION_INSERT = prove
 (`!r G (e:A->B->B) N x m (xs:num->B).
        module r (G,e) /\ submodule r (G,e) N /\ x IN group_carrier G /\
        N INTER module_span r (G,e) {x} = {group_id G} /\
        (!i. 1 <= i /\ i <= m ==> xs i IN N) /\
        (!z. z IN N
             ==> ?y. (!i. 1 <= i /\ i <= m
                          ==> y i IN module_span r (G,e) {xs i}) /\
                     group_sum G (1..m) y = z) /\
        (!y. (!i. 1 <= i /\ i <= m ==> y i IN module_span r (G,e) {xs i}) /\
             (?i. 1 <= i /\ i <= m /\ ~(y i = group_id G))
             ==> ~(group_sum G (1..m) y = group_id G))
        ==> (!z. z IN module_span r (G,e) (x INSERT N)
                 ==> ?y. (!i. 1 <= i /\ i <= SUC m
                              ==> y i IN module_span r (G,e)
                                          {if i = SUC m then x else xs i}) /\
                         group_sum G (1..SUC m) y = z) /\
            (!y. (!i. 1 <= i /\ i <= SUC m
                      ==> y i IN module_span r (G,e)
                                  {if i = SUC m then x else xs i}) /\
                 (?i. 1 <= i /\ i <= SUC m /\ ~(y i = group_id G))
                 ==> ~(group_sum G (1..SUC m) y = group_id G))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E")
    (LABEL_TAC "U"))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_SPAN_SING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sing") THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= m
        ==> module_span r (G,(e:A->B->B)) {xs i} SUBSET N`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER; IN_SING] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. (!i. 1 <= i /\ i <= m
             ==> y i IN module_span r (G,(e:A->B->B)) {(xs:num->B) i})
        ==> group_sum G (1..m) y IN N`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t:B. t IN N`; `G:B group`; `1..m`; `y:num->B`]
      GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y (SUC m) IN group_carrier G
        ==> group_sum G (1..SUC m) y =
            group_mul G (y (SUC m)) (group_sum G (1..m) (y:num->B))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_RULE `1 <= SUC m`] THEN
    MP_TAC(ISPECL [`G:B group`; `SUC m`; `1..m`; `y:num->B`]
      ABELIAN_GROUP_SUM_CLAUSES) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; IN_NUMSEG] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                   `x:B`] MODULE_SPAN_INSERT_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `w:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)))) THEN
    REMOVE_THEN "E" (MP_TAC o SPEC `w:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:num->B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. if i = SUC m then (e:A->B->B) a x else y0 i` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THENL
       [REMOVE_THEN "sing" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) a x IN group_carrier G` ASSUME_TAC THENL
     [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    UNDISCH_THEN `group_sum G (1..m) (y0:num->B) = w` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `y:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comp") ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:num->B) (SUC m) IN module_span r (G,(e:A->B->B)) {x}`
  ASSUME_TAC THENL
   [USE_THEN "comp" (MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= m
        ==> (y:num->B) i IN module_span r (G,(e:A->B->B)) {xs i}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(i = SUC m) /\ i <= SUC m` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REMOVE_THEN "comp" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:num->B) (SUC m) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:num->B) (SUC m) = group_id G` ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:B group`; `(y:num->B) (SUC m)`;
                   `group_sum G (1..m) (y:num->B)`] GROUP_RINV_UNIQUE) THEN
    ASM_SIMP_TAC[GROUP_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G ((y:num->B) (SUC m)) (group_sum G (1..m) y) = group_id G` THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_SUM] THEN DISCH_TAC THEN
  REMOVE_THEN "U" (MP_TAC o SPEC `y:num->B`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i = SUC m` THENL [ASM_SMT_TAC[]; ASM_ARITH_TAC]);;

let MODULE_COMPLEMENT_GENERATORS = prove
 (`!r G (e:A->B->B) x g N.
        module r (G,e) /\ submodule r (G,e) N /\ x IN group_carrier G /\
        FINITE g /\ g SUBSET group_carrier G /\
        N INTER module_span r (G,e) {x} = {group_id G} /\
        module_span r (G,e) (x INSERT N) = module_span r (G,e) (x INSERT g)
        ==> ?h. FINITE h /\ CARD h <= CARD g /\ h SUBSET N /\
                module_span r (G,e) h = N`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`]
    SUBMODULE_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`; `x:B`]
    MODULE_SPAN_INSERT_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "char") THEN
  SUBGOAL_THEN
   `!z. z IN g
        ==> ?a w. a IN ring_carrier r /\ w IN N /\
                  z = group_mul G ((e:A->B->B) a x) w`
  MP_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    REMOVE_THEN "char" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER; IN_INSERT] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `az:B->A` (X_CHOOSE_TAC `wz:B->B`) o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REMOVE_THEN "char" (K ALL_TAC) THEN
  EXISTS_TAC `IMAGE (wz:B->B) g` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; CARD_IMAGE_LE] THEN
  SUBGOAL_THEN `IMAGE (wz:B->B) g SUBSET N` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `module_span r (G,(e:A->B->B)) (IMAGE (wz:B->B) g) SUBSET N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `w:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:B) IN module_span r (G,(e:A->B->B)) (x INSERT g)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (free_in `x INSERT (g:B->bool)` o concl)) THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER; IN_INSERT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(v:B) IN module_span r (G,(e:A->B->B)) (x INSERT IMAGE (wz:B->B) g)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`;
                   `module_span r (G,(e:A->B->B))
                      (x INSERT IMAGE (wz:B->B) g)`]
      MODULE_SPAN_MINIMAL) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    ANTS_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (is_forall o concl) o
      check (free_in `wz:B->B` o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (fun th -> can (term_match []
       `!s x y. x IN module_span r (G,(e:A->B->B)) s /\
                y IN module_span r (G,e) s
                ==> group_mul G x y IN module_span r (G,e) s`)
       (concl th))) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
        check (fun th -> can (term_match []
         `!s a x. a IN ring_carrier r /\ x IN module_span r (G,e) s
                  ==> (e:A->B->B) a x IN module_span r (G,e) s`) (concl th)))
      THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    REWRITE_TAC[IN_INTER; IN_INSERT; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_SPAN_INSERT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `h':B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h':B) IN N /\ h' IN group_carrier G` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_mul G (w:B) (group_inv G h') = group_id G` MP_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s'. t IN N /\ t IN s' /\ N INTER s' = {i} ==> t = (i:B)`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {x}` THEN
    ASM_SIMP_TAC[MODULE_SPAN_SING; IN_ELIM_THM] THEN
    EXISTS_TAC `ring_add r a b:A` THEN ASM_SIMP_TAC[RING_ADD] THEN
    MODULE_ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                        GROUP_MUL_RID; GROUP_MUL];
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `w:B`; `group_inv G (h':B)`]
      GROUP_RINV_UNIQUE) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN ASM_SMT_TAC[]]);;

let PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT = prove
 (`!r G (e:A->B->B) p.
        PID r /\ module r (G,e) /\ noetherian_module r (G,e) /\
        ring_prime r p
        ==> !k g. FINITE g /\ CARD g <= k /\ g SUBSET group_carrier G /\
                  (!y. y IN module_span r (G,e) g
                       ==> ?n. e (ring_pow r p n) y = group_id G)
                  ==> ?m (xs:num->B) d.
                        (!i. 1 <= i /\ i <= m
                             ==> xs i IN module_span r (G,e) g /\ 1 <= d i /\
                                 !a. a IN ring_carrier r
                                     ==> (e a (xs i) = group_id G <=>
                                          ring_divides r
                                           (ring_pow r p (d i)) a)) /\
                        (!z. z IN module_span r (G,e) g
                             ==> ?y. (!i. 1 <= i /\ i <= m
                                          ==> y i IN
                                              module_span r (G,e) {xs i}) /\
                                     group_sum G (1..m) y = z) /\
                        (!y. (!i. 1 <= i /\ i <= m
                                  ==> y i IN module_span r (G,e) {xs i}) /\
                             (?i. 1 <= i /\ i <= m /\ ~(y i = group_id G))
                             ==> ~(group_sum G (1..m) y = group_id G))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  SUBGOAL_THEN
   `!g. (!z:B. z IN g ==> z = group_id G)
        ==> ?m (xs:num->B) d.
              (!i. 1 <= i /\ i <= m
                   ==> xs i IN module_span r (G,(e:A->B->B)) g /\ 1 <= d i /\
                       !a. a IN ring_carrier r
                           ==> (e a (xs i) = group_id G <=>
                                ring_divides r (ring_pow r p (d i)) a)) /\
              (!z. z IN module_span r (G,e) g
                   ==> ?y. (!i. 1 <= i /\ i <= m
                                ==> y i IN module_span r (G,e) {xs i}) /\
                           group_sum G (1..m) y = z) /\
              (!y. (!i. 1 <= i /\ i <= m
                        ==> y i IN module_span r (G,e) {xs i}) /\
                   (?i. 1 <= i /\ i <= m /\ ~(y i = group_id G))
                   ==> ~(group_sum G (1..m) y = group_id G))`
  (LABEL_TAC "triv") THENL
   [REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`0`; `(\i. group_id G):num->B`; `(\i. 0):num->num`]
    THEN REWRITE_TAC[CONJ_ASSOC; ARITH_RULE `(1 <= i /\ i <= 0) <=> F`] THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ; GROUP_SUM_CLAUSES_EXISTS] THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`;
                   `{group_id G:B}`] MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
        ASM SET_TAC[]];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `g:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "triv" MATCH_MP_TAC THEN
    SUBGOAL_THEN `g:B->bool = {}` SUBST1_TAC THENL
     [ASM_MESON_TAC[CARD_EQ_0; LE];
      REWRITE_TAC[NOT_IN_EMPTY]];
    ALL_TAC] THEN
  X_GEN_TAC `g:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `!z:B. z IN g ==> z = group_id G` THENL
   [REMOVE_THEN "triv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "triv" (K ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o check (is_neg o concl)) THEN
  FIRST_X_ASSUM(LABEL_TAC "IH" o check (is_forall o concl) o
    check (free_in `k:num` o concl)) THEN
  SUBGOAL_THEN
   `!y. ?n. y IN module_span r (G,(e:A->B->B)) g
            ==> !a. a IN ring_carrier r
                    ==> (e a y = group_id G <=>
                         ring_divides r (ring_pow r p n) a)`
  MP_TAC THENL
   [X_GEN_TAC `y:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC PID_PRIMARY_ELEMENT_ORDER THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `ord:B->num`)] THEN
  SUBGOAL_THEN `!z:B. z IN g ==> z IN module_span r (G,(e:A->B->B)) g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN g /\ !z. z IN g ==> (ord:B->num) z <= ord x`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE
     (ISPEC `\n. ?z:B. z IN g /\ (ord:B->num) z = n` num_MAX))) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPEC `IMAGE (ord:B->num) g` num_FINITE) THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN MESON_TAC[];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN module_span r (G,(e:A->B->B)) g /\
                x IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((ord:B->num) x = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(z0:B = group_id G)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z0:B` o check (is_forall o concl) o
      check (free_in `ord:B->num` o concl) o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
    SUBGOAL_THEN `(ord:B->num) z0 = 0` SUBST1_TAC THENL
     [ASM_SMT_TAC[LE]; ALL_TAC] THEN
    REWRITE_TAC[ring_pow; RING_DIVIDES_1; RING_1] THEN
    SUBGOAL_THEN `(z0:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN module_span r (G,(e:A->B->B)) g
        ==> e (ring_pow r p ((ord:B->num) x)) y = group_id G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `g:B->bool`;
                   `{y | y IN group_carrier G /\
                         (e:A->B->B) (ring_pow r p ((ord:B->num) x)) y IN
                         {group_id G}}`] MODULE_SPAN_MINIMAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN ASM_SIMP_TAC[RING_POW] THEN
        MATCH_MP_TAC SUBMODULE_TRIVIAL THEN ASM_REWRITE_TAC[];
        ALL_TAC];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]] THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:B` o check (is_forall o concl) o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_pow r (p:A) ((ord:B->num) x)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_POW] THEN
    EXISTS_TAC `ring_pow r (p:A) ((ord:B->num) x - (ord:B->num) z)` THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (is_forall o concl) o
      check (free_in `(ord:B->num) x` o concl)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> ((e:A->B->B) a x = group_id G <=>
             ring_divides r (ring_pow r p ((ord:B->num) x)) a)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    NOETHERIAN_MODULE_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{N | submodule r (G,(e:A->B->B)) N /\ N SUBSET module_span r (G,e) g /\
         N INTER module_span r (G,e) {x} = {group_id G}}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    EXISTS_TAC `{group_id G:B}` THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `N:B->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `module_span r (G,(e:A->B->B)) (x INSERT N) = module_span r (G,e) g`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`;
                   `module_span r (G,(e:A->B->B)) g`; `x:B`;
                   `(ord:B->num) x`; `N:B->bool`;
                   `module_span r (G,(e:A->B->B)) (x INSERT N)`]
      PID_PRIMARY_CYCLIC_COMPLEMENT_CORE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBSET) THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] MODULE_SPAN_SUPERSET_GEN) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `group_carrier G INTER ((x:B) INSERT N)` THEN
      REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN ASM SET_TAC[];
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                     `x:B`] MODULE_SPAN_INSERT_SUBMODULE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`;
                 `(g:B->bool) DELETE x`; `N:B->bool`]
    MODULE_COMPLEMENT_GENERATORS) THEN
  ASM_SIMP_TAC[FINITE_DELETE; INSERT_DELETE] THEN ANTS_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:B->bool` STRIP_ASSUME_TAC) THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `h:B->bool`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`x:B`; `g:B->bool`] CARD_DELETE) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_TRANS];
      ASM SET_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `xs:num->B`
    (X_CHOOSE_THEN `d:num->num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`; `x:B`;
                 `m:num`; `xs:num->B`] MODULE_CYCLIC_DECOMPOSITION_INSERT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`SUC m`; `\i. if i = SUC m then x else (xs:num->B) i`;
    `\i. if i = SUC m then (ord:B->num) x else (d:num->num) i`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = SUC m` THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
    check (free_in `d:num->num` o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (fun th -> REWRITE_TAC[th])) THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]);;

let PID_PRIMARY_MODULE_CYCLIC_DECOMPOSITION = prove
 (`!r G (e:A->B->B) p.
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e) /\
        ring_prime r p /\
        (!x. x IN group_carrier G ==> ?n. e (ring_pow r p n) x = group_id G)
        ==> ?m (x:num->B) n.
              (!i. 1 <= i /\ i <= m
                   ==> x i IN group_carrier G /\ ~(x i = group_id G) /\
                       1 <= n i /\
                       {a | a IN ring_carrier r /\ e a (x i) = group_id G} =
                       ideal_generated r {ring_pow r p (n i)}) /\
              module_isomorphism r
               (sum_module (1..m)
                  (\i. subgroup_generated G (module_span r (G,e) {x i}),e),
                (G,e))
               (\y. group_sum G (1..m) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[finitely_generated_module] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  SUBGOAL_THEN `noetherian_module r (G,(e:A->B->B))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
      NOETHERIAN_MODULE_EQ_FINITELY_GENERATED) THEN
    ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; finitely_generated_module] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `p:A`]
    PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`CARD(g:B->bool)`; `g:B->bool`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->B`
    (X_CHOOSE_THEN `n:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U")))))) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `x:num->B`; `n:num->num`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o concl) o
      check (free_in `n:num->num` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:num->B) i IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A` o check (is_forall o concl) o
        check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
      ASM_REWRITE_TAC[RING_1] THEN MODULE_ASM_SIMP_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_DIVIDES_ONE; RING_UNIT_POW_EQ] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ring_divides]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; SUBMODULE_MODULE_SPAN; IN_NUMSEG] THEN
  X_GEN_TAC `y:num->B` THEN STRIP_TAC THEN
  REMOVE_THEN "U" (MP_TAC o SPEC `y:num->B`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The torsion submodule of a Noetherian module over a PID is the internal   *)
(* direct sum of finitely many cyclic submodules of prime-power order (all   *)
(* primary components flattened into one num-indexed family).                *)
(* ------------------------------------------------------------------------- *)

let NOETHERIAN_MODULE_TORSION_ANNIHILATOR = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ noetherian_module r (G,e)
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                !x. x IN module_torsion r (G,e) ==> e a x = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) (module_torsion r (G,e))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(MP_TAC o SPEC `module_torsion r (G,(e:A->B->B))` o
    GEN_REWRITE_RULE I [noetherian_module]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `subgroup_generated G (module_torsion r (G,(e:A->B->B)))`;
                 `e:A->B->B`]
    FINITELY_GENERATED_TORSION_MODULE_ANNIHILATOR) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN CONJ_TAC THENL
   [REWRITE_TAC[finitely_generated_module] THEN EXISTS_TAC `h:B->bool` THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 MODULE_SPAN_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:B` THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [module_torsion] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
  REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN SIMP_TAC[]);;

let PID_TORSION_PRIMARY_INTERNAL = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ noetherian_module r (G,e)
        ==> ?P. FINITE P /\ (!p. p IN P ==> ring_prime r p) /\
                (!p q. p IN P /\ q IN P /\ ~(p = q)
                       ==> ~ring_associates r p q) /\
                (!t. t IN module_torsion r (G,e)
                     ==> ?y. (!p. p IN P
                                  ==> y p IN
                                      module_primary_component r (G,e) p) /\
                             group_sum G P y = t) /\
                (!y. (!p. p IN P
                          ==> y p IN module_primary_component r (G,e) p) /\
                     (?p. p IN P /\ ~(y p = group_id G))
                     ==> ~(group_sum G P y = group_id G))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    NOETHERIAN_MODULE_TORSION_ANNIHILATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`] UFD_PRIME_POWER_FACTORIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_UFD] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `n:A->num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!p:A. p IN P ==> p IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:A->bool`;
                   `\p:A. ring_pow r p ((n:A->num) p)`]
      MODULE_COPRIME_FAMILY_EXISTS) THEN
    ASM_SIMP_TAC[RING_POW] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_DIVIDES_ASSOCIATES) THEN
      REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul r a c = ring_mul r c (a:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN
      REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
      MESON_TAC[]];
    X_GEN_TAC `y:A->B` THEN
    REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:A->num` o
      REWRITE_RULE[RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
      (X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:A->bool`;
                   `\p:A. ring_pow r p ((m:A->num) p)`; `y:A->B`]
      MODULE_COPRIME_FAMILY_UNIQUE) THEN
    ASM_SIMP_TAC[RING_POW] THEN REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `q:A` THEN
      ASM_REWRITE_TAC[]]]);;

let PID_TORSION_CYCLIC_INTERNAL = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ noetherian_module r (G,e)
        ==> ?m (x:num->B) (p:num->A) k.
              (!j. 1 <= j /\ j <= m
                   ==> x j IN module_torsion r (G,e) /\ ring_prime r (p j) /\
                       1 <= k j /\
                       !a. a IN ring_carrier r
                           ==> (e a (x j) = group_id G <=>
                                ring_divides r (ring_pow r (p j) (k j)) a)) /\
              (!t. t IN module_torsion r (G,e)
                   ==> ?y. (!j. 1 <= j /\ j <= m
                                ==> y j IN module_span r (G,e) {x j}) /\
                           group_sum G (1..m) y = t) /\
              (!y. (!j. 1 <= j /\ j <= m
                        ==> y j IN module_span r (G,e) {x j}) /\
                   (?j. 1 <= j /\ j <= m /\ ~(y j = group_id G))
                   ==> ~(group_sum G (1..m) y = group_id G))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_TORSION_PRIMARY_INTERNAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "EP") (LABEL_TAC "UP")))))) THEN
  SUBGOAL_THEN
   `!q. q IN P
        ==> submodule r (G,(e:A->B->B)) (module_primary_component r (G,e) q) /\
            module_primary_component r (G,e) q SUBSET module_torsion r (G,e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_prime r (q:A)` MP_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[ring_prime] THEN STRIP_TAC] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_PRIMARY_COMPONENT] THEN
    REWRITE_TAC[SUBSET; module_primary_component; module_torsion;
                IN_ELIM_THM] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_pow r (q:A) n` THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. ?mm (xx:num->B) dd.
        q IN P
        ==> (!i. 1 <= i /\ i <= mm
                 ==> xx i IN module_primary_component r (G,e) q /\
                     1 <= dd i /\
                     !a. a IN ring_carrier r
                         ==> ((e:A->B->B) a (xx i) = group_id G <=>
                              ring_divides r (ring_pow r q (dd i)) a)) /\
            (!z. z IN module_primary_component r (G,e) q
                 ==> ?y. (!i. 1 <= i /\ i <= mm
                              ==> y i IN module_span r (G,e) {xx i}) /\
                         group_sum G (1..mm) y = z) /\
            (!y. (!i. 1 <= i /\ i <= mm
                      ==> y i IN module_span r (G,e) {xx i}) /\
                 (?i. 1 <= i /\ i <= mm /\ ~(y i = group_id G))
                 ==> ~(group_sum G (1..mm) y = group_id G))`
  MP_TAC THENL
   [X_GEN_TAC `q:A` THEN
    REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A` o check (is_forall o concl) o
      check (free_in `module_torsion r (G,(e:A->B->B))` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `module_primary_component r (G,(e:A->B->B)) q` o
      GEN_REWRITE_RULE I [noetherian_module]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `q:A`]
      PID_PRIMARY_CYCLIC_DECOMPOSITION_INDUCT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`CARD(g:B->bool)`; `g:B->bool`]) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET_TRANS];
        REWRITE_TAC[module_primary_component; IN_ELIM_THM] THEN MESON_TAC[]];
      SIMP_TAC[]];
    REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:A->num` (X_CHOOSE_THEN `xx:A->num->B`
    (X_CHOOSE_TAC `dd:A->num->num`))) THEN
  ABBREV_TAC `S = {(q:A,i:num) | q IN P /\ i IN 1..mm q}` THEN
  SUBGOAL_THEN `FINITE(S:A#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q i. (q:A,i:num) IN S <=> q IN P /\ 1 <= i /\ i <= mm q`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_PAIR_THM; IN_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPEC `S:A#num->bool` FINITE_INDEX_NUMSEG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ix:num->A#num` (CONJUNCTS_THEN2 MP_TAC
    MP_TAC)) THEN
  ABBREV_TAC `m = CARD(S:A#num->bool)` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP (SET_RULE
     `S = IMAGE (f:num->A#num) k ==> !j. j IN k ==> f j IN S`) th) THEN
    ASSUME_TAC(MATCH_MP (SET_RULE
     `S = IMAGE (f:num->A#num) k ==> !s. s IN S ==> ?j. j IN k /\ f j = s`)
     th)) THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q /\ r ==> s <=> p /\ q /\ ~s ==> ~r`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j IN 1..m
        ==> FST((ix:num->A#num) j) IN P /\ 1 <= SND(ix j) /\
            SND(ix j) <= mm(FST(ix j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(MP (SPEC `j:num`
     (ASSUME `!j. j IN 1..m ==> (ix:num->A#num) j IN S`))
     (ASSUME `j IN 1..m`)) THEN
    SUBST1_TAC(ISPEC `(ix:num->A#num) j` (GSYM PAIR)) THEN
    ASM_REWRITE_TAC[FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `S = IMAGE (ix:num->A#num) (1..m)` (LABEL_TAC "Sim") THENL
   [MAP_EVERY UNDISCH_TAC
     [`!j. j IN 1..m ==> (ix:num->A#num) j IN S`;
      `!s. s IN S ==> ?j. j IN 1..m /\ (ix:num->A#num) j = s`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:A#num->B. group_sum G S h =
                 group_sum G (1..m) (\j. h((ix:num->A#num) j))`
  ASSUME_TAC THENL
   [GEN_TAC THEN USE_THEN "Sim" SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    REMOVE_THEN "Sim" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!z:A->num->B.
        (!q i. q IN P /\ 1 <= i /\ i <= mm q ==> z q i IN group_carrier G)
        ==> group_sum G P (\q. group_sum G (1..mm q) (z q)) =
            group_sum G (1..m)
              (\j. z (FST((ix:num->A#num) j)) (SND(ix j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:B group`; `P:A->bool`; `\q:A. 1..mm q`;
                   `z:A->num->B`] ABELIAN_GROUP_SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG] THEN REWRITE_TAC[IN_NUMSEG] THEN
      ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\(i,j). (z:A->num->B) i j) = (\q. z (FST q) (SND q))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `\j. (xx:A->num->B) (FST((ix:num->A#num) j)) (SND(ix j))`;
    `\j. FST((ix:num->A#num) j)`;
    `\j. (dd:A->num->num) (FST((ix:num->A#num) j)) (SND(ix j))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl) o
      check (free_in `mm:A->num` o concl) o
      check (free_in `ix:num->A#num` o concl)) THEN
    ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `FST((ix:num->A#num) j) IN P`) o
      SPEC `FST((ix:num->A#num) j)` o
      check (free_in `dd:A->num->num` o concl)) THEN
    DISCH_THEN(MP_TAC o C MP (CONJ (ASSUME `1 <= SND((ix:num->A#num) j)`)
      (ASSUME `SND((ix:num->A#num) j) <= mm(FST(ix j))`)) o
      SPEC `SND((ix:num->A#num) j)` o CONJUNCT1) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    REMOVE_THEN "EP" (MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!q. ?zq. q IN P
               ==> (!i. 1 <= i /\ i <= mm q
                        ==> zq i IN
                            module_span r (G,(e:A->B->B))
                              {(xx:A->num->B) q i}) /\
                   group_sum G (1..mm q) zq = (y:A->B) q`
    MP_TAC THENL
     [X_GEN_TAC `q:A` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
        check (free_in `dd:A->num->num` o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `(y:A->B) q` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `z:A->num->B`)] THEN
    EXISTS_TAC `\j. (z:A->num->B) (FST((ix:num->A#num) j)) (SND(ix j))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl) o
        check (free_in `mm:A->num` o concl) o
        check (free_in `ix:num->A#num` o concl) o
        check (fun th ->
          not (free_in `group_carrier (G:B group)` (concl th)))) THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `FST((ix:num->A#num) j) IN P`) o
        SPEC `FST((ix:num->A#num) j)` o
        check (free_in `z:A->num->B` o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `SND((ix:num->A#num) j)` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `group_sum G P (\q. group_sum G (1..mm q) ((z:A->num->B) q))`
    THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
        check (free_in `z:A->num->B` o concl)) THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN
      MESON_TAC[MODULE_SPAN_SUBSET; SUBSET; ASSUME `module r (G,(e:A->B->B))`];
      UNDISCH_THEN `group_sum G P (y:A->B) = t` (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `w:num->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `j0:num` STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?z:A->num->B. !q i. z q i =
                        (w:num->B)
                          (@j. j IN 1..m /\ (ix:num->A#num) j = (q,i))`
  (X_CHOOSE_THEN `z:A->num->B` (LABEL_TAC "zdef")) THENL
   [EXISTS_TAC `\q i. (w:num->B) (@j. j IN 1..m /\ (ix:num->A#num) j = (q,i))`
    THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN 1..m ==> (z:A->num->B) (FST((ix:num->A#num) j)) (SND(ix j)) = w j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[PAIR] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q i. q IN P /\ 1 <= i /\ i <= mm q
          ==> (z:A->num->B) q i IN
              module_span r (G,(e:A->B->B)) {(xx:A->num->B) q i}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(q:A,i:num) IN S` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(MP (SPEC `(q:A,i:num)`
     (ASSUME `!s. s IN S ==> ?j. j IN 1..m /\ (ix:num->A#num) j = s`))
     (ASSUME `(q:A,i:num) IN S`)) THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `j1 = @j. j IN 1..m /\ (ix:num->A#num) j = (q,i)` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j1:num` o check (is_forall o concl) o
      check (free_in `w:num->B` o concl) o
      check (free_in `module_span r (G,(e:A->B->B))` o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_REWRITE_TAC[FST; SND];
    REMOVE_THEN "zdef" (K ALL_TAC)] THEN
  SUBGOAL_THEN
   `!q i. q IN P /\ 1 <= i /\ i <= mm q
          ==> (z:A->num->B) q i IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G P (\q. group_sum G (1..mm q) ((z:A->num->B) q)) =
    group_id G`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `!q i. q IN (P:A->bool) /\ 1 <= i /\ i <= (mm:A->num) q
                     ==> (z:A->num->B) q i IN group_carrier G`)]) o
      check (free_in `FST:A#num->A` o concl) o check (is_forall o concl) o
      check (free_in `group_carrier (G:B group)` o concl)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (free_in `w:num->B` o concl) o
      check (fun th -> not (is_forall(concl th)))) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN P
        ==> group_sum G (1..mm q) ((z:A->num->B) q) = group_id G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[]
     `!P u c s i.
        (!q. q IN P ==> u q IN c q) /\
        ((!q. q IN P ==> u q IN c q) /\
         (?q. q IN P /\ ~(u q = i)) ==> ~(s = i)) /\ s = i
        ==> !q:A. q IN P ==> (u:A->B) q = i`) THEN
    EXISTS_TAC `module_primary_component r (G,(e:A->B->B))` THEN
    EXISTS_TAC `group_sum G P
                  (\q. group_sum G (1..mm q) ((z:A->num->B) q))` THEN
    REWRITE_TAC[ASSUME
     `group_sum G P (\q. group_sum G (1..mm q) ((z:A->num->B) q)) =
      group_id G`] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REMOVE_THEN "UP" (MP_TAC o SPEC
        `\q. group_sum G (1..mm q) ((z:A->num->B) q)`) THEN
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
      check (free_in `module_torsion r (G,(e:A->B->B))` o concl) o
      check (is_forall o concl)) THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`\t:B. t IN module_primary_component r (G,(e:A->B->B)) q`;
                   `G:B group`; `1..(mm:A->num) q`; `(z:A->num->B) q`]
      GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                   `module_primary_component r (G,(e:A->B->B)) q`]
      SUBMODULE_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s. (x:B) IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `module_span r (G,(e:A->B->B)) {(xx:A->num->B) q i}` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(q:A) IN P`) o SPEC `q:A` o
      check (free_in `dd:A->num->num` o concl)) THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j0:num` o check (is_forall o concl) o
    check (free_in `mm:A->num` o concl) o
    check (free_in `ix:num->A#num` o concl) o
    check (fun th -> not (free_in `group_carrier (G:B group)` (concl th))) o
    check (fun th -> not (free_in `z:A->num->B` (concl th)))) THEN
  ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `FST((ix:num->A#num) j0) IN P`) o
    SPEC `FST((ix:num->A#num) j0)` o
    check (free_in `dd:A->num->num` o concl)) THEN
  DISCH_THEN(MP_TAC o SPEC `(z:A->num->B) (FST((ix:num->A#num) j0))` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `SND((ix:num->A#num) j0)` THEN
  ASM_SIMP_TAC[IN_NUMSEG]);;

(* ------------------------------------------------------------------------- *)
(* The structure theorem for finitely generated modules over a PID, in       *)
(* elementary-divisor form: M is isomorphic to r^n x r/(p_1^k_1) x ... x     *)
(* r/(p_m^k_m) with the p_j prime and the k_j >= 1.                          *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_STRUCTURE_THEOREM = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?n m p k.
              (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
              isomorphic_module r
               ((G,e),
                prod_module (free_module r (1..n))
                 (sum_module (1..m)
                   (\j. quotient_module (ring_module r)
                         (ideal_generated r {ring_pow r (p j) (k j)}))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_ISOMORPHIC_TORSION_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `noetherian_module r (G:B group,(e:A->B->B))` ASSUME_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G,(e:A->B->B)) (module_torsion r (G,e))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`] MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                 `module_torsion r (G,(e:A->B->B))`]
    NOETHERIAN_MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `module_torsion r
     (subgroup_generated G (module_torsion r (G,e)),(e:A->B->B)) =
    group_carrier(subgroup_generated G (module_torsion r (G,e)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:B` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [module_torsion] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT1(CONJUNCT2 SUBGROUP_GENERATED)] THEN
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `(x:B) IN module_torsion r (G,(e:A->B->B))` THEN
    REWRITE_TAC[module_torsion; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `H = subgroup_generated G (module_torsion r (G,(e:A->B->B)))` THEN
  MP_TAC(ISPECL [`r:A ring`; `H:B group`; `e:A->B->B`]
    PID_TORSION_CYCLIC_INTERNAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->B`
   (X_CHOOSE_THEN `p:num->A` (X_CHOOSE_THEN `k:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(b:B->bool)`; `m:num`; `p:num->A`; `k:num->num`] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_PROD_MODULE THEN REWRITE_TAC[MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_SUM_MODULE THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ring_module] THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (1..m)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)})))
     (free_module r (1..CARD(b:B->bool)))` THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_PROD_MODULE_SYM] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (H:B group,(e:A->B->B))
                (subgroup_generated G (module_span r (G,e) b),e)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN CONJ_TAC THENL
   [ALL_TAC;
    ISOMORPHIC_MODULE_TRANS_TAC `free_module (r:A ring) (b:B->bool)` THEN
    ASM_SIMP_TAC[ISOMORPHIC_FREE_MODULE_NUMSEG]] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `sum_module (1..m)
     (\j. subgroup_generated H (module_span r (H,e) {(x:num->B) j}),
          (e:A->B->B))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\j:num. j`) THEN
    REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_CYCLIC_QUOTIENT_RING THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
    ASM_SIMP_TAC[RING_POW; IDEAL_GENERATED_SING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_divides];
    GEN_REWRITE_TAC I [ISOMORPHIC_MODULE_GEN] THEN
    EXISTS_TAC `\y. group_sum (H:B group) (1..m) y` THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_SUM_MODULE_INTERNAL THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; SUBMODULE_MODULE_SPAN; IN_NUMSEG] THEN
    X_GEN_TAC `y:num->B` THEN STRIP_TAC THEN
    REMOVE_THEN "U" (MP_TAC o SPEC `y:num->B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms into r/i, for a nonzero ideal i of a PID r. Baer's          *)
(* criterion: a map g from an ideal j containing i into r/i that is r-linear *)
(* and kills i is multiplication by an element w of r/i                      *)
(* (QUOTIENT_RING_MODULE_PID_BAER). For a proper ideal j containing i, some  *)
(* nonzero w in r/i is killed by j (QUOTIENT_RING_MODULE_PID_ANNIHILATED).   *)
(* So a homomorphism into r/i from a submodule n of a finitely generated M,  *)
(* with iM SUBSET n and killing iM, extends to M                             *)
(* (QUOTIENT_RING_MODULE_PID_EXTENSION); and for a submodule c of M and x    *)
(* not in c + iM, some homomorphism M -> r/i kills c but not x               *)
(* (QUOTIENT_RING_MODULE_PID_SEPARATION).                                    *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_RING_MODULE_PID_BAER = prove
 (`!(l:L ring) i j g.
        PID l /\ ring_ideal l i /\ ~(i = {ring_0 l}) /\
        ring_ideal l j /\ i SUBSET j /\
        (!c. c IN j
             ==> g c IN
                 group_carrier(FST(quotient_module (ring_module l) i))) /\
        (!a c. a IN ring_carrier l /\ c IN j
               ==> g(ring_mul l a c) =
                   SND(quotient_module (ring_module l) i) a (g c)) /\
        (!c. c IN i ==> g c = group_id(FST(quotient_module (ring_module l) i)))
        ==> ?w. w IN group_carrier(FST(quotient_module (ring_module l) i)) /\
                !c. c IN j
                    ==> g c = SND(quotient_module (ring_module l) i) c w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`l:L ring`; `i:L->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?d. d IN ring_carrier l /\ ideal_generated l {d:L} = j`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `?a0. a0 IN ring_carrier l /\ ideal_generated l {a0:L} = i`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a0:L = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_GENERATED_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(a0:L) IN i /\ (d:L) IN j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `?q:L. q IN ring_carrier l /\ a0 = ring_mul l d q`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(a0:L) IN ideal_generated l {d}` MP_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q:L = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(a0:L = ring_0 l)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?v:L. v IN ring_carrier l /\
          (g:L->L->bool) d = right_coset (ring_additive_group l) i v`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!c. c IN j
          ==> (g:L->L->bool) c IN
              group_carrier(FST(quotient_module (ring_module l) i))` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l q v IN (i:L->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(g:L->L->bool) (ring_mul l q d) = i` MP_TAC THENL
     [SUBGOAL_THEN `ring_mul l q d = (a0:L)` SUBST1_TAC THENL
       [ASM_SMT_TAC[RING_MUL_SYM]; ASM_SMT_TAC[]];
      ASM_SIMP_TAC[RING_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:L. t IN ring_carrier l /\ v = ring_mul l d t`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul l q v IN (i:L->bool)` THEN
    UNDISCH_TAC `ideal_generated l {a0:L} = i` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides; RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:L` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `q:L`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    UNDISCH_TAC `ring_mul l q v = ring_mul l (ring_mul l d q) (t:L)` THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY UNDISCH_TAC [`(d:L) IN ring_carrier l`; `(q:L) IN ring_carrier l`;
                           `(t:L) IN ring_carrier l`] THEN
    CONV_TAC RING_RULE;
    ALL_TAC] THEN
  EXISTS_TAC `right_coset (ring_additive_group l) i (t:L)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `t:L` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `c:L` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?b:L. b IN ring_carrier l /\ c = ring_mul l b d`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:L) IN j` THEN
    UNDISCH_TAC `ideal_generated l {d:L} = j` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:L` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    EXISTS_TAC `b:L` THEN ASM_SIMP_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_mul l b (ring_mul l d t)) (ring_mul l (ring_mul l b d) t) =
    ring_0 (l:L ring)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`(d:L) IN ring_carrier l`; `(b:L) IN ring_carrier l`;
                           `(t:L) IN ring_carrier l`] THEN
    CONV_TAC RING_RULE;
    ASM_SIMP_TAC[IN_RING_IDEAL_0]]);;

let QUOTIENT_RING_MODULE_PID_ANNIHILATED = prove
 (`!(l:L ring) i j.
        PID l /\ ring_ideal l i /\ ~(i = {ring_0 l}) /\
        ring_ideal l j /\ i SUBSET j /\ ~(j = ring_carrier l)
        ==> ?w. w IN group_carrier(FST(quotient_module (ring_module l) i)) /\
                ~(w = group_id(FST(quotient_module (ring_module l) i))) /\
                !c. c IN j
                    ==> SND(quotient_module (ring_module l) i) c w =
                        group_id(FST(quotient_module (ring_module l) i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`l:L ring`; `i:L->bool`] QUOTIENT_RING_MODULE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?d. d IN ring_carrier l /\ ideal_generated l {d:L} = j`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `?a0. a0 IN ring_carrier l /\ ideal_generated l {a0:L} = i`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[PID; principal_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a0:L = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IDEAL_GENERATED_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(a0:L) IN i /\ (d:L) IN j` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IDEAL_GENERATED_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN `?q:L. q IN ring_carrier l /\ a0 = ring_mul l d q`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(a0:L) IN ideal_generated l {d}` MP_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q:L = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(a0:L = ring_0 l)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `right_coset (ring_additive_group l) i (q:L)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `q:L` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ideal_generated l {a0:L} = i` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:L` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `~(j:L->bool = ring_carrier l)` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC `ideal_generated l {d:L} = j` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING_EQ_CARRIER] THEN
    REWRITE_TAC[ring_unit] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `s:L` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:L ring`; `q:L`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN
    UNDISCH_TAC `q = ring_mul l (ring_mul l d q) (s:L)` THEN
    MAP_EVERY UNDISCH_TAC [`(d:L) IN ring_carrier l`; `(q:L) IN ring_carrier l`;
                           `(s:L) IN ring_carrier l`] THEN
    CONV_TAC RING_RULE;
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?b:L. b IN ring_carrier l /\ c = ring_mul l b d`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c:L) IN j` THEN
      UNDISCH_TAC `ideal_generated l {d:L} = j` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:L` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      EXISTS_TAC `b:L` THEN ASM_SIMP_TAC[RING_MUL_SYM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN `ring_mul l (ring_mul l b d) q = ring_mul l (b:L) a0`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(d:L) IN ring_carrier l`; `(b:L) IN ring_carrier l`;
                             `(q:L) IN ring_carrier l`] THEN
      CONV_TAC RING_RULE;
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL]]]);;

let QUOTIENT_RING_MODULE_PID_EXTENSION = prove
 (`!(l:L ring) i G (e:L->B->B) n hn.
        PID l /\ ring_ideal l i /\ ~(i = {ring_0 l}) /\
        module l (G,e) /\ finitely_generated_module l (G,e) /\
        submodule l (G,e) n /\
        module_ideal_product l (G,e) i (group_carrier G) SUBSET n /\
        module_homomorphism l
          ((subgroup_generated G n,e),quotient_module (ring_module l) i) hn /\
        (!z. z IN module_ideal_product l (G,e) i (group_carrier G)
             ==> hn z = group_id(FST(quotient_module (ring_module l) i)))
        ==> ?hg. module_homomorphism l
                   ((G,e),quotient_module (ring_module l) i) hg /\
                 !z. z IN n ==> hg z = hn z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_module l (G:B group,(e:L->B->B))` MP_TAC THENL
   [ASM_MESON_TAC[NOETHERIAN_MODULE_EQ_FINITELY_GENERATED;
                  PID_IMP_NOETHERIAN_RING];
    ASM_SIMP_TAC[NOETHERIAN_MODULE_EQ_MAXIMAL]] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{s | submodule l (G,(e:L->B->B)) s /\ n SUBSET s /\
         ?hs. module_homomorphism l
                ((subgroup_generated G s,e),quotient_module (ring_module l) i)
                hs /\
              !z. z IN n ==> hs z = (hn:B->L->bool) z}`) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `n:B->bool` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    EXISTS_TAC `hn:B->L->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `hk:B->L->bool` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `k = group_carrier(G:B group)` THENL
   [EXISTS_TAC `hk:B->L->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism l
        ((subgroup_generated G (k:B->bool),(e:L->B->B)),
         quotient_module (ring_module l) i) (hk:B->L->bool)` THEN
    ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN group_carrier G /\ ~(x IN k)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET_ANTISYM; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN k ==> (hk:B->L->bool) z IN
                    group_carrier(FST(quotient_module (ring_module l) i))) /\
    (!a z. a IN ring_carrier l /\ z IN k
           ==> hk((e:L->B->B) a z) =
               SND(quotient_module (ring_module l) i) a (hk z))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism l
        ((subgroup_generated G (k:B->bool),(e:L->B->B)),
         quotient_module (ring_module l) i) (hk:B->L->bool)` THEN
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV o RAND_CONV)
     [GSYM PAIR] THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l ==> (e:L->B->B) c x IN group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[MODULE_SMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal l {c | c IN ring_carrier l /\ (e:L->B->B) c x IN k}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`l:L ring`; `ring_additive_group l:L group`;
                   `ring_mul l:L->L->L`; `G:B group`; `e:L->B->B`;
                   `\a:L. (e:L->B->B) a x`; `k:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `i:L->bool`;
                 `{c | c IN ring_carrier l /\ (e:L->B->B) c x IN k}`;
                 `\c:L. (hk:B->L->bool) ((e:L->B->B) c x)`]
    QUOTIENT_RING_MODULE_PID_BAER) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `!c:L. c IN i ==> (e:L->B->B) c x IN n` ASSUME_TAC THENL
     [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        rand(concl th) = `n:B->bool` && is_comb(rator(concl th)))) THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP MODULE_MUL_SMUL
        (ASSUME `module l (G:B group,(e:L->B->B))`)];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(hk:B->L->bool) ((e:L->B->B) c x) = hn (e c x)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:L->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`;
                 `FST(quotient_module (ring_module l) (i:L->bool))`;
                 `SND(quotient_module (ring_module l) (i:L->bool))`;
                 `k:B->bool`; `hk:B->L->bool`; `x:B`; `w:L->bool`]
    MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:B->L->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `group_setmul G k (module_span l (G,(e:L->B->B)) {x:B})` o
    check (fun th -> is_forall(concl th) &&
                     can (find_term
                       ((=) `(PSUBSET):(B->bool)->(B->bool)->bool`))
                         (concl th))) THEN
  MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> r`) THEN
  SUBGOAL_THEN
   `(k:B->bool) SUBSET group_setmul G k (module_span l (G,(e:L->B->B)) {x:B}) /\
    x IN group_setmul G k (module_span l (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SIMP_TAC[MODULE_SPAN_0] THEN
      ASM_SMT_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
      MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
    ASM SET_TAC[];
    EXISTS_TAC `pg:B->L->bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ASM SET_TAC[]]);;

let QUOTIENT_RING_MODULE_PID_SEPARATION = prove
 (`!(l:L ring) i G (e:L->B->B) c x.
        PID l /\ ring_ideal l i /\ ~(i = {ring_0 l}) /\
        module l (G,e) /\ finitely_generated_module l (G,e) /\
        submodule l (G,e) c /\ x IN group_carrier G /\
        ~(x IN group_setmul G c
                 (module_ideal_product l (G,e) i (group_carrier G)))
        ==> ?hg. module_homomorphism l
                   ((G,e),quotient_module (ring_module l) i) hg /\
                 (!z. z IN c
                      ==> hg z =
                          group_id(FST(quotient_module (ring_module l) i))) /\
                 ~(hg x = group_id(FST(quotient_module (ring_module l) i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `nn = group_setmul G c (module_ideal_product l (G,(e:L->B->B)) i
                                                 (group_carrier G))` THEN
  SUBGOAL_THEN `submodule l (G,(e:L->B->B)) nn` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:B->bool) SUBSET nn /\
    module_ideal_product l (G,(e:L->B->B)) i (group_carrier G) SUBSET nn`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THENL
     [MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SMT_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; submodule; subgroup_of;
                    GROUP_MUL_RID; SUBMODULE_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `z:B`] THEN
      ASM_SMT_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT; submodule; subgroup_of;
                    GROUP_MUL_LID; SUBMODULE_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(nn:B->bool) SUBSET
    group_setmul G nn (module_span l (G,(e:L->B->B)) {x:B}) /\
    x IN group_setmul G nn (module_span l (G,e) {x})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(nn:B->bool) subgroup_of G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`z:B`; `group_id G:B`] THEN
      ASM_SIMP_TAC[MODULE_SPAN_0] THEN
      ASM_MESON_TAC[GROUP_MUL_RID; SUBGROUP_OF_IMP_SUBSET; SUBSET];
      MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; IN_SUBGROUP_ID] THEN
      MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal l {a | a IN ring_carrier l /\ (e:L->B->B) a x IN nn}`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBMODULE_RING_MODULE] THEN
    MP_TAC(ISPECL [`l:L ring`; `ring_additive_group l:L group`;
                   `ring_mul l:L->L->L`; `G:B group`; `e:L->B->B`;
                   `\a:L. (e:L->B->B) a x`; `nn:B->bool`]
      SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism; ring_module] THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_MODULE_SMUL_LEFT;
                   RING_ADDITIVE_GROUP] THEN
      ASM_SMT_TAC[MODULE_MUL_SMUL];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `i:L->bool`;
                 `{a | a IN ring_carrier l /\ (e:L->B->B) a x IN nn}`]
    QUOTIENT_RING_MODULE_PID_ANNIHILATED) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `a:L` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        rand(concl th) = `nn:B->bool` &&
        can (find_term ((=) `module_ideal_product:L ring->B group#(L->B->B)->
                             (L->bool)->(B->bool)->B->bool`)) (concl th))) THEN
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l:L`) THEN
      ASM_SIMP_TAC[RING_1; MATCH_MP MODULE_1_SMUL
        (ASSUME `module l (G:B group,(e:L->B->B))`)]];
    DISCH_THEN(X_CHOOSE_THEN `w:L->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:B group`; `e:L->B->B`;
                 `FST(quotient_module (ring_module l) (i:L->bool))`;
                 `SND(quotient_module (ring_module l) (i:L->bool))`;
                 `nn:B->bool`;
                 `\z:B. group_id(FST(quotient_module (ring_module l)
                                                    (i:L->bool)))`;
                 `x:B`; `w:L->bool`]
    MODULE_HOMOMORPHISM_EXTEND_CYCLIC) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; MODULE_HOMOMORPHISM_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:B->L->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `i:L->bool`; `G:B group`; `e:L->B->B`;
                 `group_setmul G nn (module_span l (G,(e:L->B->B)) {x:B})`;
                 `pg:B->L->bool`]
    QUOTIENT_RING_MODULE_PID_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN];
      MAP_EVERY UNDISCH_TAC
       [`module_ideal_product l (G,(e:L->B->B)) i (group_carrier G) SUBSET nn`;
        `(nn:B->bool) SUBSET
         group_setmul G nn (module_span l (G,(e:L->B->B)) {x:B})`] THEN
      SET_TAC[];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`module_ideal_product l (G,(e:L->B->B)) i (group_carrier G) SUBSET nn`;
        `(z:B) IN
         module_ideal_product l (G,(e:L->B->B)) i (group_carrier G)`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hg:B->L->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `hg:B->L->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN nn` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(c:B->bool) SUBSET nn`; `(z:B) IN c`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(hg:B->L->bool) z = pg z` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`(nn:B->bool) SUBSET
         group_setmul G nn (module_span l (G,(e:L->B->B)) {x:B})`;
        `(z:B) IN nn`] THEN
      SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `(hg:B->L->bool) x = pg x` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Bases and dimension over a nontrivial commutative ring, and uniqueness    *)
(* and the invariant-factor form in the structure theorem for finitely       *)
(* generated modules over a principal ideal domain. If M is isomorphic to    *)
(* P x N with P torsion-free and N torsion, then M/torsion(M) is isomorphic  *)
(* to P; so by IBN the rank of the free part is determined by M              *)
(* (PID_MODULE_RANK_UNIQUE). The Chinese remainder theorem for cyclic        *)
(* modules r/(a_1 ... a_k) = r/(a_1) x ... x r/(a_k), a_i pairwise coprime,  *)
(* then regroups elementary divisors into invariant factors d_1 | ... | d_s  *)
(* (PID_MODULE_STRUCTURE_THEOREM_INVARIANT).                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Bases and dimension over a nontrivial commutative ring. A module with a   *)
(* finite basis b is isomorphic to free_module r b, and every other basis c  *)
(* then has CARD b elements (MODULE_BASIS_FINITE_CARD): a finite part of c   *)
(* spans, so it is all of c, and invariance of basis number                  *)
(* (ISOMORPHIC_FREE_MODULES_CARD_EQ) compares the two finite bases. A        *)
(* submodule N of a finitely generated vector space is the image of a        *)
(* projection, a linear q with values in N and q = 1 on N                    *)
(* (MODULE_PROJECTION_EXISTS). So module_dimension is CARD b                 *)
(* (MODULE_DIMENSION_FINITE_BASIS). A nonzero vector of a finitely generated *)
(* vector space has a functional with value 1 there                          *)
(* (MODULE_FUNCTIONAL_EXISTS). So module_dimension is CARD k for any module  *)
(* isomorphic to free_module r k (MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE).  *)
(* So for an abelian group with a finite independent set t such that every   *)
(* element is an element of finite order times a product of integer powers   *)
(* of the elements of t, the quotient by torsion, as a module over the       *)
(* integers, has dimension CARD t                                            *)
(* (MODULE_DIMENSION_QUOTIENT_TORSION_FREE_PART).                            *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_FINITE_CARD = prove
 (`!r G (e:A->B->B) b c.
        ~(ring_1 r = ring_0 r) /\ module r (G,e) /\
        module_basis r (G,e) b /\ FINITE b /\ module_basis r (G,e) c
        ==> FINITE c /\ CARD c = CARD b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(c:B->bool)` ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                         [module_basis])) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_SPAN_CLOSED) THEN
    SUBGOAL_THEN
     `(b:B->bool) SUBSET group_carrier G /\ (c:B->bool) SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MODULE_INDEPENDENT_IMP_SUBSET THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:B. x IN b
            ==> ?t. FINITE t /\ t SUBSET c /\ x IN module_span
              (r:A ring) (G,e) t`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_FINITARY THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:B->bool) SUBSET group_carrier G` THEN
      UNDISCH_TAC `(x:B) IN b` THEN SET_TAC[];
      REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `t:B->B->bool`)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `UNIONS (IMAGE (t:B->B->bool) b)` THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `module_span (r:A ring) (G,e) (UNIONS (IMAGE (t:B->B->bool) b)) =
      group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
       [SYM(check (fun th -> lhand(concl th) =
                             `module_span (r:A ring) (G,e)
                              (b:B->bool)`) th)]) THEN
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; SUBSET; IN_INTER] THEN
      X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                     `(t:B->B->bool) x`; `UNIONS (IMAGE (t:B->B->bool) b)`]
        MODULE_SPAN_MONO) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
        X_GEN_TAC `z:B` THEN DISCH_TAC THEN EXISTS_TAC `x:B` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_1 r:A = ring_0 r)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [UNDISCH_TAC `(c:B->bool) SUBSET group_carrier G` THEN
      UNDISCH_TAC `(y:B) IN c` THEN SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `y:B`;
      `UNIONS (IMAGE (t:B->B->bool) b)`; `ring_1 r:A`; `group_inv G y:B`]
     MODULE_INDEPENDENT_INSERT_IMP) THEN
    ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE; RING_1] THEN
    CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_INDEPENDENT_MONO THEN EXISTS_TAC `c:B->bool` THEN
        ASM_REWRITE_TAC[INSERT_SUBSET; UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        UNDISCH_TAC `module r (G:B group,e:A->B->B)` THEN
        REWRITE_TAC[module_def] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `c:B->bool`; `b:B->bool`]
    ISOMORPHIC_FREE_MODULES_CARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (c:B->bool)`;
                       `(G:B group,e:A->B->B)`;
                       `free_module (r:A ring) (b:B->bool)`]
                      ISOMORPHIC_MODULE_TRANS) THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_FREE_MODULE_BASIS] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_FREE_MODULE_BASIS; MODULE_FREE_MODULE]);;

let MODULE_PROJECTION_EXISTS = prove
 (`!k G (e:A->B->B) N.
     field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
       submodule k (G,e) N
     ==> ?q. module_homomorphism k ((G,e),(G,e)) q /\
             (!x. x IN group_carrier G ==> q x IN N) /\
             (!x. x IN N ==> q x = x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(N:B->bool) subgroup_of G /\ N SUBSET group_carrier G`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `module k (subgroup_generated G (N:B->bool),(e:A->B->B))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `N:B->bool`]
           MODULE_SPAN_EQ_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(G:B group,e:A->B->B)`; `N:B->bool`]
        MODULE_SUBMODULE_GENERATED) THEN
    ASM_REWRITE_TAC[submodule_generated];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `subgroup_generated G (N:B->bool)`; `e:A->B->B`]
      MODULE_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[module_basis] THEN
  DISCH_THEN(X_CHOOSE_THEN `bN:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(bN:B->bool) SUBSET N` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_INDEPENDENT_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_independent k (G,(e:A->B->B)) bN /\ module_span k
                (G,e) bN = N`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                   `bN:B->bool`]
      MODULE_INDEPENDENT_SUBGROUP_GENERATED) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `N:B->bool`;
                   `bN:B->bool`]
      MODULE_SPAN_SUBGROUP_GENERATED) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `bN:B->bool`]
      MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`]
       FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`;
        `b:B->bool`] MODULE_BASIS_FINITE_CARD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[field]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
                 `b:B->bool`;
                 `\y:B. if y IN bN then y else group_id G`]
                   MODULE_BASIS_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[GROUP_ID] THEN ASM SET_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `q:B->B` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `q:B->B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [(MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
       `e:A->B->B`; `q:B->B`; `N:B->bool`]
    SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`;
                 `{x | x IN group_carrier G /\ (q:B->B) x IN N}`]
                   MODULE_SPAN_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL
    [ASM SET_TAC[]; ASM_SMT_TAC[subgroup_of]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_basis]) THEN
      DISCH_THEN SUBST1_TAC THEN
  SET_TAC[]);
    (MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`;
        `e:A->B->B`; `q:B->B`; `\x:B. x`;
                 `bN:B->bool`] MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `q:B->B`)) (concl th) && can (find_term (fun
          t -> t = `bN:B->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]];
    SIMP_TAC[]])]);;

let MODULE_DIMENSION_FINITE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        ~(ring_1 r = ring_0 r) /\ module r M /\
        module_basis r M b /\ FINITE b
        ==> module_dimension r M = CARD b`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[module_dimension] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `n:num` THEN BETA_TAC THEN
  EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `b:B->bool`) THEN ASM_SIMP_TAC[HAS_SIZE] THEN
    MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `c:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[HAS_SIZE] THEN
    MATCH_MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`;
                         `b:B->bool`; `c:B->bool`]
                           MODULE_BASIS_FINITE_CARD) THEN
    ASM_REWRITE_TAC[]]);;

let MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE = prove
 (`!r (M:B group#(A->B->B)) (k:K->bool).
        ~(ring_1 r = ring_0 r) /\ FINITE k /\ module r M /\
        isomorphic_module r (free_module r k,M)
        ==> module_dimension r M = CARD k`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `k:K->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
                 `SND(free_module (r:A ring) (k:K->bool))`;
                 `G:B group`; `e:A->B->B`] isomorphic_module) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(X_CHOOSE_TAC `f:(K->A)->B`) THEN
  TRANS_TAC EQ_TRANS
   `CARD(IMAGE (f:(K->A)->B) (IMAGE (free_module_basis (r:A ring) k) k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_DIMENSION_FINITE_BASIS THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`; `G:B group`; `e:A->B->B`;
      `f:(K->A)->B`; `IMAGE (free_module_basis (r:A ring) (k:K->bool)) k`]
     MODULE_BASIS_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `CARD(IMAGE (free_module_basis (r:A ring) (k:K->bool)) k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[GROUP_ISOMORPHISM] o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_ISOMORPHISM_GEN]) THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    ASM_MESON_TAC[CARD_IMAGE_FREE_MODULE_BASIS; HAS_SIZE]]);;

(* As a module over the integers, G is the internal direct sum of the span   *)
(* of t and the torsion; so G modulo torsion is isomorphic to the span of t, *)
(* which is free on t.                                                       *)
let MODULE_DIMENSION_QUOTIENT_TORSION_FREE_PART =
  let isoimp = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module_isomorphism r (M,N) f ==> isomorphic_module r (M,N)`,
    REWRITE_TAC[FORALL_PAIR_THM; isomorphic_module] THEN MESON_TAC[]) in
  prove
 (`!G:A group t.
        abelian_group G /\ FINITE t /\ t SUBSET group_carrier G /\
        (!n. group_sum G t (\x. group_zpow G x (n x)) = group_id G
             ==> !x. x IN t ==> n x = &0) /\
        (!y. y IN group_carrier G
             ==> ?z n. z IN group_carrier G /\
                       ~(group_element_order G z = 0) /\
                       y = group_mul G z
                            (group_sum G t (\x. group_zpow G x (n x))))
        ==> module_dimension integer_ring
             (quotient_module (G,\n x. group_zpow G x n)
               (module_torsion integer_ring (G,\n x. group_zpow G x n))) =
            CARD t`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `e = \n x. group_zpow (G:A group) x n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
     (LABEL_TAC "rep"))))) THEN
  SUBGOAL_THEN `!n x. (e:int->A->A) n x = group_zpow G x n` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module integer_ring (G:A group,e)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_SIMP_TAC[MODULE_INTEGER_RING_ZPOW]; ALL_TAC] THEN
  ABBREV_TAC `Tor = module_torsion integer_ring (G:A group,e)` THEN
  ABBREV_TAC `Sp = module_span integer_ring (G:A group,e) t` THEN
  SUBGOAL_THEN
   `submodule integer_ring (G:A group,e) Tor /\
    submodule integer_ring (G,e) Sp`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Tor"; "Sp"] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_TORSION; INTEGRAL_DOMAIN_INTEGER_RING;
                 SUBMODULE_MODULE_SPAN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Tor:A->bool) subgroup_of G /\ Sp subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A->bool) SUBSET Sp` ASSUME_TAC THENL
   [EXPAND_TAC "Sp" THEN ASM_SIMP_TAC[MODULE_SPAN_SUPERSET]; ALL_TAC] THEN
  SUBGOAL_THEN `module_independent integer_ring (G:A group,e) t`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[module_independent; INTEGER_RING; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`s:A->bool`; `c:A->int`] THEN STRIP_TAC THEN
    USE_THEN "indep"
     (MP_TAC o SPEC `\x:A. if x IN s then (c:A->int) x else &0`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `group_sum G s (\x:A. group_zpow G x (c x))` THEN
      CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      TRANS_TAC EQ_TRANS
       `group_sum G s (\x:A. group_zpow G x
                               (if x IN s then (c:A->int) x else &0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[GROUP_ZPOW_0];
        MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[]];
      DISCH_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Sp INTER Tor = {group_id G:A}` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Sp"; "Tor"] THEN
    MATCH_MP_TAC MODULE_SPAN_INDEPENDENT_INTER_TORSION THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_INTEGER_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_setmul G Sp Tor = group_carrier(G:A group)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SETMUL THEN ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; group_setmul; IN_ELIM_THM] THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` (X_CHOOSE_THEN `n:A->int`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`group_sum G t (\x:A. group_zpow G x (n x))`; `z:A`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      UNDISCH_TAC `submodule integer_ring (G:A group,e) Sp` THEN
      REWRITE_TAC[submodule; INTEGER_RING; IN_UNIV] THEN
      DISCH_THEN(MP_TAC o SPECL [`(n:A->int) x`; `x:A`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      EXPAND_TAC "Tor" THEN
      REWRITE_TAC[module_torsion; IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `&(group_element_order G (z:A)):int` THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; GROUP_NPOW] THEN
      ASM_SIMP_TAC[GROUP_POW_EQ_ID; DIVIDES_REFL];
      ASM_SMT_TAC[abelian_group; GROUP_SUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s subgroup_of G
        ==> module_torsion integer_ring (subgroup_generated G s,e) =
            s INTER Tor:A->bool`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Tor" THEN REWRITE_TAC[module_torsion] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `G:A group`; `e:int->A->A`; `Sp:A->bool`;
                 `Tor:A->bool`] MODULE_ISOMORPHISM_INTERNAL_DIRECT_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `(G:A group,(e:int->A->A))`;
                 `(subgroup_generated G (Sp:A->bool),(e:int->A->A))`;
                 `(subgroup_generated G (Tor:A->bool),(e:int->A->A))`]
    ISOMORPHIC_QUOTIENT_MODULE_TORSION) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; FST; CONJUNCT2 SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; INTER_IDEMPOT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_SUBMODULE] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP isoimp);
    DISCH_TAC] THEN
  MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; INTEGER_RING; INT_OF_NUM_EQ;
               ARITH_EQ] THEN
  MP_TAC(ISPECL [`integer_ring`; `free_module integer_ring (t:A->bool)`;
                 `(subgroup_generated G (Sp:A->bool),(e:int->A->A))`;
                 `quotient_module (G:A group,(e:int->A->A)) Tor`]
    ISOMORPHIC_MODULE_TRANS) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_FREE_MODULE_BASIS THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; module_basis] THEN CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`integer_ring`; `G:A group`; `e:int->A->A`;
                     `Sp:A->bool`; `t:A->bool`]
        MODULE_SPAN_SUBGROUP_GENERATED) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]] THEN
    MP_TAC(ISPECL [`integer_ring`; `subgroup_generated G (Sp:A->bool)`;
                   `e:int->A->A`; `G:A group`; `e:int->A->A`; `\x:A. x`;
                   `t:A->bool`] MODULE_INDEPENDENT_INJECTIVE_PREIMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; IMAGE_ID;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION];
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_SUBMODULE; MODULE_QUOTIENT_MODULE]]);;

let MODULE_FUNCTIONAL_EXISTS = prove
 (`!k G (e:A->B->B) x.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        x IN group_carrier G /\ ~(x = group_id G)
        ==> ?f. module_homomorphism k ((G,e),ring_module k) f /\
                f x = ring_1 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module_independent (k:A ring) (G,(e:A->B->B)) {x:B}`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_INSERT THEN
    ASM_REWRITE_TAC[MODULE_INDEPENDENT_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `m:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `m:B = group_id G` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN `module_span k (G,(e:A->B->B)) {} SUBSET {group_id G}`
      MP_TAC THENL
       [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
        ASM_SIMP_TAC[SUBMODULE_TRIVIAL; INTER_EMPTY; EMPTY_SUBSET];
        ASM SET_TAC[]];
      ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(x:B = group_id G)` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
    SUBGOAL_THEN `(e:A->B->B) a x = group_id G` ASSUME_TAC THENL
     [UNDISCH_TAC `group_mul G ((e:A->B->B) a x) (group_id G) = group_id G` THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_inv k a) (e a x)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(e:A->B->B) (ring_inv k a) (e a x) = e (ring_mul k (ring_inv k a) a) x`
      SUBST1_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[FIELD_MUL_LINV];
      FIRST_ASSUM(fun th ->
                  ASM_SIMP_TAC[MATCH_MP MODULE_SMUL_ID th; RING_INV])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `{x:B}`]
    MODULE_INDEPENDENT_EXTENDS_TO_BASIS) THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`]
      FINITELY_GENERATED_MODULE_FINITE_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`;
                   `b:B->bool`] MODULE_BASIS_FINITE_CARD) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_SPAN) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  ABBREV_TAC `p = \c:B->A. group_sum G b (\z. (e:A->B->B) (c z) z)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(free_module (k:A ring) (b:B->bool))`;
                 `SND(free_module (k:A ring) (b:B->bool))`; `G:B group`;
                 `e:A->B->B`; `p:(B->A)->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B->B->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\v:B. (q:B->B->A) v x` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `(G:B group,e:A->B->B)`; `free_module (k:A ring) (b:B->bool)`;
      `ring_module k:A group#(A->A->A)`; `q:B->B->A`; `\c:B->A. c x`]
     MODULE_HOMOMORPHISM_COMPOSE |> REWRITE_RULE[o_DEF]) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FREE_MODULE; ring_module; FST; SND;
                group_homomorphism; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
                SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; cartesian_product;
                EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION];
    BETA_TAC THEN
    SUBGOAL_THEN `(p:(B->A)->B) (free_module_basis k b x) = x` ASSUME_TAC
    THENL
     [EXPAND_TAC "p" THEN
      MP_TAC(ISPECL [`k:A ring`; `b:B->bool`; `G:B group`; `e:A->B->B`;
                     `\z:B. z`; `x:B`] GROUP_SUM_FREE_MODULE_BASIS) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `G:B group`; `e:A->B->B`; `b:B->bool`]
          MODULE_INDEPENDENT_IMP_SUBSET) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:B->B->A) x = free_module_basis k b x` SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[free_module_basis; RESTRICTION]]]);;

(* ------------------------------------------------------------------------- *)
(* The rank of the free part in a decomposition free x torsion is determined *)
(* by M (over a domain, by IBN), since M/torsion(M) is the free part         *)
(* (ISOMORPHIC_QUOTIENT_MODULE_TORSION in modules.ml).                       *)
(* ------------------------------------------------------------------------- *)

let MODULE_FREE_RANK_UNIQUE = prove
 (`!r G (e:A->B->B) (k:K->bool) (l:L->bool)
     (N:C group#(A->C->C)) (N':D group#(A->D->D)).
        integral_domain r /\ module r (G,e) /\ FINITE k /\ FINITE l /\
        module r N /\ module_torsion r N = group_carrier(FST N) /\
        module r N' /\ module_torsion r N' = group_carrier(FST N') /\
        isomorphic_module r ((G,e),prod_module (free_module r k) N) /\
        isomorphic_module r ((G,e),prod_module (free_module r l) N')
        ==> CARD k = CARD l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_FREE_MODULES_CARD_EQ THEN
  EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[integral_domain]; ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `quotient_module (G,e) (module_torsion r (G,(e:A->B->B)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_QUOTIENT_MODULE;
                 SUBMODULE_MODULE_TORSION] THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `free_module (r:A ring) (k:K->bool)`;
      `N:C group#(A->C->C)`] ISOMORPHIC_QUOTIENT_MODULE_TORSION);
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,e:A->B->B)`; `free_module (r:A ring) (l:L->bool)`;
      `N':D group#(A->D->D)`] ISOMORPHIC_QUOTIENT_MODULE_TORSION)] THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_TORSION_FREE_MODULE]);;

let PID_MODULE_RANK_UNIQUE = prove
 (`!r G (e:A->B->B) n m (p:num->A) k n' m' (p':num->A) k'.
        PID r /\ module r (G,e) /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j)) /\
        (!j. 1 <= j /\ j <= m' ==> ring_prime r (p' j)) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n))
           (sum_module (1..m)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p j) (k j)})))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n'))
           (sum_module (1..m')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p' j) (k' j)}))))
        ==> n = n'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!(q:num->A) h s.
        (!j. 1 <= j /\ j <= s ==> ring_prime r (q j))
        ==> module r (sum_module (1..s)
                       (\j. quotient_module (ring_module r)
                             (ideal_generated r {ring_pow r (q j) (h j)}))) /\
            module_torsion r
             (sum_module (1..s)
               (\j. quotient_module (ring_module r)
                     (ideal_generated r {ring_pow r (q j) (h j)}))) =
            group_carrier
             (FST(sum_module (1..s)
               (\j. quotient_module (ring_module r)
                     (ideal_generated r {ring_pow r (q j) (h j)}))))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. 1 <= j /\ j <= s
          ==> module r (quotient_module (ring_module r)
                         (ideal_generated r {ring_pow r (q j) (h j)})) /\
              module_torsion r
               (quotient_module (ring_module r)
                 (ideal_generated r {ring_pow r (q j) (h j)})) =
              group_carrier
               (FST(quotient_module (ring_module r)
                 (ideal_generated r {ring_pow r ((q:num->A) j) (h j)})))`
    ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_prime r ((q:num->A) j)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ring_module] THEN MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN
        REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
        REWRITE_TAC[SUBMODULE_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
        MATCH_MP_TAC MODULE_TORSION_QUOTIENT_RING THEN
        ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0] THEN
        ASM_SMT_TAC[ring_prime]];
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_SUM_MODULE;
        MATCH_MP_TAC MODULE_TORSION_SUM_MODULE] THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `1..n`; `1..n'`;
    `sum_module (1..m)
      (\j. quotient_module (ring_module r)
            (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)}))`;
    `sum_module (1..m')
      (\j. quotient_module (ring_module r)
            (ideal_generated r
              {ring_pow r ((p':num->A) j) ((k':num->num) j)}))`]
   MODULE_FREE_RANK_UNIQUE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; CARD_NUMSEG_1]);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem for a finite family of pairwise coprime     *)
(* elements of a PID: r/(a_1 ... a_k) is isomorphic to the sum of r/(a_i).   *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_QUOTIENT_RING_MODULE_PRODUCT = prove
 (`!r (a:K->A) k.
        PID r /\ FINITE k /\ ~(k = {}) /\
        (!i. i IN k ==> a i IN ring_carrier r) /\
        pairwise (\i j. ring_coprime r (a i,a j)) k
        ==> isomorphic_module r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_product r k a}),
              sum_module k
               (\i. quotient_module (ring_module r)
                     (ideal_generated r {a i})))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c:A. module r (quotient_module (ring_module r) (ideal_generated r {c}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC[NOT_INSERT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `k:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT; PAIRWISE_INSERT] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ASM_CASES_TAC `k:K->bool = {}` THENL
   [ASM_REWRITE_TAC[RING_PRODUCT_CLAUSES] THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; IN_SING] THEN
    MP_TAC(ISPECL [`r:A ring`; `i:K`;
                   `\i:K. quotient_module (ring_module r)
                           (ideal_generated r {(a:K->A) i})`]
      ISOMORPHIC_SUM_MODULE_SING) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (quotient_module (ring_module r) (ideal_generated r {(a:K->A) i}))
     (quotient_module (ring_module r)
       (ideal_generated r {ring_product r k (a:K->A)}))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_QUOTIENT_RING_MODULE_COPRIME THEN
    ASM_SIMP_TAC[PID_IMP_BEZOUT_RING] THEN
    MATCH_MP_TAC RING_COPRIME_PRODUCT THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (quotient_module (ring_module r) (ideal_generated r {(a:K->A) i}))
     (sum_module k
       (\i. quotient_module (ring_module r) (ideal_generated r {a i})))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN
    ASM_SIMP_TAC[ISOMORPHIC_MODULE_REFL];
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_PROD_MODULE] THEN
    MP_TAC(ISPECL [`r:A ring`; `i:K`; `k:K->bool`;
                   `\i:K. quotient_module (ring_module r)
                           (ideal_generated r {(a:K->A) i})`]
      ISOMORPHIC_SUM_MODULE_INSERT) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Representatives of the associate classes of a finite family of ring       *)
(* elements, each of maximal exponent within its class.                      *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_FACTORS_OF_PRIME_POWERS = prove
 (`!r (p:num->A) (k:num->num) S.
        PID r /\ FINITE S /\
        (!j. j IN S ==> ring_prime r (p j) /\ 1 <= k j)
        ==> ?s d.
              (!i. 1 <= i /\ i <= s
                   ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                       ~ring_unit r (d i)) /\
              (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
              (!c i. c IN ring_carrier r /\
                     (!j. j IN S
                          ==> ring_divides r (ring_pow r (p j) (k j)) c) /\
                     1 <= i /\ i <= s
                     ==> ring_divides r (d i) c) /\
              isomorphic_module r
               (sum_module S
                 (\j. quotient_module (ring_module r)
                       (ideal_generated r {ring_pow r (p j) (k j)})),
                sum_module (1..s)
                 (\i. quotient_module (ring_module r)
                       (ideal_generated r {d i})))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b /\ c ==> d`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!c:A. module r (quotient_module (ring_module r) (ideal_generated r {c}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!P. (!n S. CARD(S:num->bool) = n ==> P S) ==> (!S. P S)`) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "IH") THEN X_GEN_TAC `S:num->bool` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN STRIP_TAC THEN
  ASM_CASES_TAC `S:num->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
    MAP_EVERY EXISTS_TAC [`0`; `(\i. ring_1 r):num->A`] THEN
    REWRITE_TAC[ARITH_RULE `~(1 <= i /\ i <= 0) /\ ~(1 <= i /\ i < 0)`] THEN
    REWRITE_TAC[NUMSEG_CLAUSES; ARITH_EQ] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\j:num. j`) THEN
    REWRITE_TAC[NOT_IN_EMPTY; FINITE_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN S
        ==> (p:num->A) j IN ring_carrier r /\ ~(p j = ring_0 r) /\
            ~ring_unit r (p j) /\
            ring_pow r (p j) ((k:num->num) j) IN ring_carrier r`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_PRIME_IN_CARRIER; ring_prime; RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `S:num->bool`; `p:num->A`; `k:num->num`]
    FINITE_ASSOCIATE_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "Juniq") (LABEL_TAC "Jcover")))) THEN
  SUBGOAL_THEN `FINITE(J:num->bool) /\ ~(J = {}) /\ (!j. j IN J ==> j IN S)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET];
      ASM_SMT_TAC[MEMBER_NOT_EMPTY];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `CARD(S DIFF J:num->bool)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `S DIFF J:num->bool`) THEN
  ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->A`
   (CONJUNCTS_THEN2 (LABEL_TAC "d1") (CONJUNCTS_THEN2 (LABEL_TAC "d2")
     (CONJUNCTS_THEN2 (LABEL_TAC "d3") (LABEL_TAC "d4")))))) THEN
  SUBGOAL_THEN
   `pairwise (\i j. ring_coprime r
                     (ring_pow r ((p:num->A) i) ((k:num->num) i),
                      ring_pow r (p j) (k j))) J`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PID_COPRIME_PRIME_POWERS THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> ring_divides r (ring_pow r ((p:num->A) j) ((k:num->num) j))
                (ring_product r J (\j. ring_pow r (p j) (k j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`;
                   `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                   `{j:num}`; `J:num->bool`] RING_DIVIDES_PRODUCT_SUBSET) THEN
    ASM_SIMP_TAC[SING_SUBSET; RING_PRODUCT_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product r J (\j. ring_pow r ((p:num->A) j) ((k:num->num) j)) IN
    ring_carrier r /\
    ~(ring_product r J (\j. ring_pow r (p j) (k j)) = ring_0 r) /\
    ~ring_unit r (ring_product r J (\j. ring_pow r (p j) (k j))) /\
    (!c. c IN ring_carrier r /\
         (!j. j IN S ==> ring_divides r (ring_pow r (p j) (k j)) c)
         ==> ring_divides r (ring_product r J (\j. ring_pow r (p j) (k j)))
                            c) /\
    (!j. j IN S
         ==> ring_divides r (ring_pow r (p j) (k j))
                            (ring_product r J (\j. ring_pow r (p j) (k j))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[RING_PRODUCT];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN
      ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0];
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o
        check (is_neg o concl)) THEN
      DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_unit r (ring_pow r ((p:num->A) j) ((k:num->num) j))`
      MP_TAC THENL
       [ASM_SMT_TAC[RING_UNIT_DIVISOR; RING_DIVIDES_UNIT];
        ASM_SIMP_TAC[RING_UNIT_POW_EQ] THEN
        ASM_SMT_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`]];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`;
                     `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                     `J:num->bool`; `c:A`] RING_COPRIME_PRODUCT_DIVIDES) THEN
      ASM_SIMP_TAC[PID_IMP_UFD];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "Jcover"
       (MP_TAC o C MP (ASSUME `(j:num) IN S`) o SPEC `j:num`) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r ((p:num->A) i) ((k:num->num) i)` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r ((p:num->A) i) ((k:num->num) j)` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_ASSOCIATES_POW; RING_DIVIDES_ASSOCIATES];
        FIRST_X_ASSUM(MP_TAC o MATCH_MP
         (ARITH_RULE `a:num <= b ==> b = a + (b - a)`)) THEN
        DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN `(p:num->A) i IN ring_carrier r` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_POW_ADD; ring_divides; RING_POW; RING_MUL] THEN
        ASM_SMT_TAC[RING_POW]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `\j. ring_pow r ((p:num->A) j) ((k:num->num) j)`;
                 `J:num->bool`] ISOMORPHIC_QUOTIENT_RING_MODULE_PRODUCT) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `D = ring_product r J (\j. ring_pow r ((p:num->A) j) ((k:num->num) j))` THEN
  EXISTS_TAC `s + 1` THEN
  EXISTS_TAC `\i. if i = s + 1 then D else (d:num->A) i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "d1" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `i < s + 1 ==> ~(i = s + 1)`; EQ_ADD_RCANCEL] THEN
    COND_CASES_TAC THENL
     [USE_THEN "d3" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
      USE_THEN "d2" MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`c:A`; `i:num`] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    USE_THEN "d3" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `S = (S DIFF J) UNION (J:num->bool)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `1..s+1 = (1..s) UNION {s + 1}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_NUMSEG; IN_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (S DIFF J)
       (\j. quotient_module (ring_module r)
             (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)})))
     (sum_module J
       (\j. quotient_module (ring_module r)
             (ideal_generated r
               {ring_pow r ((p:num->A) j) ((k:num->num) j)})))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN SET_TAC[];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module
     (sum_module (1..s)
       (\i. quotient_module (ring_module r)
             (ideal_generated r {if i = s + 1 then D else (d:num->A) i})))
     (sum_module {s + 1}
       (\i. quotient_module (ring_module r)
             (ideal_generated r {if i = s + 1 then D else (d:num->A) i})))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_SUM_MODULE; MODULE_PROD_MODULE] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_DISJOINT_UNION THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_NUMSEG; IN_SING;
                NOT_IN_EMPTY] THEN
    ARITH_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN CONJ_TAC THENL
   [ISOMORPHIC_MODULE_TRANS_TAC
     `sum_module (1..s)
       (\i. quotient_module (ring_module r)
             (ideal_generated r {(d:num->A) i}))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ISOMORPHIC_SUM_MODULE_BIJECTIONS THEN
    REPEAT(EXISTS_TAC `\j:num. j`) THEN
    SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG;
             ARITH_RULE `i <= s ==> ~(i = s + 1)`] THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_REFL];
    ISOMORPHIC_MODULE_TRANS_TAC
     `quotient_module (ring_module r) (ideal_generated r {D:A})` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
      ASM_SIMP_TAC[MODULE_SUM_MODULE];
      MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
      ASM_SIMP_TAC[MODULE_SUM_MODULE; IN_SING] THEN
      MP_TAC(ISPECL [`r:A ring`; `s + 1`;
        `\i. quotient_module (ring_module r)
              (ideal_generated r {if i = s + 1 then D else (d:num->A) i})`]
        ISOMORPHIC_SUM_MODULE_SING) THEN
      REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The structure theorem in invariant-factor form: M is isomorphic to        *)
(* r^n x r/(d_1) x ... x r/(d_s) with d_1 | d_2 | ... | d_s nonzero          *)
(* non-units.                                                                *)
(* ------------------------------------------------------------------------- *)

let PID_MODULE_STRUCTURE_THEOREM_INVARIANT = prove
 (`!r G (e:A->B->B).
        PID r /\ module r (G,e) /\ finitely_generated_module r (G,e)
        ==> ?n s d.
              (!i. 1 <= i /\ i <= s
                   ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                       ~ring_unit r (d i)) /\
              (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
              isomorphic_module r
               ((G,e),
                prod_module (free_module r (1..n))
                 (sum_module (1..s)
                   (\i. quotient_module (ring_module r)
                         (ideal_generated r {d i}))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`]
    PID_MODULE_STRUCTURE_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `m:num`
   (X_CHOOSE_THEN `p:num->A` (X_CHOOSE_THEN `k:num->num`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:num->A`; `k:num->num`; `1..m`]
    PID_INVARIANT_FACTORS_OF_PRIME_POWERS) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `d:num->A`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `s:num`; `d:num->A`] THEN
  ASM_REWRITE_TAC[] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `prod_module (free_module r (1..n))
     (sum_module (1..m)
       (\j. quotient_module (ring_module r)
             (ideal_generated r
               {ring_pow r ((p:num->A) j) ((k:num->num) j)})))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_PROD_MODULE THEN
  ASM_REWRITE_TAC[ISOMORPHIC_MODULE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The layers M[p] INTER p^i M of a module: submodules killed by (p) that    *)
(* are mapped into each other by homomorphisms and onto each other by        *)
(* isomorphisms.                                                             *)
(* ------------------------------------------------------------------------- *)

let module_layer = new_definition
 `module_layer (r:A ring) (M:B group#(A->B->B)) p i =
        {x | x IN group_carrier(FST M) /\ SND M p x = group_id(FST M) /\
             ?y. y IN group_carrier(FST M) /\ x = SND M (ring_pow r p i) y}`;;

let SUBMODULE_MODULE_LAYER = prove
 (`!r G (e:A->B->B) p i.
        module r (G,e) /\ p IN ring_carrier r
        ==> submodule r (G,e) (module_layer r (G,e) p i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_layer r (G,e) p i =
    {x | x IN group_carrier G /\ (e:A->B->B) p x IN {group_id G}} INTER
    group_image (G,G) (e (ring_pow r p i))`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_layer; group_image; EXTENSION; IN_INTER; IN_ELIM_THM;
                IN_SING; IN_IMAGE; FST; SND] THEN
    MESON_TAC[];
    MATCH_MP_TAC SUBMODULE_INTER THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_SMUL_PREIMAGE THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL];
      MATCH_MP_TAC SUBMODULE_GROUP_IMAGE THEN EXISTS_TAC `e:A->B->B` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; RING_POW]]]);;

let MODULE_LAYER_KILLED = prove
 (`!r G (e:A->B->B) p i a x.
        module r (G,e) /\ p IN ring_carrier r /\
        a IN ideal_generated r {p} /\ x IN module_layer r (G,e) p i
        ==> e a x = group_id G`,
  REWRITE_TAC[module_layer; IN_ELIM_THM; FST; SND] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul r p c = ring_mul r c (p:A)` SUBST1_TAC THENL
   [ASM_MESON_TAC[RING_MUL_SYM]; MODULE_ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_LAYER = prove
 (`!r G (e:A->B->B) H (f:A->C->C) h p i.
        module r (G,e) /\ module r (H,f) /\ p IN ring_carrier r /\
        module_homomorphism r ((G,e),(H,f)) h
        ==> IMAGE h (module_layer r (G,e) p i) SUBSET
            module_layer r (H,f) p i`,
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE; module_layer; FST; SND; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    EXISTS_TAC `(h:B->C) y` THEN ASM_MESON_TAC[RING_POW]]);;

let ISOMORPHIC_MODULE_LAYER = prove
 (`!r G (e:A->B->B) H (f:A->C->C) p i.
        module r (G,e) /\ module r (H,f) /\ p IN ring_carrier r /\
        isomorphic_module r ((G,e),(H,f))
        ==> isomorphic_module r
             ((subgroup_generated G (module_layer r (G,e) p i),e),
              (subgroup_generated H (module_layer r (H,f) p i),f))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[isomorphic_module] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `h:B->C` THEN STRIP_TAC THEN EXISTS_TAC `h:B->C` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_BETWEEN_SUBMODULES THEN
  ASM_SIMP_TAC[SUBMODULE_MODULE_LAYER] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULE_ISOMORPHISM_CHOICE_INVERSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`; `h:B->C`;
                 `\y. @x. x IN group_carrier G /\ (h:B->C) x = y`]
                MODULE_ISOMORPHISM_INVERSE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_LAYER THEN
    ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `G:B group`;
                 `e:A->B->B`; `\y. @x. x IN group_carrier G /\ (h:B->C) x = y`;
                 `p:A`; `i:num`] MODULE_HOMOMORPHISM_LAYER) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN DISCH_TAC THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  EXISTS_TAC `@x. x IN group_carrier G /\ (h:B->C) x = z` THEN
  SUBGOAL_THEN `(z:C) IN group_carrier H` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:C) IN module_layer (r:A ring) (H,(f:A->C->C)) (p:A) i` THEN
    SIMP_TAC[module_layer; IN_ELIM_THM; FST; SND];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of cyclic modules r/(c^h) over a PID at a prime q: trivial unless  *)
(* c is associate to q and i < h, when the layer is the multiples of the     *)
(* coset of c^(h-1), on which a acts as zero exactly when q divides a.       *)
(* ------------------------------------------------------------------------- *)

let PID_CYCLIC_LAYER_TRIVIAL = prove
 (`!(r:A ring) c h q (i:num).
        PID r /\ ring_prime r c /\ ring_prime r q /\
        ~(ring_associates r c q /\ i < h)
        ==> module_layer r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_pow r c h})) q i =
            {group_id(FST(quotient_module (ring_module r)
                           (ideal_generated r {ring_pow r c h})))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier r /\ (q:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {ring_pow r c h} <=>
          ring_divides r (ring_pow r c h) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (quotient_module (ring_module r)
               (ideal_generated r {ring_pow r c h:A}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_pow r c h:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {ring_pow r c h:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `SND(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `q:A`; `i:num`] SUBMODULE_MODULE_LAYER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  ASM_REWRITE_TAC[module_layer; SUBSET; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `z:A->bool`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `ring_associates r c (q:A)` THENL
   [SUBGOAL_THEN `ring_divides r (ring_pow r c h) (ring_pow r (q:A) i)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_TRANS THEN
      EXISTS_TAC `ring_pow r (q:A) h` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_ASSOCIATES_POW; RING_DIVIDES_ASSOCIATES];
        SUBGOAL_THEN `i = h + (i - h:num)` SUBST1_TAC THENL
         [SUBGOAL_THEN `h:num <= i` MP_TAC THENL
           [ASM_SMT_TAC[NOT_LT]; ARITH_TAC];
          ASM_SIMP_TAC[RING_POW_ADD; RING_DIVIDES_RMUL; RING_DIVIDES_REFL;
                       RING_POW]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y:A = ring_add r (ring_sub r y (ring_mul r (ring_pow r q i) w))
                       (ring_mul r (ring_pow r q i) w)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r y t:A. y IN ring_carrier r /\ t IN ring_carrier r
                  ==> y = ring_add r (ring_sub r y t) t`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_SIMP_TAC[RING_DIVIDES_RMUL]];
    MATCH_MP_TAC RING_COPRIME_DIVPROD_LEFT THEN EXISTS_TAC `q:A` THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A`; `c:A`; `1`; `h:num`]
      PID_COPRIME_PRIME_POWERS) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN ASM_SMT_TAC[RING_ASSOCIATES_SYM]]);;

let PID_CYCLIC_LAYER_GENERATOR = prove
 (`!(r:A ring) c h q (i:num).
        PID r /\ ring_prime r c /\ ring_prime r q /\
        ring_associates r c q /\ i < h
        ==> right_coset (ring_additive_group r)
             (ideal_generated r {ring_pow r c h}) (ring_pow r c (h - 1)) IN
            module_layer r
             (quotient_module (ring_module r)
               (ideal_generated r {ring_pow r c h})) q i /\
            (!a. a IN ring_carrier r
                 ==> (SND(quotient_module (ring_module r)
                           (ideal_generated r {ring_pow r c h})) a
                       (right_coset (ring_additive_group r)
                         (ideal_generated r {ring_pow r c h})
                         (ring_pow r c (h - 1))) =
                      group_id(FST(quotient_module (ring_module r)
                                    (ideal_generated r {ring_pow r c h}))) <=>
                      ring_divides r q a)) /\
            (!x. x IN module_layer r
                       (quotient_module (ring_module r)
                         (ideal_generated r {ring_pow r c h})) q i
                 ==> ?a. a IN ring_carrier r /\
                         x = SND(quotient_module (ring_module r)
                                  (ideal_generated r {ring_pow r c h})) a
                              (right_coset (ring_additive_group r)
                                (ideal_generated r {ring_pow r c h})
                                (ring_pow r c (h - 1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier r /\ (q:A) IN ring_carrier r /\ ~(c = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow r c h = ring_mul r c (ring_pow r (c:A) (h - 1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `h = SUC(h - 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (ring_divides r (ring_pow r c h)
                (ring_mul r a (ring_pow r c (h - 1))) <=>
               ring_divides r q a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_pow r c h = ring_mul r (ring_pow r c (h - 1)) (c:A) /\
      ring_mul r a (ring_pow r c (h - 1)) =
      ring_mul r (ring_pow r c (h - 1)) (a:A)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0] THEN
    ASM_MESON_TAC[RING_ASSOCIATES_DIVIDES; RING_ASSOCIATES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {ring_pow r c h} <=>
          ring_divides r (ring_pow r c h) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; RING_POW; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_pow r c h:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {ring_pow r c h:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_POW; RING_MUL; RING_DIVIDES_REFL] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ring_pow r c (h - 1):A` THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    UNDISCH_TAC `ring_associates r c (q:A)` THEN
    REWRITE_TAC[ring_associates; ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC
     `right_coset (ring_additive_group r) jj
       (ring_mul r (ring_pow r w i) (ring_pow r c (h - 1 - i))):A->bool` THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `ring_mul r (ring_pow r w i) (ring_pow r c (h - 1 - i)):A` THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow r c (h - 1) =
      ring_mul r (ring_pow r q i)
       (ring_mul r (ring_pow r w i) (ring_pow r c (h - 1 - i))):A`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `h - 1 = i + (h - 1 - i)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD; ARITH_RULE `(i + j) - i:num = j`] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_MUL_ASSOC; RING_POW; RING_MUL];
      ASM_SMT_TAC[RING_POW; RING_MUL]];
    ASM_SIMP_TAC[RING_POW; RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_divides r (ring_pow r c (h - 1)) (y:A)` MP_TAC THENL
   [SUBGOAL_THEN `ring_divides r (ring_mul r c (ring_pow r c (h - 1)))
                                 (ring_mul r c (y:A))`
    MP_TAC THENL
     [MATCH_MP_TAC(MESON[RING_ASSOCIATES_DIVIDES]
       `!a b b'. ring_associates r a a /\ ring_associates r b b' /\
                 ring_divides r a b ==> ring_divides r a (b':A)`) THEN
      EXISTS_TAC `ring_mul r q (y:A)` THEN
      ASM_SIMP_TAC[RING_ASSOCIATES_REFL; RING_MUL; RING_POW] THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_ASSOCIATES_RMUL2] THEN
      ASM_SMT_TAC[RING_ASSOCIATES_SYM];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2; RING_POW]];
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul r (ring_pow r c (h - 1)) a =
      ring_mul r a (ring_pow r c (h - 1)):A`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[RING_POW];
      ASM_SMT_TAC[RING_POW]]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of binary and indexed products and of free modules over a domain.  *)
(* ------------------------------------------------------------------------- *)

let MODULE_LAYER_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) p i.
        module_layer r (prod_module M N) p i =
        {z | FST z IN module_layer r M p i /\ SND z IN module_layer r N p i}`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `p:A`; `i:num`] THEN
  REWRITE_TAC[prod_module; module_layer; FST; SND; PROD_GROUP; EXTENSION;
              FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; PAIR_EQ;
              EXISTS_PAIR_THM] THEN
  SMT_TAC[]);;

let MODULE_LAYER_PRODUCT_MODULE = prove
 (`!r k (M:K->B group#(A->B->B)) p i.
        module_layer r (product_module k M) p i =
        {x | EXTENSIONAL k x /\
             !j. j IN k ==> x j IN module_layer r (M j) p i}`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_FUN_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:K->B group`; `e:K->A->B->B`; `p:A`; `i:num`] THEN
  REWRITE_TAC[product_module; module_layer; FST; SND; ETA_AX;
              PRODUCT_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              RESTRICTION_EXTENSION; RESTRICTION_UNIQUE_ALT] THEN
  X_GEN_TAC `x:K->B` THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE
   [RIGHT_AND_EXISTS_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
   check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_TAC `y:K->B`) THEN
  EXISTS_TAC `RESTRICTION k (y:K->B)` THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let MODULE_LAYER_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) p i.
        integral_domain r /\ p IN ring_carrier r /\ ~(p = ring_0 r)
        ==> module_layer r (free_module r k) p i =
            {group_id(FST(free_module r k))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_TORSION_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[FREE_MODULE; FST; SND] THEN
  SPEC_TAC(`\a x. RESTRICTION k (\i. ring_mul r a ((x:K->A) i))`,
           `d:A->(K->A)->K->A`) THEN
  SPEC_TAC(`sum_group k (\i:K. ring_additive_group(r:A ring))`,
           `FF:(K->A)group`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[module_torsion; module_layer; FST; SND; EXTENSION; IN_ELIM_THM;
              IN_SING] THEN
  DISCH_TAC THEN X_GEN_TAC `x:K->A` THEN EQ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
    ASM_SIMP_TAC[GROUP_ID] THEN EXISTS_TAC `group_id FF:K->A` THEN
    ASM_SIMP_TAC[GROUP_ID; RING_POW]]);;

let MODULE_LAYER_SUBGROUP = prove
 (`!r (M:B group#(A->B->B)) p i.
        module r M /\ p IN ring_carrier r
        ==> module_layer r M p i subgroup_of FST M`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MESON_TAC[SUBMODULE_IMP_SUBGROUP; SUBMODULE_MODULE_LAYER]);;

let ISOMORPHIC_FREE_MODULE_LAYER_PRODUCT = prove
 (`!r q i G0 (e0:A->B->B) (G:K->C group) (e:K->A->C->C) (g:K->C) J s.
        ring_prime r q /\ FINITE s /\ J SUBSET s /\
        module r (G0,e0) /\ module_layer r (G0,e0) q i = {group_id G0} /\
        (!j. j IN s ==> module r (G j,e j)) /\
        (!j. j IN J
             ==> g j IN module_layer r (G j,e j) q i /\
                 (!a. a IN ring_carrier r
                      ==> (e j a (g j) = group_id(G j) <=>
                           ring_divides r q a)) /\
                 (!x. x IN module_layer r (G j,e j) q i
                      ==> ?a. a IN ring_carrier r /\ x = e j a (g j))) /\
        (!j. j IN s DIFF J
             ==> module_layer r (G j,e j) q i = {group_id(G j)})
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             (free_module (quotient_ring r (ideal_generated r {q})) J,
              (subgroup_generated
                (FST(prod_module (G0,e0) (product_module s (\j. G j,e j))))
                (module_layer r
                  (prod_module (G0,e0) (product_module s (\j. G j,e j))) q i),
               coset_action
                (SND(prod_module (G0,e0)
                      (product_module s (\j. G j,e j))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_PRIME_IN_CARRIER) THEN
  SUBGOAL_THEN `FINITE(J:K->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ideal_generated r {q} <=> ring_divides r q a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `{q:A}`] RING_IDEAL_IDEAL_GENERATED) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `module r (prod_module (G0,e0) (product_module s (\j. G j,e j))) /\
    module_layer r (prod_module (G0,e0) (product_module s (\j. G j,e j))) q i
    subgroup_of FST(prod_module (G0,(e0:A->B->B))
                     (product_module s (\j. (G:K->C group) j,
                                            (e:K->A->C->C) j)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_PROD_MODULE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULE_LAYER_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_layer (r:A ring)
     (prod_module (G0:B group,(e0:A->B->B))
       (product_module s (\j. (G:K->C group) j,(e:K->A->C->C) j))) q i =
    {z | FST z = group_id G0 /\ EXTENSIONAL s (SND z) /\
         !j. j IN s
             ==> SND z j IN
                 module_layer r ((G:K->C group) j,(e:K->A->C->C) j) q i}`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[MODULE_LAYER_PROD_MODULE; MODULE_LAYER_PRODUCT_MODULE;
                    IN_SING; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `Iq = ideal_generated r {q:A}` THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> (g:K->C) j IN group_carrier(G j) /\
            (!b. b IN Iq ==> (e:K->A->C->C) j b (g j) = group_id(G j)) /\
            (!a. a IN ring_carrier r
                 ==> coset_action (e j) (ring_coset r Iq a) (g j) =
                     e j a (g j))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(g:K->C) j IN group_carrier(G j)` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:K->C) j IN
        module_layer r ((G:K->C group) j,(e:K->A->C->C) j) q i` THEN
      SIMP_TAC[module_layer; IN_ELIM_THM; FST; SND];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN Iq ==> (e:K->A->C->C) j b (g j) = group_id(G j)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COSET_ACTION_RING_COSET THEN
    EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE; isomorphic_module] THEN
  EXISTS_TAC
   `\v:K->A->bool.
      group_id(G0:B group),
      RESTRICTION s (\j. if j IN J
                         then coset_action ((e:K->A->C->C) j) (v j)
                                           ((g:K->C) j)
                         else group_id((G:K->C group) j))` THEN
  ASM_SIMP_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM;
               GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  REWRITE_TAC[prod_module; product_module; FST; SND; ETA_AX] THEN
  REWRITE_TAC[PROD_GROUP; PRODUCT_GROUP; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; QUOTIENT_RING_0] THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!j. j IN s
        ==> group_id((G:K->C group) j) IN module_layer r (G j,e j) q i /\
            (!a x. a IN ring_carrier r /\ x IN module_layer r (G j,e j) q i
                   ==> (e:K->A->C->C) j a x IN module_layer r (G j,e j) q i) /\
            (!x. x IN module_layer r (G j,e j) q i
                 ==> x IN group_carrier(G j)) /\
            (!b x. b IN Iq /\ x IN module_layer r (G j,e j) q i
                   ==> e j b x = group_id(G j))`
  (LABEL_TAC "L") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:K->C group) j`; `(e:K->A->C->C) j`;
                   `q:A`; `i:num`] SUBMODULE_MODULE_LAYER) THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:K->C group) j`; `(e:K->A->C->C) j`;
                   `q:A`; `i:num`] MODULE_LAYER_KILLED) THEN
    ASM_SIMP_TAC[submodule; subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c u v. coset_action (\a (x,y). (e0:A->B->B) a x,
                         RESTRICTION s (\i. (e:K->A->C->C) i a (y i)))
                         c (u,v) =
            coset_action e0 c u,
            RESTRICTION s (\i. coset_action (e i) c ((v:K->C) i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[coset_action]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:K->A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUBSET];
    MAP_EVERY X_GEN_TAC [`x:K->A->bool`; `y:K->A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `y:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:A->bool`; `x:K->A->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
     STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(e0:A->B->B) b (group_id G0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC COSET_ACTION_RING_COSET THEN EXISTS_TAC `G0:B group` THEN
        ASM_SIMP_TAC[GROUP_ID] THEN
        ASM_SMT_TAC[MODULE_SMUL_ID; RING_DIVIDES_IN_CARRIER];
        ASM_SMT_TAC[MODULE_SMUL_ID]];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THENL
     [FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
        check (free_in `x:K->A->bool` o concl)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RESTRICTION; QUOTIENT_RING_MUL; RING_MUL] THEN
      SUBGOAL_THEN
       `(e:K->A->C->C) j a ((g:K->C) j) IN module_layer r (G j,e j) q i`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `coset_action ((e:K->A->C->C) j) (ring_coset r Iq b)
          (e j a ((g:K->C) j)) = e j b (e j a (g j))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC COSET_ACTION_RING_COSET THEN
        EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[] THEN
        ASM_MESON_TAC[];
        MODULE_ASM_SIMP_TAC[]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(e:K->A->C->C) j b (group_id((G:K->C group) j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC COSET_ACTION_RING_COSET THEN
        EXISTS_TAC `(G:K->C group) j` THEN ASM_SIMP_TAC[GROUP_ID] THEN
        ASM_MESON_TAC[MODULE_SMUL_ID; RING_DIVIDES_IN_CARRIER];
        ASM_SMT_TAC[MODULE_SMUL_ID]]];
    X_GEN_TAC `x:K->A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUBSET];
    MAP_EVERY X_GEN_TAC [`x:K->A->bool`; `y:K->A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `j:K` THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_SMT_TAC[GROUP_MUL_LID; GROUP_ID]] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `y:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_ADD; RING_ADD] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[];
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:B#(K->C)` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:K->A->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      REWRITE_TAC[FST; SND; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
        check (free_in `x:K->A->bool` o concl)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUBSET];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `!j. ?a. j IN J ==> a IN ring_carrier r /\
                         SND(z:B#(K->C)) j = (e:K->A->C->C) j a ((g:K->C) j)`
    MP_TAC THENL
     [X_GEN_TAC `j:K` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
        check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
      REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `aa:K->A`)] THEN
    EXISTS_TAC `RESTRICTION J (\j. ring_coset r Iq ((aa:K->A) j))` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `j:K` THEN DISCH_TAC THEN EXISTS_TAC `(aa:K->A) j` THEN
      ASM_SIMP_TAC[RESTRICTION]] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM PAIR] THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RESTRICTION];
      SUBGOAL_THEN `(j:K) IN s DIFF J` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[IN_DIFF]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN s`) o SPEC `j:K` o
        check (fun th -> is_forall(concl th) &&
                         free_in `z:B#(K->C)` (concl th))) THEN
      FIRST_X_ASSUM((fun th -> REWRITE_TAC
          [MP (SPEC `j:K` th) (ASSUME `(j:K) IN s DIFF J`)]) o
        check (free_in `(DIFF):(K->bool)->(K->bool)->K->bool` o concl)) THEN
      REWRITE_TAC[IN_SING] THEN MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:K->A->bool`; `y:K->A->bool`] THEN
    REWRITE_TAC[PAIR_EQ; RESTRICTION_EXTENSION] THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `RESTRICTION J (x:K->A->bool)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC[RESTRICTION_UNIQUE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:K) IN s` ASSUME_TAC THENL
     [UNDISCH_TAC `(J:K->bool) SUBSET s` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:K` o check (fun th ->
      is_forall(concl th) && free_in `x:K->A->bool` (concl th) &&
      free_in `y:K->A->bool` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `x:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `y:K->A->bool` o concl)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ] THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(j:K) IN J`) o SPEC `j:K` o
      check (free_in `ring_divides:A ring->A->A->bool` o concl)) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub r a b:A` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `module r ((G:K->C group) j,(e:K->A->C->C) j)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MODULE_ASM_SIMP_TAC[GROUP_DIV_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The layers of r^n x r/(p_1^k_1) x ... x r/(p_m^k_m) at a prime q, and     *)
(* the uniqueness of the elementary divisors: the number of j with p_j       *)
(* associate to q and k_j = h is determined by the module.                   *)
(* ------------------------------------------------------------------------- *)

let PID_ELEMENTARY_LAYER = prove
 (`!(r:A ring) n m (p:num->A) (k:num->num) q i.
        PID r /\ ring_prime r q /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j)
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             (free_module (quotient_ring r (ideal_generated r {q}))
               {j | j IN 1..m /\ ring_associates r (p j) q /\ i < k j},
              (subgroup_generated
                (FST(prod_module (free_module r (1..n))
                      (sum_module (1..m)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r {ring_pow r (p j) (k j)})))))
                (module_layer r
                  (prod_module (free_module r (1..n))
                    (sum_module (1..m)
                      (\j. quotient_module (ring_module r)
                            (ideal_generated r {ring_pow r (p j) (k j)}))))
                  q i),
               coset_action
                (SND(prod_module (free_module r (1..n))
                      (sum_module (1..m)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r
                                {ring_pow r (p j) (k j)})))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `q:A`; `i:num`;
    `FST(free_module (r:A ring) (1..n))`;
    `SND(free_module (r:A ring) (1..n))`;
    `\j. FST(quotient_module (ring_module r)
              (ideal_generated r
                {ring_pow r ((p:num->A) j) ((k:num->num) j)}))`;
    `\j. SND(quotient_module (ring_module r)
              (ideal_generated r
                {ring_pow r ((p:num->A) j) ((k:num->num) j)}))`;
    `\j. right_coset (ring_additive_group r)
          (ideal_generated r {ring_pow r ((p:num->A) j) ((k:num->num) j)})
          (ring_pow r (p j) (k j - 1))`;
    `{j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
          i < (k:num->num) j}`;
    `1..m`] ISOMORPHIC_FREE_MODULE_LAYER_PRODUCT) THEN
  REWRITE_TAC[PAIR; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_FREE_MODULE; MODULE_LAYER_FREE_MODULE;
               MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN CONJ_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [MATCH_MP_TAC PID_CYCLIC_LAYER_GENERATOR;
    MATCH_MP_TAC PID_CYCLIC_LAYER_TRIVIAL] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_NUMSEG]);;

let MODULE_LAYER_COSET_ACTION = prove
 (`!r (M:B group#(A->B->B)) q i.
        module r M /\ q IN ring_carrier r
        ==> module (quotient_ring r (ideal_generated r {q}))
             (subgroup_generated (FST M) (module_layer r M q i),
              coset_action (SND M))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `q:A`; `i:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_layer (r:A ring) (G:B group,(e:A->B->B)) q i subgroup_of G`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_LAYER; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_COSET_ACTION THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; MODULE_SUBMODULE;
               SUBMODULE_MODULE_LAYER; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_MESON_TAC[MODULE_LAYER_KILLED]);;

let ISOMORPHIC_MODULE_LAYER_COSET_ACTION = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) q i.
        module r M /\ module r N /\ q IN ring_carrier r /\
        isomorphic_module r (M,N)
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             ((subgroup_generated (FST M) (module_layer r M q i),
               coset_action (SND M)),
              (subgroup_generated (FST N) (module_layer r N q i),
               coset_action (SND N)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `q:A`; `i:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_layer (r:A ring) (G:B group,(e:A->B->B)) q i subgroup_of G /\
    module_layer r (H:C group,(f:A->C->C)) q i subgroup_of H`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_MODULE_LAYER; SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_COSET_ACTION THEN
  ASM_SIMP_TAC[ISOMORPHIC_MODULE_LAYER; RING_IDEAL_IDEAL_GENERATED;
               MODULE_SUBMODULE; SUBMODULE_MODULE_LAYER;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED] THEN
  ASM_SMT_TAC[MODULE_LAYER_KILLED]);;

let PID_ELEMENTARY_DIVISORS_UNIQUE = prove
 (`!(r:A ring) n m (p:num->A) (k:num->num) n' m' (p':num->A) (k':num->num).
        PID r /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> ring_prime r (p' j) /\ 1 <= k' j) /\
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..m)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p j) (k j)}))),
          prod_module (free_module r (1..n'))
           (sum_module (1..m')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p' j) (k' j)}))))
        ==> !q h. ring_prime r q
                  ==> CARD {j | j IN 1..m /\ ring_associates r (p j) q /\
                                k j = h} =
                      CARD {j | j IN 1..m' /\ ring_associates r (p' j) q /\
                                k' j = h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. CARD {j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
                  i < (k:num->num) j} =
        CARD {j | j IN 1..m' /\ ring_associates r ((p':num->A) j) q /\
                  i < (k':num->num) j}`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC(ISPEC `quotient_ring r (ideal_generated r {q:A})`
      ISOMORPHIC_FREE_MODULES_CARD_EQ) THEN
    SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN CONJ_TAC THENL
     [SIMP_TAC[QUOTIENT_RING_1; QUOTIENT_RING_0;
                RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {q:A}`; `ring_1 r:A`]
        IN_RING_COSET_SELF) THEN
      ASM_REWRITE_TAC[RING_1; RING_IDEAL_IDEAL_GENERATED] THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_DIVIDES_ONE] THEN
      ASM_SMT_TAC[ring_prime];
      ALL_TAC] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `(subgroup_generated
        (FST(prod_module (free_module r (1..n))
              (sum_module (1..m)
                (\j. quotient_module (ring_module r)
                      (ideal_generated r
                        {ring_pow r ((p:num->A) j) ((k:num->num) j)})))))
        (module_layer r
          (prod_module (free_module r (1..n))
            (sum_module (1..m)
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {ring_pow r (p j) (k j)}))))
          q i),
       coset_action
        (SND(prod_module (free_module r (1..n))
              (sum_module (1..m)
                (\j. quotient_module (ring_module r)
                      (ideal_generated r {ring_pow r (p j) (k j)}))))))` THEN
    ASM_SIMP_TAC[PID_ELEMENTARY_LAYER] THEN
    ISOMORPHIC_MODULE_TRANS_TAC
     `(subgroup_generated
        (FST(prod_module (free_module r (1..n'))
              (sum_module (1..m')
                (\j. quotient_module (ring_module r)
                      (ideal_generated r
                        {ring_pow r ((p':num->A) j) ((k':num->num) j)})))))
        (module_layer r
          (prod_module (free_module r (1..n'))
            (sum_module (1..m')
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {ring_pow r (p' j) (k' j)}))))
          q i),
       coset_action
        (SND(prod_module (free_module r (1..n'))
              (sum_module (1..m')
                (\j. quotient_module (ring_module r)
                      (ideal_generated r {ring_pow r (p' j) (k' j)}))))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ISOMORPHIC_MODULE_LAYER_COSET_ACTION THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC MODULE_PROD_MODULE THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC MODULE_SUM_MODULE THEN
      SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
      MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
      ASM_SIMP_TAC[PID_ELEMENTARY_LAYER; MODULE_FREE_MODULE] THEN
      MATCH_MP_TAC MODULE_LAYER_COSET_ACTION THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_PROD_MODULE THEN
      REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC MODULE_SUM_MODULE THEN
      SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED]];
    ALL_TAC] THEN
  ASM_CASES_TAC `h = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{j | j IN 1..m /\ ring_associates r ((p:num->A) j) q /\
           (k:num->num) j = 0} = {} /\
      {j | j IN 1..m' /\ ring_associates r ((p':num->A) j) q /\
           (k':num->num) j = 0} = {}`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; IN_NUMSEG] THEN
    CONJ_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        free_in `k:num->num` (concl th) &&
        is_imp(snd(strip_forall(concl th)))));
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        free_in `k':num->num` (concl th) &&
        is_imp(snd(strip_forall(concl th)))))] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m (p:num->A) (k:num->num).
        {j | j IN 1..m /\ ring_associates r (p j) q /\ k j = h} =
        {j | j IN 1..m /\ ring_associates r (p j) q /\ h - 1 < k j} DIFF
        {j | j IN 1..m /\ ring_associates r (p j) q /\ h < k j}`
  (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `!x:num. x = h <=> h - 1 < x /\ ~(h < x)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(h = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF] THEN MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CARD_DIFF; FINITE_RESTRICT; FINITE_NUMSEG; SUBSET; IN_ELIM_THM;
           ARITH_RULE `h < k ==> h - 1 < k`] THEN
  ASM_REWRITE_TAC[]);;

let PID_MODULE_ELEMENTARY_DIVISORS_UNIQUE = prove
 (`!r G (e:A->B->B) n m (p:num->A) (k:num->num) n' m' (p':num->A)
     (k':num->num).
        PID r /\ module r (G,e) /\
        (!j. 1 <= j /\ j <= m ==> ring_prime r (p j) /\ 1 <= k j) /\
        (!j. 1 <= j /\ j <= m' ==> ring_prime r (p' j) /\ 1 <= k' j) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n))
           (sum_module (1..m)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p j) (k j)})))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n'))
           (sum_module (1..m')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {ring_pow r (p' j) (k' j)}))))
        ==> n = n' /\
            !q h. ring_prime r q
                  ==> CARD {j | j IN 1..m /\ ring_associates r (p j) q /\
                                k j = h} =
                      CARD {j | j IN 1..m' /\ ring_associates r (p' j) q /\
                                k' j = h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC PID_MODULE_RANK_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:B group`; `e:A->B->B`; `m:num`; `p:num->A`;
      `k:num->num`; `m':num`; `p':num->A`; `k':num->num`] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC PID_ELEMENTARY_DIVISORS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `n':num`] THEN ASM_REWRITE_TAC[] THEN
    ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_PROD_MODULE THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC MODULE_SUM_MODULE THEN
    SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of a cyclic module r/(d), d <> 0, at a prime q: trivial unless     *)
(* q^(i+1) divides d, when they are generated by the coset of d/q.           *)
(* ------------------------------------------------------------------------- *)

let PID_QUOTIENT_LAYER_GENERATOR = prove
 (`!(r:A ring) d q c (i:num).
        PID r /\ ring_prime r q /\ ~(d = ring_0 r) /\ c IN ring_carrier r /\
        d = ring_mul r (ring_pow r q (i + 1)) c
        ==> right_coset (ring_additive_group r) (ideal_generated r {d})
             (ring_mul r (ring_pow r q i) c) IN
            module_layer r
             (quotient_module (ring_module r) (ideal_generated r {d})) q i /\
            (!a. a IN ring_carrier r
                 ==> (SND(quotient_module (ring_module r)
                           (ideal_generated r {d})) a
                       (right_coset (ring_additive_group r)
                         (ideal_generated r {d})
                         (ring_mul r (ring_pow r q i) c)) =
                      group_id(FST(quotient_module (ring_module r)
                                    (ideal_generated r {d}))) <=>
                      ring_divides r q a)) /\
            (!x. x IN module_layer r
                       (quotient_module (ring_module r)
                         (ideal_generated r {d})) q i
                 ==> ?a. a IN ring_carrier r /\
                         x = SND(quotient_module (ring_module r)
                                  (ideal_generated r {d})) a
                              (right_coset (ring_additive_group r)
                                (ideal_generated r {d})
                                (ring_mul r (ring_pow r q i) c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r q (i + 1)) c =
    ring_mul r q (ring_mul r (ring_pow r q i) (c:A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    MATCH_MP_TAC(RING_RULE
     `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                  z IN ring_carrier r
                  ==> ring_mul r (ring_mul r x y) z =
                      ring_mul r y (ring_mul r x z)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `d:A`)) THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
   `ring_mul r (ring_pow r q (i + 1)) c =
    ring_mul r q (ring_mul r (ring_pow r q i) (c:A))`]) THEN
  ABBREV_TAC `t = ring_mul r (ring_pow r q i) (c:A)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier r /\ ~(t = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_mul r q t = ring_0 (r:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {ring_mul r q t} <=>
          ring_divides r (ring_mul r q t) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier r
          ==> (ring_divides r (ring_mul r q t) (ring_mul r a t) <=>
               ring_divides r q a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul r q t = ring_mul r t (q:A) /\
                  ring_mul r a t = ring_mul r t (a:A)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_DIVIDES_LMUL2]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_mul r q t:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {ring_mul r q t:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_REFL] THEN CONJ_TAC THENL
     [EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `right_coset (ring_additive_group r) jj (c:A)` THEN
      CONJ_TAC THENL [EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "t" THEN ASM_MESON_TAC[RING_POW]];
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[module_layer; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_DIVIDES_LMUL2] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul r t a = ring_mul r a (t:A)` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let PID_QUOTIENT_LAYER_TRIVIAL = prove
 (`!(r:A ring) d q (i:num).
        PID r /\ ring_prime r q /\ d IN ring_carrier r /\ ~(d = ring_0 r) /\
        ~(ring_divides r (ring_pow r q (i + 1)) d)
        ==> module_layer r
             (quotient_module (ring_module r) (ideal_generated r {d})) q i =
            {group_id(FST(quotient_module (ring_module r)
                           (ideal_generated r {d})))}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:A. w IN ring_carrier r /\
          ring_divides r d (ring_mul r (ring_pow r q (i + 1)) w)
          ==> ring_divides r d (ring_mul r (ring_pow r q i) w)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:A` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o check
     (fun th -> concl th =
       `ring_divides r d (ring_mul r (ring_pow r q (i + 1)) (w:A))`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    ASM_CASES_TAC `ring_divides r q (c:A)` THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o check
       (fun th -> concl th = `ring_divides r q (c:A)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `c':A` STRIP_ASSUME_TAC o
        CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      EXISTS_TAC `c':A` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `q:A`] THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      UNDISCH_TAC
       `ring_mul r (ring_pow r q (i + 1)) w = ring_mul r d (c:A)` THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a q w d c':A.
          a IN ring_carrier r /\ q IN ring_carrier r /\ w IN ring_carrier r /\
          d IN ring_carrier r /\ c' IN ring_carrier r
          ==> ring_mul r (ring_mul r a q) w =
              ring_mul r d (ring_mul r q c')
              ==> ring_mul r q (ring_mul r a w) =
                  ring_mul r q (ring_mul r d c')`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_coprime r (c:A,ring_pow r q (i + 1))` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[RING_COPRIME_SYM] THEN
      MATCH_MP_TAC RING_COPRIME_LPOW THEN
      ASM_SIMP_TAC[PID_IMP_UFD; RING_IRREDUCIBLE_COPRIME_EQ;
                   PID_IRREDUCIBLE_EQ_PRIME];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `~ring_divides r (ring_pow r q (i + 1)) (d:A)`)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC RING_COPRIME_DIVPROD_RIGHT THEN EXISTS_TAC `c:A` THEN
    ASM_SIMP_TAC[PID_IMP_UFD] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th =
      `ring_mul r (ring_pow r q (i + 1)) w = ring_mul r d (c:A)`)) THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ideal_generated r {d} <=> ring_divides r d y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (quotient_module (ring_module r) (ideal_generated r {d:A}))`
  ASSUME_TAC THENL
   [SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {d:A}`]
    QUOTIENT_RING_MODULE_CLAUSES) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ABBREV_TAC `jj = ideal_generated r {d:A}` THEN
  ABBREV_TAC `Q = quotient_module (ring_module r) (jj:A->bool)` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `SND(Q:(A->bool)group#(A->(A->bool)->A->bool))`;
                 `q:A`; `i:num`] SUBMODULE_MODULE_LAYER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  REWRITE_TAC[PAIR; subgroup_of] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN
  ASM_REWRITE_TAC[module_layer; SUBSET; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `z:A->bool`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) MP_TAC)))) THEN
  ASM_SIMP_TAC[RING_POW; RING_MUL; RING_SUB] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `y:A = ring_add r (ring_sub r y (ring_mul r (ring_pow r q i) w))
                     (ring_mul r (ring_pow r q i) w)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r y t:A. y IN ring_carrier r /\ t IN ring_carrier r
                ==> y = ring_add r (ring_sub r y t) t`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul r (ring_pow r q (i + 1)) w =
    ring_sub r (ring_mul r q y)
     (ring_mul r q (ring_sub r y (ring_mul r (ring_pow r q i) (w:A))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    MATCH_MP_TAC(RING_RULE
     `!r q x y w:A. q IN ring_carrier r /\ x IN ring_carrier r /\
                    y IN ring_carrier r /\ w IN ring_carrier r
                    ==> ring_mul r (ring_mul r x q) w =
                        ring_sub r (ring_mul r q y)
                         (ring_mul r q (ring_sub r y (ring_mul r x w)))`) THEN
    ASM_SIMP_TAC[RING_POW];
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_SIMP_TAC[RING_DIVIDES_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Layers of r^n x r/(d_1) x ... x r/(d_s) and their dimensions: the number  *)
(* of j with q^(i+1) dividing d_j is an isomorphism invariant.               *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_LAYER = prove
 (`!(r:A ring) n s (d:num->A) q i.
        PID r /\ ring_prime r q /\
        (!j. 1 <= j /\ j <= s ==> d j IN ring_carrier r /\ ~(d j = ring_0 r))
        ==> isomorphic_module (quotient_ring r (ideal_generated r {q}))
             (free_module (quotient_ring r (ideal_generated r {q}))
               {j | j IN 1..s /\ ring_divides r (ring_pow r q (i + 1)) (d j)},
              (subgroup_generated
                (FST(prod_module (free_module r (1..n))
                      (sum_module (1..s)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r {d j})))))
                (module_layer r
                  (prod_module (free_module r (1..n))
                    (sum_module (1..s)
                      (\j. quotient_module (ring_module r)
                            (ideal_generated r {d j}))))
                  q i),
               coset_action
                (SND(prod_module (free_module r (1..n))
                      (sum_module (1..s)
                        (\j. quotient_module (ring_module r)
                              (ideal_generated r {d j})))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `q:A`; `i:num`;
    `FST(free_module (r:A ring) (1..n))`;
    `SND(free_module (r:A ring) (1..n))`;
    `\j. FST(quotient_module (ring_module r)
              (ideal_generated r {(d:num->A) j}))`;
    `\j. SND(quotient_module (ring_module r)
              (ideal_generated r {(d:num->A) j}))`;
    `\j. right_coset (ring_additive_group r) (ideal_generated r {(d:num->A) j})
          (ring_mul r (ring_pow r q i)
            (@c. c IN ring_carrier r /\
                 d j = ring_mul r (ring_pow r q (i + 1)) c))`;
    `{j | j IN 1..s /\ ring_divides r (ring_pow r q (i + 1)) ((d:num->A) j)}`;
    `1..s`] ISOMORPHIC_FREE_MODULE_LAYER_PRODUCT) THEN
  REWRITE_TAC[PAIR; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER; ring_prime]; ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; MODULE_FREE_MODULE; MODULE_LAYER_FREE_MODULE;
               MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DIFF] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN CONJ_TAC THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `?c:A. c IN ring_carrier r /\
            (d:num->A) j = ring_mul r (ring_pow r q (i + 1)) c`
    MP_TAC THENL [ASM_MESON_TAC[ring_divides]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC
     `c = @c:A. c IN ring_carrier r /\
                (d:num->A) j = ring_mul r (ring_pow r q (i + 1)) c` THEN
    STRIP_TAC THEN MATCH_MP_TAC PID_QUOTIENT_LAYER_GENERATOR THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_NUMSEG];
    MATCH_MP_TAC PID_QUOTIENT_LAYER_TRIVIAL THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[IN_NUMSEG]]);;

let PID_INVARIANT_LAYER_COUNTS = prove
 (`!(r:A ring) n s (d:num->A) n' s' (d':num->A) q i.
        PID r /\ ring_prime r q /\
        (!j. 1 <= j /\ j <= s
             ==> d j IN ring_carrier r /\ ~(d j = ring_0 r)) /\
        (!j. 1 <= j /\ j <= s'
             ==> d' j IN ring_carrier r /\ ~(d' j = ring_0 r)) /\
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r) (ideal_generated r {d j}))),
          prod_module (free_module r (1..n'))
           (sum_module (1..s')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d' j}))))
        ==> CARD {j | j IN 1..s /\
                      ring_divides r (ring_pow r q (i + 1)) (d j)} =
            CARD {j | j IN 1..s' /\
                      ring_divides r (ring_pow r q (i + 1)) (d' j)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_PRIME_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `quotient_ring r (ideal_generated r {q:A})`
    ISOMORPHIC_FREE_MODULES_CARD_EQ) THEN
  SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG] THEN CONJ_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_1; QUOTIENT_RING_0;
             RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {q:A}`; `ring_1 r:A`]
      IN_RING_COSET_SELF) THEN
    ASM_REWRITE_TAC[RING_1; RING_IDEAL_IDEAL_GENERATED] THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; RING_DIVIDES_ONE] THEN
    ASM_SMT_TAC[ring_prime];
    ALL_TAC] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `(subgroup_generated
      (FST(prod_module (free_module r (1..n))
            (sum_module (1..s)
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {(d:num->A) j})))))
      (module_layer r
        (prod_module (free_module r (1..n))
          (sum_module (1..s)
            (\j. quotient_module (ring_module r)
                  (ideal_generated r {d j}))))
        q i),
     coset_action
      (SND(prod_module (free_module r (1..n))
            (sum_module (1..s)
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {d j}))))))` THEN
  ASM_SIMP_TAC[PID_INVARIANT_LAYER] THEN
  ISOMORPHIC_MODULE_TRANS_TAC
   `(subgroup_generated
      (FST(prod_module (free_module r (1..n'))
            (sum_module (1..s')
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {(d':num->A) j})))))
      (module_layer r
        (prod_module (free_module r (1..n'))
          (sum_module (1..s')
            (\j. quotient_module (ring_module r)
                  (ideal_generated r {d' j}))))
        q i),
     coset_action
      (SND(prod_module (free_module r (1..n'))
            (sum_module (1..s')
              (\j. quotient_module (ring_module r)
                    (ideal_generated r {d' j}))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_LAYER_COSET_ACTION THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC MODULE_PROD_MODULE THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC MODULE_SUM_MODULE THEN
    SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[PID_INVARIANT_LAYER; MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_LAYER_COSET_ACTION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_PROD_MODULE THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC MODULE_SUM_MODULE THEN
    SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the invariant factors: two decompositions r^n x r/(d_1) x   *)
(* ... x r/(d_s) with d_1 | ... | d_s nonzero non-units have s = s' and      *)
(* each d_i associate to d'_i (and n = n').                                  *)
(* ------------------------------------------------------------------------- *)

let PID_INVARIANT_FACTORS_UNIQUE = prove
 (`!(r:A ring) n s (d:num->A) n' s' (d':num->A).
        PID r /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                 ~ring_unit r (d i)) /\
        (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier r /\ ~(d' i = ring_0 r) /\
                 ~ring_unit r (d' i)) /\
        (!i. 1 <= i /\ i < s' ==> ring_divides r (d' i) (d'(i + 1))) /\
        isomorphic_module r
         (prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r) (ideal_generated r {d j}))),
          prod_module (free_module r (1..n'))
           (sum_module (1..s')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d' j}))))
        ==> s = s' /\
            !i. 1 <= i /\ i <= s ==> ring_associates r (d i) (d' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_UFD) THEN
  MP_TAC(ISPECL [`r:A ring`; `d:num->A`; `s:num`] RING_DIVIDES_CHAIN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ch") THEN
  MP_TAC(ISPECL [`r:A ring`; `d':num->A`; `s':num`] RING_DIVIDES_CHAIN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ch'") THEN
  SUBGOAL_THEN
   `!q h. ring_prime r q /\ 1 <= h
          ==> CARD {j | j IN 1..s /\
                        ring_divides r (ring_pow r q h) ((d:num->A) j)} =
              CARD {j | j IN 1..s' /\
                        ring_divides r (ring_pow r q h) ((d':num->A) j)}`
  (LABEL_TAC "cnt") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `n:num`; `s:num`; `d:num->A`; `n':num`;
                   `s':num`; `d':num->A`; `q:A`; `h - 1`]
      PID_INVARIANT_LAYER_COUNTS) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= h ==> h - 1 + 1 = h`];
    ALL_TAC] THEN
  SUBGOAL_THEN `s:num = s'` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
     [ASM_CASES_TAC `s = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `(d:num->A) 1`] UFD_PRIME_FACTOR_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ARITH_RULE `~(s = 0) ==> 1 <= 1 /\ 1 <= s`];
        DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)] THEN
      USE_THEN "cnt" (MP_TAC o SPECL [`q:A`; `1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_POW_1 o
                  MATCH_MP RING_PRIME_IN_CARRIER) THEN
      SUBGOAL_THEN
       `{j | j IN 1..s /\ ring_divides r q ((d:num->A) j)} = 1..s`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
        X_GEN_TAC `j:num` THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(d:num->A) 1` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "ch" MATCH_MP_TAC THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[CARD_NUMSEG_1] THEN DISCH_THEN SUBST1_TAC THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1] THEN
        MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM]];
      ASM_CASES_TAC `s' = 0` THEN ASM_REWRITE_TAC[LE_0] THEN
      MP_TAC(ISPECL [`r:A ring`; `(d':num->A) 1`] UFD_PRIME_FACTOR_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[ARITH_RULE `~(s' = 0) ==> 1 <= 1 /\ 1 <= s'`];
        DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC)] THEN
      USE_THEN "cnt" (MP_TAC o SPECL [`q:A`; `1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_POW_1 o
                  MATCH_MP RING_PRIME_IN_CARRIER) THEN
      SUBGOAL_THEN
       `{j | j IN 1..s' /\ ring_divides r q ((d':num->A) j)} = 1..s'`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
        X_GEN_TAC `j:num` THEN EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_DIVIDES_TRANS THEN EXISTS_TAC `(d':num->A) 1` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "ch'" MATCH_MP_TAC THEN
        ASM_ARITH_TAC;
        REWRITE_TAC[CARD_NUMSEG_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_1] THEN
        MATCH_MP_TAC CARD_SUBSET THEN
        SIMP_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `s:num = s'`)) THEN
  SUBGOAL_THEN
   `!q h j. ring_prime r q /\ 1 <= j /\ j <= s
            ==> (ring_divides r (ring_pow r q h) ((d:num->A) j) <=>
                 ring_divides r (ring_pow r q h) ((d':num->A) j))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `h = 0` THENL
     [ASM_SIMP_TAC[ring_pow; RING_DIVIDES_1]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{j | j IN 1..s /\ ring_divides r (ring_pow r q h) ((d:num->A) j)} =
      {j | j IN 1..s /\ ring_divides r (ring_pow r q h) ((d':num->A) j)}`
    MP_TAC THENL
     [MATCH_MP_TAC UPWARD_CLOSED_NUMSEG_EQ THEN EXISTS_TAC `s:num` THEN
      ASM_SIMP_TAC[ARITH_RULE `~(h = 0) ==> 1 <= h`] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC THEN
      ASM_SMT_TAC[RING_DIVIDES_TRANS];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[ring_associates] THEN
  CONJ_TAC THEN MATCH_MP_TAC PID_DIVIDES_PRIME_POWERS THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]);;

let PID_MODULE_INVARIANT_FACTORS_UNIQUE = prove
 (`!r G (e:A->B->B) n s (d:num->A) n' s' (d':num->A).
        PID r /\ module r (G,e) /\
        (!i. 1 <= i /\ i <= s
             ==> d i IN ring_carrier r /\ ~(d i = ring_0 r) /\
                 ~ring_unit r (d i)) /\
        (!i. 1 <= i /\ i < s ==> ring_divides r (d i) (d(i + 1))) /\
        (!i. 1 <= i /\ i <= s'
             ==> d' i IN ring_carrier r /\ ~(d' i = ring_0 r) /\
                 ~ring_unit r (d' i)) /\
        (!i. 1 <= i /\ i < s' ==> ring_divides r (d' i) (d'(i + 1))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n))
           (sum_module (1..s)
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d j})))) /\
        isomorphic_module r
         ((G,e),
          prod_module (free_module r (1..n'))
           (sum_module (1..s')
             (\j. quotient_module (ring_module r)
                   (ideal_generated r {d' j}))))
        ==> n = n' /\ s = s' /\
            !i. 1 <= i /\ i <= s ==> ring_associates r (d i) (d' i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `isomorphic_module r
     (prod_module (free_module r (1..n))
       (sum_module (1..s)
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d:num->A) j}))),
      prod_module (free_module r (1..n'))
       (sum_module (1..s')
         (\j. quotient_module (ring_module r)
               (ideal_generated r {(d':num->A) j}))))`
  ASSUME_TAC THENL
   [ISOMORPHIC_MODULE_TRANS_TAC `(G:B group,(e:A->B->B))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_PROD_MODULE THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN MATCH_MP_TAC MODULE_SUM_MODULE THEN
    SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC PID_INVARIANT_FACTORS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `n':num`] THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `1..n`; `1..n'`;
    `sum_module (1..s)
      (\j. quotient_module (ring_module r)
            (ideal_generated r {(d:num->A) j}))`;
    `sum_module (1..s')
      (\j. quotient_module (ring_module r)
            (ideal_generated r {(d':num->A) j}))`]
   MODULE_FREE_RANK_UNIQUE) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; CARD_NUMSEG_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC MODULE_SUM_MODULE THEN
      SIMP_TAC[MODULE_QUOTIENT_RING_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
      NO_TAC) THEN
  MATCH_MP_TAC MODULE_TORSION_SUM_MODULE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; MODULE_QUOTIENT_RING_MODULE;
               RING_IDEAL_IDEAL_GENERATED; MODULE_TORSION_QUOTIENT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Supplements.                                                              *)
(* ------------------------------------------------------------------------- *)

let PID_INDEPENDENT_CARD_LE_SPAN = prove
 (`!r G (e:A->B->B) b c.
        PID r /\ module r (G,e) /\ FINITE c /\ module_independent r (G,e) c /\
        module_independent r (G,e) b /\ b SUBSET module_span r (G,e) c
        ==> FINITE b /\ CARD b <= CARD c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 r:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PID_IMP_INTEGRAL_DOMAIN; integral_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `s = module_span r (G,e:A->B->B) b` THEN
  SUBGOAL_THEN `submodule r (G,e:A->B->B) s /\ s SUBSET module_span r (G,e) c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G /\ b SUBSET s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      EXPAND_TAC "s" THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `c:B->bool`]
    PID_SUBMODULE_SPAN_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (s:B->bool)`;
                 `e:A->B->B`; `d:B->bool`; `b:B->bool`]
    MODULE_BASIS_FINITE_CARD) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; module_basis;
               MODULE_INDEPENDENT_SUBGROUP_GENERATED;
               MODULE_SPAN_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_ARITH_TAC);;

let FINITELY_GENERATED_TORSION_QUOTIENT_ANNIHILATOR = prove
 (`!r G (e:A->B->B) n.
        integral_domain r /\ module r (G,e) /\
        finitely_generated_module r (G,e) /\ submodule r (G,e) n /\
        (!x. x IN group_carrier G
             ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\ e a x IN n)
        ==> ?a. a IN ring_carrier r /\ ~(a = ring_0 r) /\
                !x. x IN group_carrier G ==> e a x IN n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(n:B->bool) subgroup_of G /\ n normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
      ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`;
    `FST(quotient_module (G:B group,e:A->B->B) n)`;
    `SND(quotient_module (G:B group,e:A->B->B) n)`]
    FINITELY_GENERATED_TORSION_MODULE_ANNIHILATOR) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC FINITELY_GENERATED_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[quotient_module; module_torsion; FST] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID; QUOTIENT_GROUP] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:B->bool. x IN s ==> P x) ==> {x | x IN s /\ P x} = s`) THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
        QUOTIENT_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]];
    REWRITE_TAC[quotient_module; FST; SND] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID; QUOTIENT_GROUP] THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
      QUOTIENT_MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP]]);;
