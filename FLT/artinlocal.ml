(* ========================================================================= *)
(* Artinian local algebras over a local base: the category C_Lambda of       *)
(* formal deformation theory,                                                *)
(* after Schlessinger, "Functors of Artin rings", Trans. AMS 130 (1968),     *)
(* 208-222, section 1. The base is a residue map pl: l -> k, a ring          *)
(* epimorphism whose kernel is the set of nonunits, so l is local with       *)
(* residue field k (residue_map; the classical case of Schlessinger and      *)
(* Stacks 06GC, where l is complete Noetherian, is not yet needed). An       *)
(* object of C_Lambda is a triple (a,h,p): a is Artinian, p: a -> k is a     *)
(* residue map, and h: l -> a is a ring homomorphism with p o h = pl         *)
(* (artinian_local_algebra).                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 42 theorems of this file are kept.  *)

needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;

(* ------------------------------------------------------------------------- *)
(* Residue maps. residue_map (r,k) p says that p: r -> k is onto and that    *)
(* its kernel is the set of nonunits of r. Then r is local                   *)
(* (RESIDUE_MAP_IMP_LOCAL_RING), the kernel is its maximal ideal             *)
(* (RESIDUE_MAP_MAXIMAL_IDEAL), k is a field (RESIDUE_MAP_FIELD), and x is a *)
(* unit iff p x is nonzero (RESIDUE_MAP_UNIT; RESIDUE_MAP_EQ_FIELD is the    *)
(* converse criterion used for constructions). A field is Artinian           *)
(* (FIELD_IMP_ARTINIAN_RING) and is its own residue field                    *)
(* (RESIDUE_MAP_FIELD_ID). A residue map passes to an epimorphic image       *)
(* through which it factors (RESIDUE_MAP_EPIMORPHIC_IMAGE).                  *)
(* ------------------------------------------------------------------------- *)

let residue_map = new_definition
 `residue_map (r:A ring,k:K ring) (p:A->K) <=>
        ring_epimorphism(r,k) p /\
        ring_kernel (r,k) p = {x | x IN ring_carrier r /\ ~ring_unit r x}`;;

let RESIDUE_MAP_IMP_LOCAL_RING = prove
 (`!r k (p:A->K). residue_map (r,k) p ==> local_ring r`,
  REWRITE_TAC[residue_map; ring_epimorphism; LOCAL_RING_IDEAL_NONUNITS] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC[]);;

let RESIDUE_MAP_UNIT = prove
 (`!r k (p:A->K) x.
        residue_map (r,k) p /\ x IN ring_carrier r
        ==> (ring_unit r x <=> ~(p x = ring_0 k))`,
  REWRITE_TAC[residue_map; ring_kernel; EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let RESIDUE_MAP_MAXIMAL_IDEAL = prove
 (`!r k (p:A->K).
        residue_map (r,k) p ==> maximal_ideal r (ring_kernel (r,k) p)`,
  MESON_TAC[residue_map; RESIDUE_MAP_IMP_LOCAL_RING;
            LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]);;

let RESIDUE_MAP_FIELD = prove
 (`!r k (p:A->K). residue_map (r,k) p ==> field k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier r
          ==> (ring_unit r x <=> ~((p:A->K) x = ring_0 (k:K ring)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RESIDUE_MAP_UNIT]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[residue_map; ring_epimorphism] o
    check (fun th -> concl th = `residue_map (r:A ring,k:K ring) p`)) THEN
  REWRITE_TAC[field] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_SIMP_TAC[RING_1; RING_UNIT_1] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]);
    X_GEN_TAC `y:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?x:A. x IN ring_carrier r /\ (p:A->K) x = (y:K)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (p:A->K) (ring_carrier r) = ring_carrier k` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `y:K`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `y:K`)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(p:A->K) z` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                   MATCH_MP RING_HOMOMORPHISM_1 th])]);;

let RESIDUE_MAP_EQ_FIELD = prove
 (`!r k (p:A->K).
        residue_map (r,k) p <=>
        ring_epimorphism(r,k) p /\ field k /\
        !x. x IN ring_carrier r /\ ~(p x = ring_0 k) ==> ring_unit r x`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [MESON_TAC[RESIDUE_MAP_FIELD; RESIDUE_MAP_UNIT; residue_map];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[residue_map; ring_kernel; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `p:A->K`; `x:A`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_UNIT_0] THEN
    ASM_MESON_TAC[ring_epimorphism; FIELD_IMP_NONTRIVIAL_RING];
    ASM_MESON_TAC[]]);;

let RESIDUE_MAP_EPIMORPHIC_IMAGE = prove
 (`!r r' (k:K ring) (p:A->K) (p':B->K) (f:A->B).
        residue_map (r,k) p /\ ring_epimorphism(r,r') f /\
        (!x. x IN ring_carrier r ==> p'(f x) = p x)
        ==> residue_map (r',k) p'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RESIDUE_MAP_EQ_FIELD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier r' ==> ?x. x IN ring_carrier r /\ (f:A->B) x = y`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_epimorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,r') (f:A->B) /\ ring_homomorphism(r,k) (p:A->K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `k:K ring`; `f:A->B`; `p:A->K`]
      RING_HOMOMORPHISM_EPIMORPHISM_FACTOR) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[ring_kernel; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(f:A->B)(ring_0 r) = ring_0 r' /\ (p:A->K)(ring_0 r) = ring_0 k`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      ASM_SMT_TAC[RING_0];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:B->K` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC RING_EPIMORPHISM_EQ THEN EXISTS_TAC `h:B->K` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE_REV THEN
    MAP_EVERY EXISTS_TAC [`f:A->B`; `r:A ring`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_EPIMORPHISM_EQ THEN EXISTS_TAC `p:A->K` THEN
    ASM_SIMP_TAC[o_THM];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?x:A. x IN ring_carrier r /\ (f:A->B) x = y`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The category C_Lambda (Schlessinger p. 208; Stacks 06GC, classical case). *)
(* Stacks fixes an isomorphism A/m_A = k; since pl is onto it is unique, and *)
(* p records it, which gives reduction maps for lifts directly. The kernel   *)
(* of p is the nilradical (ARTINIAN_LOCAL_ALGEBRA_KERNEL), hence nilpotent   *)
(* (ARTINIAN_LOCAL_ALGEBRA_NILPOTENT), and every element of a is h x plus an *)
(* element of the kernel (ARTINIAN_LOCAL_ALGEBRA_DECOMPOSE). So every        *)
(* l-algebra homomorphism between objects commutes with the residue maps     *)
(* (ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISM_RESIDUE): the morphisms of C_Lambda, *)
(* which Schlessinger takes to be the local l-algebra homomorphisms, are the *)
(* ring homomorphisms f with f o h = h'. The residue field is an object      *)
(* (ARTINIAN_LOCAL_ALGEBRA_RESIDUE_FIELD), and so is a/j for an ideal j      *)
(* inside the kernel of p (ARTINIAN_LOCAL_ALGEBRA_QUOTIENT).                 *)
(* ------------------------------------------------------------------------- *)

let artinian_local_algebra = new_definition
 `artinian_local_algebra (l:L ring,k:K ring,pl:L->K)
                         (a:A ring,h:L->A,p:A->K) <=>
        residue_map (l,k) pl /\ residue_map (a,k) p /\ artinian_ring a /\
        ring_homomorphism(l,a) h /\
        !x. x IN ring_carrier l ==> p(h x) = pl x`;;

let ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS = prove
 (`!l k (pl:L->K) (a:A ring) h p.
        artinian_local_algebra (l,k,pl) (a,h,p)
        ==> ring_homomorphism(l,k) pl /\ ring_homomorphism(a,k) p /\
            ring_homomorphism(l,a) h`,
  SIMP_TAC[artinian_local_algebra; residue_map; ring_epimorphism]);;

let ARTINIAN_LOCAL_ALGEBRA_RESIDUE = prove
 (`!l k (pl:L->K) (a:A ring) h p x.
        artinian_local_algebra (l,k,pl) (a,h,p) /\ x IN ring_carrier l
        ==> p(h x) = pl x`,
  SIMP_TAC[artinian_local_algebra]);;

let ARTINIAN_LOCAL_ALGEBRA_KERNEL = prove
 (`!l k (pl:L->K) (a:A ring) h p.
        artinian_local_algebra (l,k,pl) (a,h,p)
        ==> ring_kernel (a,k) p = radical a {ring_0 a}`,
  REWRITE_TAC[artinian_local_algebra] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `local_ring (a:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RESIDUE_MAP_IMP_LOCAL_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ARTINIAN_RING_JACOBSON_RADICAL;
               JACOBSON_RADICAL_LOCAL_RING] THEN
  ASM_SMT_TAC[residue_map]);;

let ARTINIAN_LOCAL_ALGEBRA_DECOMPOSE = prove
 (`!l k (pl:L->K) (a:A ring) h p y.
        artinian_local_algebra (l,k,pl) (a,h,p) /\ y IN ring_carrier a
        ==> ?x. x IN ring_carrier l /\
                ring_sub a y (h x) IN ring_kernel (a,k) p`,
  REWRITE_TAC[artinian_local_algebra; residue_map; ring_epimorphism] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?x:L. x IN ring_carrier l /\ pl x = (p:A->K) y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (pl:L->K) (ring_carrier l) = ring_carrier k` THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(p:A->K) y`) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  EXISTS_TAC `x:L` THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`; `y:A`; `(h:L->A) x`]
    IN_RING_KERNEL_SUB) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISM_RESIDUE = prove
 (`!l k (pl:L->K) (a:A ring) ha pa (b:B ring) hb pb f.
        artinian_local_algebra (l,k,pl) (a,ha,pa) /\
        artinian_local_algebra (l,k,pl) (b,hb,pb) /\
        ring_homomorphism(a,b) f /\
        (!x. x IN ring_carrier l ==> f(ha x) = hb x)
        ==> !y. y IN ring_carrier a ==> pb(f y) = pa y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `a:A ring`; `ha:L->A`;
                 `pa:A->K`; `y:A`] ARTINIAN_LOCAL_ALGEBRA_DECOMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:L` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `a:A ring`; `ha:L->A`;
                 `pa:A->K`] ARTINIAN_LOCAL_ALGEBRA_KERNEL) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `b:B ring`; `hb:L->B`;
                 `pb:B->K`] ARTINIAN_LOCAL_ALGEBRA_KERNEL) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `a:A ring`; `ha:L->A`;
                 `pa:A->K`] ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `b:B ring`; `hb:L->B`;
                 `pb:B->K`] ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(ha:L->A) x IN ring_carrier a /\ (hb:L->B) x IN ring_carrier b /\
    (f:A->B) y IN ring_carrier b`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub b ((f:A->B) y) ((hb:L->B) x) IN ring_kernel (b,k) (pb:B->K)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[RADICAL_0; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `ring_sub b ((f:A->B) y) ((hb:L->B) x) = f(ring_sub a y ((ha:L->A) x))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_NILPOTENT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `a:A ring` THEN
      UNDISCH_TAC
       `ring_sub a y ((ha:L->A) x) IN ring_kernel (a,k) (pa:A->K)` THEN
      ASM_REWRITE_TAC[RADICAL_0; IN_ELIM_THM]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `pa:A->K`; `y:A`;
                 `(ha:L->A) x`] IN_RING_KERNEL_SUB) THEN
  MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`; `(f:A->B) y`;
                 `(hb:L->B) x`] IN_RING_KERNEL_SUB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_MESON_TAC[ARTINIAN_LOCAL_ALGEBRA_RESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* Lengths over the base (Stacks 06GG, finiteness in the classical case). A  *)
(* module of finite length over an object a of C_Lambda has finite length    *)
(* over l through h (ARTINIAN_LOCAL_ALGEBRA_FINITE_LENGTH). The proof        *)
(* filters M by the submodules m^i M, which reach 0 since m is nilpotent,    *)
(* with c m^i M inside m^(i+1) M (MODULE_IDEAL_PRODUCT_SMUL_IDEAL_PROD).     *)
(* Each layer is killed by m, so its l-submodules are a-submodules           *)
(* (ARTINIAN_LOCAL_ALGEBRA_SUBMODULE_BASE) and its l-chains are a-chains     *)
(* (FINITE_LENGTH_MODULE_RESTRICT_SCALARS). Conversely restricting scalars   *)
(* only adds submodules (FINITE_LENGTH_MODULE_FROM_RESTRICT_SCALARS), and a  *)
(* trivial module has finite length (FINITE_LENGTH_MODULE_TRIVIAL_GROUP).    *)
(* ------------------------------------------------------------------------- *)

let FINITE_LENGTH_MODULE_FROM_RESTRICT_SCALARS = prove
 (`!l a (h:L->A) G (e:A->B->B).
        ring_homomorphism(l,a) h /\
        finite_length_module l (G,\c. e(h c))
        ==> finite_length_module a (G,e)`,
  REWRITE_TAC[finite_length_module; submodule_chain] THEN
  MESON_TAC[SUBMODULE_RESTRICT_SCALARS]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness (for the flat condition). Over a local ring whose residue      *)
(* field k is finite, a module of finite length is finite                    *)
(* (FINITE_LENGTH_MODULE_FINITE): a minimal infinite submodule s0 (by the    *)
(* descending chain condition) has a maximal proper submodule t (by the      *)
(* ascending one), finite by minimality; for x in s0 but not in t, the span  *)
(* of x and t is s0, and every nonunit maps x into t (else x would lie in t, *)
(* since 1 - y z is a unit), so s0 is a union of |k| translates of t. So an  *)
(* object of C_Lambda with finite residue field is finite                    *)
(* (ARTINIAN_LOCAL_ALGEBRA_FINITE).                                          *)
(* ------------------------------------------------------------------------- *)

let FINITE_LENGTH_MODULE_FINITE = prove
 (`!(a:A ring) (k:K ring) p G (e:A->B->B).
        residue_map (a,k) p /\ FINITE(ring_carrier k) /\
        module a (G,e) /\ finite_length_module a (G,e)
        ==> FINITE(group_carrier G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `(G:B group,(e:A->B->B))`]
    FINITE_LENGTH_IMP_NOETHERIAN_ARTINIAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_IMP_LOCAL_RING) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_ELIM_THM] o SPEC
   `{s | submodule (a:A ring) (G:B group,e:A->B->B) s /\ INFINITE s}` o
    GEN_REWRITE_RULE I [ARTINIAN_MODULE_EQ_MINIMAL]) THEN
  ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `group_carrier(G:B group)` THEN
    ASM_SIMP_TAC[SUBMODULE_CARRIER; INFINITE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:B->bool`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(s0:B->bool) SUBSET group_carrier G /\ group_id G IN s0`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    SIMP_TAC[subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `(G:B group,(e:A->B->B))`]
    NOETHERIAN_MODULE_EQ_MAXIMAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[IN_ELIM_THM] o SPEC
   `{t | submodule (a:A ring) (G:B group,e:A->B->B) t /\ t PSUBSET s0}`) THEN
  ANTS_TAC THENL
   [SIMP_TAC[] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `{group_id(G:B group)}` THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    ASM_REWRITE_TAC[PSUBSET; SING_SUBSET] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INFINITE; FINITE_SING]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:B->bool`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `FINITE(t:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:B->bool` o check (fun th ->
      can (find_term ((=) `INFINITE:(B->bool)->bool`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[INFINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?x:B. x IN s0 /\ ~(x IN t)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `module_span (a:A ring) (G:B group,e:A->B->B) (t:B->bool) = t`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:B. w IN s0 /\ ~(w IN t) ==> module_span (a:A ring) (G:B group,e:A->B->B)
    (w INSERT t) = s0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `module_span (a:A ring) (G:B group,e:A->B->B)
                  ((w:B) INSERT t) SUBSET s0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:B) INSERT t SUBSET module_span (a:A ring)
                  (G:B group,e:A->B->B) (w INSERT t)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
                  `module_span (a:A ring) (G:B group,e:A->B->B)
                   ((w:B) INSERT t)` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `t:B->bool`)) (concl th) &&
        can (find_term (fun u -> is_const u &&
          fst(dest_const u) = "PSUBSET")) (concl th))) THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w y:B. w IN s0 /\ ~(w IN t) /\ y IN s0
            ==> ?c z. c IN ring_carrier (a:A ring) /\ z IN t /\
                      y = group_mul G ((e:A->B->B) c w) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `module_span (a:A ring) (G:B group,e:A->B->B)`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`;
                   `w:B`] MODULE_SPAN_INSERT) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B` o MATCH_MP
     (SET_RULE `s = t ==> !x:B. x IN t ==> x IN s`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier a ==> (e:A->B->B) c x IN s0`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier a /\ ~ring_unit a y ==> (e:A->B->B) y x IN t`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(e:A->B->B) y x`; `x:B`] o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `group_mul (G:B group)`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
    ABBREV_TAC
     `u = ring_add a (ring_1 a) (ring_neg a (ring_mul a c y)):A` THEN
    SUBGOAL_THEN `ring_unit a (u:A)` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_UNIT_NEG_EQ; RING_UNIT_MUL_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier a` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_ADD; RING_1; RING_NEG; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A->B->B) u x = z` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th;
        MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_MUL_SMUL th;
        MATCH_MP MODULE_1_SMUL th; RING_1; RING_NEG; RING_MUL]) THEN
      SUBGOAL_THEN `(z:B) IN group_carrier G /\
                    (e:A->B->B) c (e y x) IN group_carrier G`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th]);
        ALL_TAC] THEN
      FIRST_X_ASSUM(fun th ->
        if concl th = `(x:B) = group_mul G ((e:A->B->B) c (e y x)) z`
        then GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th] else NO_TAC) THEN
      TRANS_TAC EQ_TRANS
       `group_mul G (group_mul G z ((e:A->B->B) c (e y x)))
                    (group_inv G (e c (e y x)))` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SMT_TAC[abelian_group];
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV;
                     GROUP_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) = (e:A->B->B) (ring_inv a u) z` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP MODULE_MUL_SMUL th);
        RING_INV; RING_MUL_LINV; MATCH_MP MODULE_1_SMUL th]);
      ALL_TAC] THEN
    UNDISCH_TAC `~((x:B) IN t)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[submodule; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ASSUME `residue_map (a:A ring,k:K ring) (p:A->K)`) THEN
  REWRITE_TAC[residue_map; ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?cs. !s. s IN ring_carrier k
             ==> cs s IN ring_carrier a /\ (p:A->K) (cs s) = s`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      can (find_term ((=) `IMAGE (p:A->K)`)) (concl th)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `INFINITE(s0:B->bool)` THEN REWRITE_TAC[INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\s. IMAGE (\z. group_mul G ((e:A->B->B) (cs s) x) z) t)
                  (ring_carrier (k:K ring)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `group_mul (G:B group)`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(p:A->K) c IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `(p:A->K) c` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c' = (cs:K->A) (p(c:A))` THEN
  SUBGOAL_THEN `(c':A) IN ring_carrier a /\ (p:A->K) c' = p c`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `group_mul G ((e:A->B->B) (ring_sub a c c') x) z` THEN
  SUBGOAL_THEN `(e:A->B->B) (ring_sub a c c') x IN t` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_unit (a:A ring)`)) (concl th) &&
      can (find_term ((=) `t:B->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_SUB; RESIDUE_MAP_UNIT] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:B) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`a:A ring`; `G:B group`; `e:A->B->B`; `t:B->bool`]
      SUBMODULE_IMP_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    concl th = `(y:B) = group_mul G ((e:A->B->B) c x) z`)) THEN
  SUBGOAL_THEN
   `(e:A->B->B) c x =
    group_mul G (e c' x) (e (ring_sub a c c') x)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_add a c' (ring_sub a c c')) x` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[RING_RULE `ring_add r y (ring_sub r x y) = x:A`];
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_ADD_SMUL th;
        RING_SUB])];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th; RING_SUB;
    GROUP_MUL_ASSOC]));;

let ARTINIAN_LOCAL_ALGEBRA_FINITE = prove
 (`!l k (pl:L->K) (a:A ring) h p.
        artinian_local_algebra (l,k,pl) (a,h,p) /\ FINITE(ring_carrier k)
        ==> FINITE(ring_carrier a)`,
  REWRITE_TAC[artinian_local_algebra] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`;
                 `ring_additive_group(a:A ring)`; `ring_mul(a:A ring)`]
    FINITE_LENGTH_MODULE_FINITE) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[GSYM ARTINIAN_RING_EQ_FINITE_LENGTH] THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Fibre products (Schlessinger p. 209; Stacks 06GH). fibre_product_ring     *)
(* (a1,a2) (f1,f2) is the subring {(x,y) | f1 x = f2 y} of prod_ring a1 a2   *)
(* (ringtheory's SUBRING_OF_PROD_RING_EQUALIZER, FIBRE_PRODUCT_RING). The    *)
(* projections are ring homomorphisms                                        *)
(* (RING_HOMOMORPHISM_FIBRE_PRODUCT_PROJECTIONS), and maps into it are pairs *)
(* of maps that agree in the base (RING_HOMOMORPHISM_INTO_FIBRE_PRODUCT). If *)
(* f1: a1 -> a and f2: a2 -> a are morphisms of C_Lambda and f2 is onto, the *)
(* fibre product is an object, with structure map x |-> (h1 x,h2 x) and      *)
(* residue map p1 o FST (ARTINIAN_LOCAL_ALGEBRA_FIBRE_PRODUCT, Stacks 06GH   *)
(* (1)). It is Artinian since it has finite length over l: FST maps it onto  *)
(* a1 with kernel ker f2, and both have finite length over l by Stacks 06GG  *)
(* (FIBRE_PRODUCT_RING_FINITE_LENGTH_BASE).                                  *)
(*                                                                           *)
(* Small extensions (Schlessinger Definition 1.2; Stacks 06GD):              *)
(* small_extension (b,a) f says that f is onto and that its kernel is a      *)
(* nonzero principal ideal killed by the maximal ideal (the nonunits) of b.  *)
(* ------------------------------------------------------------------------- *)

let fibre_product_ring = new_definition
 `fibre_product_ring (r1:A ring,r2:B ring) (f1:A->C,f2:B->C) =
        subring_generated (prod_ring r1 r2)
         {(x,y) | x IN ring_carrier r1 /\ y IN ring_carrier r2 /\
                  f1 x = f2 y}`;;

let FIBRE_PRODUCT_RING = prove
 (`!r1 r2 r (f1:A->C) (f2:B->C).
        ring_homomorphism(r1,r) f1 /\ ring_homomorphism(r2,r) f2
        ==> ring_carrier(fibre_product_ring (r1,r2) (f1,f2)) =
              {(x,y) | x IN ring_carrier r1 /\ y IN ring_carrier r2 /\
                       f1 x = f2 y} /\
            ring_0(fibre_product_ring (r1,r2) (f1,f2)) =
              (ring_0 r1,ring_0 r2) /\
            ring_1(fibre_product_ring (r1,r2) (f1,f2)) =
              (ring_1 r1,ring_1 r2) /\
            (!x y. ring_neg(fibre_product_ring (r1,r2) (f1,f2)) (x,y) =
                   (ring_neg r1 x,ring_neg r2 y)) /\
            (!x y x' y'.
                ring_add(fibre_product_ring (r1,r2) (f1,f2)) (x,y) (x',y') =
                (ring_add r1 x x',ring_add r2 y y')) /\
            (!x y x' y'.
                ring_mul(fibre_product_ring (r1,r2) (f1,f2)) (x,y) (x',y') =
                (ring_mul r1 x x',ring_mul r2 y y'))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBRING_OF_PROD_RING_EQUALIZER) THEN
  ASM_SIMP_TAC[fibre_product_ring; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED; PROD_RING]);;

let RING_HOMOMORPHISM_FIBRE_PRODUCT_PROJECTIONS = prove
 (`!r1 r2 (f1:A->C) (f2:B->C).
        ring_homomorphism(fibre_product_ring (r1,r2) (f1,f2),r1) FST /\
        ring_homomorphism(fibre_product_ring (r1,r2) (f1,f2),r2) SND`,
  REWRITE_TAC[fibre_product_ring] THEN
  MESON_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; RING_HOMOMORPHISM_FST;
            RING_HOMOMORPHISM_SND]);;

(* ------------------------------------------------------------------------- *)
(* Dual numbers and tangent spaces. A trivial extension s * M of an Artinian *)
(* ring by a module of finite length is Artinian                             *)
(* (TRIVIAL_EXTENSION_ARTINIAN), through the exact sequence M -> s * M -> s. *)
(* The dual numbers k[eps] are dual_numbers_ring k = trivial_extension_ring  *)
(* k (ring_module k) (DUAL_NUMBERS_RING gives the operations), an object of  *)
(* C_Lambda with structure map x |-> (pl x,0) and residue map FST            *)
(* (ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS). For a local l-algebra r with       *)
(* residue map p, the l-algebra maps r -> k[eps] lifting p are exactly x |-> *)
(* (p x,D x) for the l-derivations D: r -> k, with k an r-module through p   *)
(* (DUAL_NUMBERS_HOMOMORPHISM_DERIVATION): the tangent space Hom(r,k[eps])   *)
(* is Der_l(r,k).                                                            *)
(* ------------------------------------------------------------------------- *)

let dual_numbers_ring = new_definition
 `dual_numbers_ring (k:K ring) = trivial_extension_ring k (ring_module k)`;;

let TRIVIAL_EXTENSION_ARTINIAN = prove
 (`!s (M:C group#(B->C->C)).
        artinian_ring s /\ module s M /\ finite_length_module s M
        ==> artinian_ring(trivial_extension_ring s M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`s:B ring`; `G:C group`; `e:B->C->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  MP_TAC(ISPECL [`s:B ring`; `(G,e):C group#(B->C->C)`]
    RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION) THEN
  MP_TAC(ISPECL [`s:B ring`; `(G,e):C group#(B->C->C)`]
    TRIVIAL_EXTENSION_RING) THEN
  ASM_REWRITE_TAC[FST; SND] THEN
  ABBREV_TAC `t = trivial_extension_ring s (G:C group,e:B->C->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (STRIP_ASSUME_TAC o
     REWRITE_RULE[FUN_EQ_THM; FORALL_PAIR_THM; FST; SND])))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[ARTINIAN_RING_EQ_FINITE_LENGTH; ring_module] THEN
  MP_TAC(ISPECL [`s:B ring`; `t:(B#C) ring`;
                 `\x:B. x,group_id (G:C group)`;
                 `ring_additive_group (t:(B#C) ring)`;
                 `ring_mul (t:(B#C) ring)`]
    FINITE_LENGTH_MODULE_FROM_RESTRICT_SCALARS) THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,ring_additive_group (t:(B#C) ring))
      (\m:C. (ring_0 s:B),m) /\
    group_homomorphism (ring_additive_group (t:(B#C) ring),
                        ring_additive_group (s:B ring)) FST`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
                FORALL_IN_IMAGE; FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[IN_CROSS; FST; SND] THEN
    SIMP_TAC[RING_0; RING_NEG_0; RING_ADD_LZERO; RING_NEG; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism s
     ((G,e),(ring_additive_group (t:(B#C) ring),
             \c. ring_mul t (c,group_id (G:C group))))
     (\m:C. (ring_0 s:B),m) /\
    module_homomorphism s
     ((ring_additive_group (t:(B#C) ring),
       \c. ring_mul t (c,group_id (G:C group))),
      (ring_additive_group (s:B ring),ring_mul s))
     FST`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[module_homomorphism; RING_ADDITIVE_GROUP;
                FORALL_PAIR_THM] THEN
    ASM_REWRITE_TAC[IN_CROSS; FST; SND; PAIR_EQ] THEN
    SIMP_TAC[RING_MUL_RZERO] THEN REPEAT STRIP_TAC THEN
    MODULE_ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID; RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `(G,e):C group#(B->C->C)`;
    `(ring_additive_group (t:(B#C) ring),
      \c. ring_mul t (c,group_id (G:C group)))`;
    `(ring_additive_group (s:B ring),ring_mul s)`;
    `\m:C. (ring_0 s:B),m`; `FST:B#C->B`]
   MODULE_LENGTH_SHORT_EXACT_SEQUENCE) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[GSYM ring_module; GSYM ARTINIAN_RING_EQ_FINITE_LENGTH]]
  THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`s:B ring`; `t:(B#C) ring`;
                   `\x:B. x,group_id (G:C group)`;
                   `ring_additive_group (t:(B#C) ring)`;
                   `ring_mul (t:(B#C) ring)`] MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[short_exact_module_sequence; module_exactness;
                  module_monomorphism; module_epimorphism;
                  group_monomorphism; group_epimorphism] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[PAIR_EQ];
    REWRITE_TAC[group_image; group_kernel; RING_ADDITIVE_GROUP;
                EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[PAIR_EQ; IN_CROSS; FST] THEN
    MESON_TAC[RING_0];
    REWRITE_TAC[RING_ADDITIVE_GROUP; EXTENSION; IN_IMAGE;
                EXISTS_PAIR_THM] THEN
    ASM_REWRITE_TAC[FST; IN_CROSS] THEN
    MESON_TAC[GROUP_ID]]);;

let DUAL_NUMBERS_RING = prove
 (`!k:K ring.
        ring_carrier(dual_numbers_ring k) =
        ring_carrier k CROSS ring_carrier k /\
        ring_0(dual_numbers_ring k) = (ring_0 k,ring_0 k) /\
        ring_1(dual_numbers_ring k) = (ring_1 k,ring_0 k) /\
        (!x y x' y'. ring_add(dual_numbers_ring k) (x,y) (x',y') =
                     (ring_add k x x',ring_add k y y')) /\
        (!x y x' y'. ring_mul(dual_numbers_ring k) (x,y) (x',y') =
                     (ring_mul k x x',
                      ring_add k (ring_mul k x y') (ring_mul k x' y)))`,
  REWRITE_TAC[dual_numbers_ring; TRIVIAL_EXTENSION_RING_MODULE]);;

let ARTINIAN_LOCAL_ALGEBRA_DUAL_NUMBERS = prove
 (`!l k (pl:L->K).
        residue_map (l,k) pl
        ==> artinian_local_algebra (l,k,pl)
              (dual_numbers_ring k,(\x. pl x,ring_0 k),FST)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[residue_map; ring_epimorphism] o
    check (fun th -> concl th = `residue_map (l:L ring,k:K ring) pl`)) THEN
  REWRITE_TAC[artinian_local_algebra] THEN ASM_REWRITE_TAC[FST] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RESIDUE_MAP_EQ_FIELD; ring_epimorphism] THEN
    ASM_REWRITE_TAC[dual_numbers_ring] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST THEN
      REWRITE_TAC[MODULE_RING_MODULE];
      REWRITE_TAC[TRIVIAL_EXTENSION_RING_MODULE] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM; FST; IN_CROSS] THEN
      MESON_TAC[RING_0];
      REWRITE_TAC[FORALL_PAIR_THM; TRIVIAL_EXTENSION_RING_MODULE; IN_CROSS;
                  FST] THEN
      MAP_EVERY X_GEN_TAC [`x:K`; `y:K`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `ring_module (k:K ring)`; `x:K`; `y:K`]
        RING_UNIT_TRIVIAL_EXTENSION) THEN
      REWRITE_TAC[MODULE_RING_MODULE] THEN
      REWRITE_TAC[ring_module; FST; RING_ADDITIVE_GROUP] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    REWRITE_TAC[dual_numbers_ring] THEN
    MATCH_MP_TAC TRIVIAL_EXTENSION_ARTINIAN THEN
    ASM_SIMP_TAC[FIELD_IMP_ARTINIAN_RING; MODULE_RING_MODULE;
                 GSYM ARTINIAN_RING_EQ_FINITE_LENGTH];
    REWRITE_TAC[dual_numbers_ring] THEN
    MP_TAC(ISPECL [`l:L ring`; `l:L ring`; `k:K ring`; `I:L->L`; `pl:L->K`;
                   `ring_module (k:K ring)`; `\x:L. ring_0 (k:K ring)`]
      RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[derivation; ring_module; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[RING_0; RING_ADD_RZERO] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(pl:L->K) x IN ring_carrier k /\ pl y IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_ADD_RZERO]]]);;

let DUAL_NUMBERS_HOMOMORPHISM_DERIVATION = prove
 (`!l k (pl:L->K) (r:B ring) h p (g:B->K#K).
        ring_homomorphism(l,r) h /\ ring_homomorphism(r,k) p /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x)
        ==> (ring_homomorphism(r,dual_numbers_ring k) g /\
             (!x. x IN ring_carrier r ==> FST(g x) = p x) /\
             (!x. x IN ring_carrier l ==> g(h x) = (pl x,ring_0 k)) <=>
             ?D. derivation (l,r) h
                   (ring_additive_group k,\a. ring_mul k (p a)) D /\
                 !x. x IN ring_carrier r ==> g x = (p x,D x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN EXISTS_TAC `SND o (g:B->K#K)` THEN CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      ASM_MESON_TAC[PAIR]] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      check (fun th -> concl th =
        `ring_homomorphism(r:B ring,dual_numbers_ring (k:K ring)) g`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[dual_numbers_ring;
                                TRIVIAL_EXTENSION_RING_MODULE]) THEN
    REWRITE_TAC[derivation; RING_ADDITIVE_GROUP; o_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
        can (find_term ((=) `ring_carrier (k:K ring) CROSS ring_carrier k`))
            (concl th))) THEN
      ASM_SIMP_TAC[IN_CROSS_FST_SND];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:L` THEN DISCH_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `D:B->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_homomorphism(r,dual_numbers_ring k) (\x:B. (p:B->K) x,(D:B->K) x)`
    ASSUME_TAC THENL
     [REWRITE_TAC[dual_numbers_ring] THEN
      MP_TAC(ISPECL [`l:L ring`; `r:B ring`; `k:K ring`; `h:L->B`; `p:B->K`;
                     `ring_module (k:K ring)`; `D:B->K`]
        RING_HOMOMORPHISM_INTO_TRIVIAL_EXTENSION) THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE; ring_module];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `\x:B. (p:B->K) x,(D:B->K) x` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `a:L` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:L->B) a IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[PAIR_EQ] THEN
      UNDISCH_TAC
       `derivation (l,r) (h:L->B)
          (ring_additive_group k,\a. ring_mul k ((p:B->K) a)) D` THEN
      ASM_SIMP_TAC[derivation; RING_ADDITIVE_GROUP]]]);;

(* ------------------------------------------------------------------------- *)
(* The cotangent form of the tangent space. A cotangent functional of        *)
(* (r,h,p) is a map q on the maximal ideal m = ring_kernel(r,k) p, with      *)
(* values in k, which is additive, has q(a x) = p(a) q(x) and vanishes on    *)
(* m^2 and on h(m_Lambda) r (cotangent_functional): a k-linear functional on *)
(* the relative cotangent space m/(m_Lambda r + m^2), which is t*_R in       *)
(* Schlessinger (1.0) and appears in Stacks 06GY. Restriction to m is a      *)
(* bijection from the derivations of r over l with values in k to the        *)
(* cotangent functionals (DERIVATIONS_COTANGENT, from                        *)
(* COTANGENT_FUNCTIONAL_RESTRICTION, DERIVATION_EQ_ON_KERNEL and             *)
(* COTANGENT_FUNCTIONAL_DERIVATION, which extends q by D(y) = q(y - h c) for *)
(* any c with pl(c) = p(y)). With DUAL_NUMBERS_HOMOMORPHISM_DERIVATION this  *)
(* is the cotangent form t_R = Hom_k(m_R/(m_Lambda R + m_R^2),k) of the      *)
(* tangent space (TANGENT_SPACE_COTANGENT), the identifications t_R =        *)
(* Der_Lambda(R,k) and t_R = Hom_Lambda(R,k[eps]) of Schlessinger (1.0) and  *)
(* (2.6); Gouvea's Park City lectures (Lecture 4, p. 282) state it as t_D =  *)
(* Hom_Lambda(R,k[eps]) = Hom_k(m_R/(m_R^2,m_Lambda),k). It uses that pl is  *)
(* onto k, the classical case; for a smaller residue field of Lambda the     *)
(* caution in Stacks 06GY applies.                                           *)
(* ------------------------------------------------------------------------- *)

let cotangent_functional = new_definition
 `cotangent_functional (l:L ring,k:K ring,pl:L->K) (r:A ring,h:L->A,p:A->K)
                       (q:A->K) <=>
        q IN EXTENSIONAL (ring_kernel(r,k) p) /\
        (!x. x IN ring_kernel(r,k) p ==> q x IN ring_carrier k) /\
        (!x y. x IN ring_kernel(r,k) p /\ y IN ring_kernel(r,k) p
               ==> q(ring_add r x y) = ring_add k (q x) (q y)) /\
        (!a x. a IN ring_carrier r /\ x IN ring_kernel(r,k) p
               ==> q(ring_mul r a x) = ring_mul k (p a) (q x)) /\
        (!x y. x IN ring_kernel(r,k) p /\ y IN ring_kernel(r,k) p
               ==> q(ring_mul r x y) = ring_0 k) /\
        (!c x. c IN ring_kernel(l,k) pl /\ x IN ring_carrier r
               ==> q(ring_mul r (h c) x) = ring_0 k)`;;

let COTANGENT_FUNCTIONAL_RESTRICTION = prove
 (`!l k (pl:L->K) (r:A ring) h p D.
        ring_homomorphism(l,k) pl /\ ring_homomorphism(r,k) p /\
        ring_homomorphism(l,r) h /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x) /\
        derivation (l,r) h (ring_additive_group k,\a. ring_mul k (p a)) D
        ==> cotangent_functional (l,k,pl) (r,h,p)
              (RESTRICTION (ring_kernel(r,k) p) D)`,
  REWRITE_TAC[cotangent_functional; derivation; RING_ADDITIVE_GROUP;
              RESTRICTION_IN_EXTENSIONAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
     REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
     check (fun th -> concl th = t)))
   [`ring_homomorphism(l:L ring,k:K ring) pl`;
    `ring_homomorphism(r:A ring,k:K ring) p`;
    `ring_homomorphism(l:L ring,r:A ring) h`] THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_ADD; RING_MUL; RING_0;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL_LZERO;
               RING_MUL_RZERO]);;

let DERIVATION_EQ_ON_KERNEL = prove
 (`!l k (pl:L->K) (r:A ring) h p D D'.
        ring_epimorphism(l,k) pl /\ ring_homomorphism(r,k) p /\
        ring_homomorphism(l,r) h /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x) /\
        derivation (l,r) h (ring_additive_group k,\a. ring_mul k (p a)) D /\
        derivation (l,r) h (ring_additive_group k,\a. ring_mul k (p a)) D' /\
        (!x. x IN ring_kernel(r,k) p ==> D x = D' x)
        ==> !y. y IN ring_carrier r ==> D y = D' y`,
  REWRITE_TAC[ring_epimorphism; derivation; RING_ADDITIVE_GROUP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?c:L. c IN ring_carrier l /\ pl c = (p:A->K) y`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:A ring`; `h:L->A`; `c:L`]
    RING_HOMOMORPHISM_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_sub r y ((h:L->A) c) IN ring_kernel(r,k) (p:A->K)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_RING_KERNEL_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `y = ring_add r (ring_sub r y ((h:L->A) c)) (h c)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(y:A) IN ring_carrier r`; `(h:L->A) c IN ring_carrier r`] THEN
    RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB]);;

let COTANGENT_FUNCTIONAL_DERIVATION = prove
 (`!l k (pl:L->K) (r:A ring) h p q.
        ring_epimorphism(l,k) pl /\ ring_homomorphism(r,k) p /\
        ring_homomorphism(l,r) h /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x) /\
        cotangent_functional (l,k,pl) (r,h,p) q
        ==> ?D. D IN EXTENSIONAL (ring_carrier r) /\
                derivation (l,r) h (ring_additive_group k,\a. ring_mul k (p a))
                           D /\
                RESTRICTION (ring_kernel(r,k) p) D = q`,
  REWRITE_TAC[ring_epimorphism; cotangent_functional] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier r
          ==> ?c:L. c IN ring_carrier l /\ pl c = (p:A->K) y`
  MP_TAC THENL
   [ASM_MESON_TAC[IN_IMAGE; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `s:A->L`) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
     REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] o
     check (fun th -> concl th = t)))
   [`ring_homomorphism(l:L ring,k:K ring) pl`;
    `ring_homomorphism(r:A ring,k:K ring) p`;
    `ring_homomorphism(l:L ring,r:A ring) h`] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l /\ (pl:L->K) c = ring_0 k
        ==> (h:L->A) c IN ring_kernel(r,k) (p:A->K) /\
            (q:A->K) (h c) = ring_0 k`
  (LABEL_TAC "F1") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:L`; `ring_1 r:A`] o check (fun th ->
      can (find_term ((=) `ring_kernel(l:L ring,k:K ring) pl`))
          (concl th))) THEN
    ASM_SIMP_TAC[ring_kernel; IN_ELIM_THM; RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y c. y IN ring_carrier r /\ c IN ring_carrier l /\ (pl:L->K) c = p y
          ==> ring_sub r y ((h:L->A) c) IN ring_kernel(r,k) (p:A->K)`
  (LABEL_TAC "F2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K ring`; `p:A->K`; `y:A`; `(h:L->A) c`]
      IN_RING_KERNEL_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_kernel(r,k) (p:A->K) <=>
        x IN ring_carrier r /\ p x = ring_0 k`
  (LABEL_TAC "M") THENL [REWRITE_TAC[ring_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y c. y IN ring_carrier r /\ c IN ring_carrier l /\ (pl:L->K) c = p y
          ==> (q:A->K) (ring_sub r y ((h:L->A) (s y))) =
              q(ring_sub r y (h c))`
  (LABEL_TAC "K") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub r y ((h:L->A) c) =
      ring_add r (ring_sub r y (h(s y))) (h(ring_sub l (s y) c))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism(l:L ring,r:A ring) h`)] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) y b =
        ring_add r (ring_sub r y a) (ring_sub r a b)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l ((s:A->L) y) c IN ring_carrier l /\
      (pl:L->K) (ring_sub l (s y) c) = ring_0 k`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN
      MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `(s:A->L) y`; `c:L`]
        IN_RING_KERNEL_SUB) THEN
      ASM_SIMP_TAC[ring_kernel; IN_ELIM_THM; RING_SUB];
      ALL_TAC] THEN
    REMOVE_THEN "F1" (MP_TAC o SPEC `ring_sub l ((s:A->L) y) c`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "F2" (MP_TAC o SPECL [`y:A`; `(s:A->L) y`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(GSYM RING_ADD_RZERO) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (ring_carrier r)
      (\y. (q:A->K) (ring_sub r y ((h:L->A) ((s:A->L) y))))` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`ring_kernel(r:A ring,k:K ring) p`; `q:A->K`; `x:A`]
        IN_EXTENSIONAL_UNDEFINED) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o SYM)]] THEN
    USE_THEN "M" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "K" (MP_TAC o SPECL [`x:A`; `ring_0 l:L`]) THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_RZERO]] THEN
  REWRITE_TAC[derivation; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[RESTRICTION; RING_ADD; RING_MUL] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier r
        ==> ring_sub r y ((h:L->A) ((s:A->L) y)) IN ring_carrier r /\
            (p:A->K) (ring_sub r y (h(s y))) = ring_0 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "M" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "F2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "K" (MP_TAC o SPECL
     [`ring_add r x y:A`; `ring_add l ((s:A->L) x) (s y)`]) THEN
    ASM_SIMP_TAC[RING_ADD] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r (ring_add r x y)
               (ring_add r ((h:L->A) ((s:A->L) x)) (h(s y))) =
      ring_add r (ring_sub r x (h(s x))) (ring_sub r y (h(s y)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) (ring_add r x y) (ring_add r a b) =
        ring_add r (ring_sub r x a) (ring_sub r y b)`) THEN
      ASM_SIMP_TAC[];
      USE_THEN "M" (fun th -> ASM_SIMP_TAC[th])];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    USE_THEN "K" (MP_TAC o SPECL
     [`ring_mul r x y:A`; `ring_mul l ((s:A->L) x) (s y)`]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r x y)
               (ring_mul r ((h:L->A) ((s:A->L) x)) (h(s y))) =
      ring_add r (ring_mul r (ring_sub r x (h(s x)))
                             (ring_sub r y (h(s y))))
                 (ring_add r (ring_mul r (h(s x)) (ring_sub r y (h(s y))))
                             (ring_mul r (h(s y)) (ring_sub r x (h(s x)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub (r:A ring) (ring_mul r x y) (ring_mul r a b) =
        ring_add r (ring_mul r (ring_sub r x a) (ring_sub r y b))
                   (ring_add r (ring_mul r a (ring_sub r y b))
                               (ring_mul r b (ring_sub r x a)))`) THEN
      ASM_SIMP_TAC[];
      USE_THEN "M" (fun th -> DEEP_ASM_SIMP_TAC[th; RING_MUL; RING_ADD;
                                  RING_SUB; RING_MUL_LZERO; RING_MUL_RZERO;
                                  RING_ADD_LZERO; RING_0])];
    X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    USE_THEN "K" (MP_TAC o SPECL [`(h:L->A) a`; `a:L`]) THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `ring_0 r:A = ring_mul r (ring_0 r) (ring_0 r)`
    SUBST1_TAC THENL [SIMP_TAC[RING_MUL_LZERO; RING_0]; ALL_TAC] THEN
    USE_THEN "M" (fun th -> DEEP_ASM_SIMP_TAC[th; RING_0; RING_MUL_LZERO])]);;

let DERIVATIONS_COTANGENT = prove
 (`!l k (pl:L->K) (r:A ring) h p.
        residue_map (l,k) pl /\ residue_map (r,k) p /\
        ring_homomorphism(l,r) h /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x)
        ==> BIJ (RESTRICTION (ring_kernel(r,k) p))
              {D | D IN EXTENSIONAL (ring_carrier r) /\
                   derivation (l,r) h
                     (ring_additive_group k,\a. ring_mul k (p a)) D}
              {q | cotangent_functional (l,k,pl) (r,h,p) q}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[residue_map] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_epimorphism] o
    check (fun th -> concl th = `ring_epimorphism(l:L ring,k:K ring) pl`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_epimorphism] o
    check (fun th -> concl th = `ring_epimorphism(r:A ring,k:K ring) p`)) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q) /\ p /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COTANGENT_FUNCTIONAL_RESTRICTION THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`D:A->K`; `D':A->K`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier r:A->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `r:A ring`; `h:L->A`;
                   `p:A->K`; `D:A->K`; `D':A->K`] DERIVATION_EQ_ON_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `x:A` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[RESTRICTION];
    X_GEN_TAC `q:A->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `r:A ring`; `h:L->A`;
                   `p:A->K`; `q:A->K`] COTANGENT_FUNCTIONAL_DERIVATION) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let TANGENT_SPACE_COTANGENT = prove
 (`!l k (pl:L->K) (r:A ring) h p.
        residue_map (l,k) pl /\ residue_map (r,k) p /\
        ring_homomorphism(l,r) h /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x)
        ==> BIJ (\g. RESTRICTION (ring_kernel(r,k) p) (SND o g))
              {g | g IN EXTENSIONAL (ring_carrier r) /\
                   ring_homomorphism(r,dual_numbers_ring k) g /\
                   (!x. x IN ring_carrier r ==> FST(g x) = p x) /\
                   (!x. x IN ring_carrier l ==> g(h x) = (pl x,ring_0 k))}
              {q | cotangent_functional (l,k,pl) (r,h,p) q}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `r:A ring`; `h:L->A`;
                 `p:A->K`] DERIVATIONS_COTANGENT) THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_epimorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map] o
    check (fun th -> concl th = `residue_map(l:L ring,k:K ring) pl`)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[ring_epimorphism] o
    CONJUNCT1 o GEN_REWRITE_RULE I [residue_map] o
    check (fun th -> concl th = `residue_map(r:A ring,k:K ring) p`)) THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `r:A ring`; `h:L->A`;
                 `p:A->K`] DUAL_NUMBERS_HOMOMORPHISM_DERIVATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun dh ->
  SUBGOAL_THEN
   `!D. derivation (l,r) (h:L->A)
          (ring_additive_group (k:K ring),\a. ring_mul k ((p:A->K) a)) D
        ==> RESTRICTION (ring_carrier r) D IN EXTENSIONAL (ring_carrier r) /\
            derivation (l,r) h (ring_additive_group k,\a. ring_mul k (p a))
              (RESTRICTION (ring_carrier r) D)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC DERIVATION_EQ THEN EXISTS_TAC `D:A->K` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_kernel(r,k) (p:A->K) ==> x IN ring_carrier r`
  ASSUME_TAC THENL [SIMP_TAC[ring_kernel; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ r ==> (p /\ q) /\ p /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:A->K#K` THEN STRIP_TAC THEN
    MP_TAC(SPEC `g:A->K#K` dh) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:A->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_kernel(r,k) (p:A->K)) (SND o (g:A->K#K)) =
      RESTRICTION (ring_kernel(r,k) p) (RESTRICTION (ring_carrier r) D)`
    SUBST1_TAC THENL
     [REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION; o_THM];
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`g:A->K#K`; `g':A->K#K`] THEN STRIP_TAC THEN
    MAP_EVERY (fun t -> MP_TAC(SPEC t dh)) [`g:A->K#K`; `g':A->K#K`] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D':A->K` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `D:A->K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `RESTRICTION (ring_carrier r) (D:A->K) =
      RESTRICTION (ring_carrier r) (D':A->K)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        is_eq(rand(snd(strip_forall(concl th)))))) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION; o_THM];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `ring_carrier r:A->bool` THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `q:A->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:A->K` o check (fun th ->
      is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:A->K` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (ring_carrier r) (\x. (p:A->K) x,(D:A->K) x)` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[dh] THEN
      EXISTS_TAC `D:A->K` THEN ASM_SIMP_TAC[RESTRICTION];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION; o_THM]]]));;
