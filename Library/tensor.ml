(* ========================================================================= *)
(* Tensor products, extension of scalars and duality.                        *)
(*                                                                           *)
(* Tensor products of modules over a commutative ring, extension of scalars, *)
(* and dual modules.                                                         *)
(*                                                                           *)
(* The tensor product of (G,e) and (H,f) is the quotient of the free module  *)
(* on group_carrier G CROSS group_carrier H by the span of the bilinearity   *)
(* relations; every bilinear map factors uniquely through it                 *)
(* (TENSOR_MODULE_UNIVERSAL, tensor_lift). Functoriality                     *)
(* (tensor_module_map), the unit, symmetry and associativity isomorphisms    *)
(* (ISOMORPHIC_TENSOR_MODULE_ASSOC), tensor products of free modules,        *)
(* distributivity over products, (r/j) (x) M = M/jM, right exactness         *)
(* (TENSOR_MODULE_RIGHT_EXACT) and the tensor-Hom adjunction                 *)
(* (MODULE_ISOMORPHISM_TENSOR_HOM).                                          *)
(*                                                                           *)
(* Extension of scalars along a ring homomorphism h from r to s:             *)
(* base_change_module (r,s) h M, the s-module s (x)_r M, with its universal  *)
(* property, base change of free modules and of quotients, and cancellation. *)
(*                                                                           *)
(* Duality for finite free modules (the toolkit for Cartier duality):        *)
(* transposes (dual_module_map), dual bases                                  *)
(* (MODULE_ISOMORPHISM_DUAL_FREE_MODULE), biduality                          *)
(* (MODULE_ISOMORPHISM_DUAL_MODULE_EVAL), the dual of a tensor product       *)
(* (MODULE_ISOMORPHISM_DUAL_TENSOR_MAP) and rank.                            *)
(* ========================================================================= *)

needs "Library/modules.ml";;

(* ------------------------------------------------------------------------- *)
(* Tensor products of modules over a commutative ring r. The tensor product  *)
(* of (G,e) and (H,f) is the quotient of the free module on the set          *)
(* group_carrier G CROSS group_carrier H by the submodule spanned by the     *)
(* bilinearity relations among its basis vectors, and the pure tensor of x   *)
(* and y is the coset of the basis vector at (x,y). Every bilinear map       *)
(* factors uniquely through it (TENSOR_MODULE_UNIVERSAL, tensor_lift).       *)
(* Also functoriality (tensor_module_map) and the standard isomorphisms      *)
(* r (x) M = M = M (x) r, M (x) N = N (x) M, free r k (x) free r l =         *)
(* free r (k CROSS l), (M x N) (x) P = (M (x) P) x (N (x) P) and             *)
(* (r/j) (x) M = M/jM.                                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Bilinear maps: b is bilinear when it is a module homomorphism in each     *)
(* argument, the other one being fixed in its carrier.                       *)
(* ------------------------------------------------------------------------- *)

let module_bilinear = new_definition
 `module_bilinear (r:A ring)
        ((G:B group,e:A->B->B),(H:C group,f:A->C->C),(P:D group,g:A->D->D))
        (b:B->C->D) <=>
        (!y. y IN group_carrier H
             ==> module_homomorphism r ((G,e),(P,g)) (\x. b x y)) /\
        (!x. x IN group_carrier G
             ==> module_homomorphism r ((H,f),(P,g)) (b x))`;;

let MODULE_BILINEAR = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module_bilinear r ((G,e),(H,f),(P,g)) b <=>
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> b x y IN group_carrier P) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier H
                  ==> b (group_mul G x x') y = group_mul P (b x y) (b x' y)) /\
        (!x y y'. x IN group_carrier G /\
                  y IN group_carrier H /\ y' IN group_carrier H
                  ==> b x (group_mul H y y') = group_mul P (b x y) (b x y')) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H
                 ==> b (e a x) y = g a (b x y)) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H
                 ==> b x (f a y) = g a (b x y))`,
  REWRITE_TAC[module_bilinear; module_homomorphism; GROUP_HOMOMORPHISM;
              SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let MODULE_BILINEAR_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) (P:L group#(A->L->L)) u v b.
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v /\
        module_bilinear r (M',N',P) b
        ==> module_bilinear r (M,N,P) (\x y. b (u x) (v y))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`; `P:L group`;
    `g:A->L->L`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[module_bilinear] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (u:B->D) x IN group_carrier G') /\
    (!y. y IN group_carrier H ==> (v:C->E) y IN group_carrier H')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. (b:D->E->L) ((u:B->D) x) ((v:C->E) y)) =
                  (\x'. b x' (v y)) o u` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G':D group,e':A->D->D)` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\y. (b:D->E->L) ((u:B->D) x) ((v:C->E) y)) =
                  b (u x) o v` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(H':E group,f':A->E->E)` THEN
    ASM_SIMP_TAC[]]);;

let MODULE_HOMOMORPHISM_COMPOSE_BILINEAR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) b h.
        module_bilinear r (M,N,P) b /\ module_homomorphism r (P,Q) h
        ==> module_bilinear r (M,N,Q) (\x y. h(b x y))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`; `P:D group`;
    `g:A->D->D`; `Q:E group`; `q:A->E->E`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[module_bilinear] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. (h:D->E) ((b:B->C->D) x y)) = h o (\x. b x y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\y. (h:D->E) ((b:B->C->D) x y)) = h o b x`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `(P:D group,g:A->D->D)` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bilinearity relations of a map u into a module (P,g): the elements    *)
(* that u is bilinear exactly when all of them are zero.                     *)
(* ------------------------------------------------------------------------- *)

let bilinear_relations = new_definition
 `bilinear_relations (r:A ring)
        ((G:B group,e:A->B->B),(H:C group,f:A->C->C),(P:D group,g:A->D->D))
        (u:B->C->D) =
        {group_div P (u (group_mul G x x') y) (group_mul P (u x y) (u x' y)) |
         x,x',y | x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier H} UNION
        {group_div P (u x (group_mul H y y')) (group_mul P (u x y) (u x y')) |
         x,y,y' | x IN group_carrier G /\
                  y IN group_carrier H /\ y' IN group_carrier H} UNION
        {group_div P (u (e a x) y) (g a (u x y)) |
         a,x,y | a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H} UNION
        {group_div P (u x (f a y)) (g a (u x y)) |
         a,x,y | a IN ring_carrier r /\
                 x IN group_carrier G /\ y IN group_carrier H}`;;

let MODULE_BILINEAR_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        module r (G,e) /\ module r (H,f) /\ module r (P,g)
        ==> (module_bilinear r ((G,e),(H,f),(P,g)) u <=>
             (!x y. x IN group_carrier G /\ y IN group_carrier H
                    ==> u x y IN group_carrier P) /\
             bilinear_relations r ((G,e),(H,f),(P,g)) u SUBSET {group_id P})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR; bilinear_relations; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_SING] THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> s)) ==> (p /\ q <=> p /\ s)`) THEN
  DISCH_TAC THEN MODULE_ASM_SIMP_TAC[GROUP_DIV_EQ_ID; GROUP_MUL]);;

let BILINEAR_RELATIONS_SUBSET = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        module r (G,e) /\ module r (H,f) /\ module r (P,g) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> u x y IN group_carrier P)
        ==> bilinear_relations r ((G,e),(H,f),(P,g)) u SUBSET group_carrier P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[bilinear_relations; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MODULE_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Quotienting by the span of the bilinearity relations of a map u into a    *)
(* module (W,w) makes u bilinear, and every homomorphism h on (W,w) such     *)
(* that h o u is bilinear kills that span.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_EQ = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b b'.
        module r (G,e) /\ module r (H,f) /\
        module_bilinear r ((G,e),(H,f),(P,g)) b /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H ==> b' x y = b x y)
        ==> module_bilinear r ((G,e),(H,f),(P,g)) b'`,
  REWRITE_TAC[MODULE_BILINEAR] THEN REPEAT STRIP_TAC THEN
  MODULE_ASM_SIMP_TAC[GROUP_MUL]);;

let BILINEAR_RELATIONS_INC = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) u.
        (!x x' y.
           x IN group_carrier G /\ x' IN group_carrier G /\ y IN group_carrier H
           ==> group_div P (u (group_mul G x x') y)
                           (group_mul P (u x y) (u x' y)) IN
               bilinear_relations r ((G,e),(H,f),(P,g)) u) /\
        (!x y y'.
           x IN group_carrier G /\ y IN group_carrier H /\ y' IN group_carrier H
           ==> group_div P (u x (group_mul H y y'))
                           (group_mul P (u x y) (u x y')) IN
               bilinear_relations r ((G,e),(H,f),(P,g)) u) /\
        (!a x y.
           a IN ring_carrier r /\ x IN group_carrier G /\ y IN group_carrier H
           ==> group_div P (u (e a x) y) (g a (u x y)) IN
               bilinear_relations r ((G,e),(H,f),(P,g)) u) /\
        (!a x y.
           a IN ring_carrier r /\ x IN group_carrier G /\ y IN group_carrier H
           ==> group_div P (u x (f a y)) (g a (u x y)) IN
               bilinear_relations r ((G,e),(H,f),(P,g)) u)`,
  REWRITE_TAC[bilinear_relations; IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let MODULE_BILINEAR_QUOTIENT_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C) W (w:A->D->D) u.
        module r (G,e) /\ module r (H,f) /\ module r (W,w) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> u x y IN group_carrier W)
        ==> module_bilinear r
             ((G,e),(H,f),
              quotient_module (W,w)
               (module_span r (W,w)
                 (bilinear_relations r ((G,e),(H,f),(W,w)) u)))
             (\x y. right_coset W
                     (module_span r (W,w)
                       (bilinear_relations r ((G,e),(H,f),(W,w)) u))
                     (u x y))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = module_span r (W:D group,w:A->D->D)
         (bilinear_relations r
           ((G:B group,e:A->B->B),(H:C group,f:A->C->C),(W,w)) u)` THEN
  SUBGOAL_THEN `submodule r (W:D group,w:A->D->D) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN bilinear_relations r
               ((G:B group,e:A->B->B),(H:C group,f:A->C->C),
                (W:D group,w:A->D->D)) u
        ==> z IN n`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUBSET] THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    MATCH_MP_TAC BILINEAR_RELATIONS_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `(n:D->bool) normal_subgroup_of W` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `W:D group`; `w:A->D->D`; `n:D->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[quotient_module; MODULE_BILINEAR] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MODULE_ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RIGHT_COSET_EQ; GROUP_MUL;
                      BILINEAR_RELATIONS_INC]);;

let BILINEAR_RELATIONS_KERNEL = prove
 (`!r G (e:A->B->B) H (f:A->C->C) W (w:A->D->D) P (g:A->E->E) u h.
        module r (G,e) /\ module r (H,f) /\
        module r (W,w) /\ module r (P,g) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> u x y IN group_carrier W) /\
        module_homomorphism r ((W,w),(P,g)) h /\
        module_bilinear r ((G,e),(H,f),(P,g)) (\x y. h(u x y))
        ==> module_span r (W,w) (bilinear_relations r ((G,e),(H,f),(W,w)) u)
            SUBSET group_kernel (W,P) h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(t:D->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
  REWRITE_TAC[bilinear_relations; UNION_SUBSET] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; group_kernel; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
    GEN_REWRITE_RULE I [MODULE_BILINEAR]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_SMUL) THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th) THEN
                       ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_MUL th)) THEN
  MODULE_ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_DIV_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The tensor product of (G,e) and (H,f): the free module on the pairs (x,y) *)
(* of elements of the carriers, modulo the span of the bilinearity relations *)
(* of the basis vectors. Pure tensors are the cosets of basis vectors.       *)
(* ------------------------------------------------------------------------- *)

let tensor_relations = new_definition
 `tensor_relations (r:A ring) ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) =
        module_span r (free_module r (group_carrier G CROSS group_carrier H))
         (bilinear_relations r
           ((G,e),(H,f),free_module r (group_carrier G CROSS group_carrier H))
           (\x y. free_module_basis r (group_carrier G CROSS group_carrier H)
                                    (x,y)))`;;

let tensor_module = new_definition
 `tensor_module (r:A ring) ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) =
        quotient_module (free_module r (group_carrier G CROSS group_carrier H))
                        (tensor_relations r ((G,e),(H,f)))`;;

let module_tensor = new_definition
 `module_tensor (r:A ring) ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                (x:B) (y:C) =
        right_coset
         (FST(free_module r (group_carrier G CROSS group_carrier H)))
         (tensor_relations r ((G,e),(H,f)))
         (free_module_basis r (group_carrier G CROSS group_carrier H) (x,y))`;;

let MODULE_TENSOR_ALT = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module_tensor r ((G,e),(H,f)) =
        \x y. right_coset
               (FST(free_module r (group_carrier G CROSS group_carrier H)))
               (tensor_relations r ((G,e),(H,f)))
               (free_module_basis r (group_carrier G CROSS group_carrier H)
                                  (x,y))`,
  REWRITE_TAC[FUN_EQ_THM; module_tensor]);;

let SUBMODULE_TENSOR_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        submodule r (free_module r (group_carrier G CROSS group_carrier H))
                  (tensor_relations r ((G,e),(H,f)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tensor_relations] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group))`]
   SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN SIMP_TAC[]);;

let MODULE_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r (tensor_module r (M,N))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REWRITE_TAC[tensor_module] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group))`;
    `tensor_relations r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`]
   MODULE_QUOTIENT_MODULE) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS]);;

let MODULE_BILINEAR_MODULE_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_bilinear r (M,N,tensor_module r (M,N))
                            (module_tensor r (M,N))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_TENSOR_ALT; tensor_module; tensor_relations] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `\x:B y:C. free_module_basis (r:A ring)
                 (group_carrier(G:B group) CROSS group_carrier(H:C group))
                 (x,y)`]
   MODULE_BILINEAR_QUOTIENT_RELATIONS) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE;
               IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* Pure tensors: they are bilinear, explicitly, and they span the tensor     *)
(* product; homomorphisms out of it are determined by their values on them.  *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_ALT = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        tensor_module r ((G,e),(H,f)) =
        quotient_group
         (FST(free_module r (group_carrier G CROSS group_carrier H)))
         (tensor_relations r ((G,e),(H,f))),
        (\a c. group_setmul
                (FST(free_module r (group_carrier G CROSS group_carrier H)))
                (tensor_relations r ((G,e),(H,f)))
                (IMAGE
                  (SND(free_module r (group_carrier G CROSS group_carrier H)) a)
                  c))`,
  REWRITE_TAC[tensor_module; QUOTIENT_MODULE_ALT]);;

let NORMAL_SUBGROUP_TENSOR_RELATIONS = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        tensor_relations r ((G,e),(H,f)) normal_subgroup_of
        FST(free_module r (group_carrier G CROSS group_carrier H))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `tensor_relations r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`]
   SUBMODULE_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`]
   MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS] THEN
  SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]);;

let CARRIER_TENSOR_MODULE = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        group_carrier(FST(tensor_module r ((G,e),(H,f)))) =
        IMAGE (right_coset
                (FST(free_module r (group_carrier G CROSS group_carrier H)))
                (tensor_relations r ((G,e),(H,f))))
              (group_carrier
                (FST(free_module r (group_carrier G CROSS group_carrier H))))`,
  REWRITE_TAC[TENSOR_MODULE_ALT] THEN
  SIMP_TAC[QUOTIENT_GROUP; NORMAL_SUBGROUP_TENSOR_RELATIONS; SIMPLE_IMAGE;
           ETA_AX]);;

let MODULE_TENSOR_BILINEAR = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module r (G,e) /\ module r (H,f)
        ==> (!x y. x IN group_carrier G /\ y IN group_carrier H
                   ==> module_tensor r ((G,e),(H,f)) x y IN
                       group_carrier(FST(tensor_module r ((G,e),(H,f))))) /\
            (!x x' y.
                x IN group_carrier G /\ x' IN group_carrier G /\
                y IN group_carrier H
                ==> module_tensor r ((G,e),(H,f)) (group_mul G x x') y =
                    group_mul (FST(tensor_module r ((G,e),(H,f))))
                     (module_tensor r ((G,e),(H,f)) x y)
                     (module_tensor r ((G,e),(H,f)) x' y)) /\
            (!x y y'.
                x IN group_carrier G /\
                y IN group_carrier H /\ y' IN group_carrier H
                ==> module_tensor r ((G,e),(H,f)) x (group_mul H y y') =
                    group_mul (FST(tensor_module r ((G,e),(H,f))))
                     (module_tensor r ((G,e),(H,f)) x y)
                     (module_tensor r ((G,e),(H,f)) x y')) /\
            (!a x y.
                a IN ring_carrier r /\
                x IN group_carrier G /\ y IN group_carrier H
                ==> module_tensor r ((G,e),(H,f)) (e a x) y =
                    SND(tensor_module r ((G,e),(H,f))) a
                     (module_tensor r ((G,e),(H,f)) x y)) /\
            (!a x y.
                a IN ring_carrier r /\
                x IN group_carrier G /\ y IN group_carrier H
                ==> module_tensor r ((G,e),(H,f)) x (f a y) =
                    SND(tensor_module r ((G,e),(H,f))) a
                     (module_tensor r ((G,e),(H,f)) x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`]
   MODULE_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC MODULE_BILINEAR_MODULE_TENSOR THEN ASM_REWRITE_TAC[]);;

let MODULE_SPAN_MODULE_TENSOR = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module_span r (tensor_module r ((G,e),(H,f)))
         {module_tensor r ((G,e),(H,f)) x y | x,y |
          x IN group_carrier G /\ y IN group_carrier H} =
        group_carrier(FST(tensor_module r ((G,e),(H,f))))`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y |
     x,y | x IN group_carrier G /\ y IN group_carrier H} =
    IMAGE (right_coset
            (FST(free_module r (group_carrier G CROSS group_carrier H)))
            (tensor_relations r ((G,e),(H,f))))
          (IMAGE (free_module_basis r (group_carrier G CROSS group_carrier H))
                 (group_carrier G CROSS group_carrier H))`
  SUBST1_TAC THENL
   [REWRITE_TAC[module_tensor; EXTENSION; IN_IMAGE; IN_ELIM_THM;
                EXISTS_PAIR_THM; IN_CROSS] THEN SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CARRIER_TENSOR_MODULE] THEN REWRITE_TAC[tensor_module] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `tensor_relations r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `IMAGE (free_module_basis (r:A ring)
             (group_carrier(G:B group) CROSS group_carrier(H:C group)))
           (group_carrier G CROSS group_carrier H)`]
   MODULE_SPAN_QUOTIENT_MODULE) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS] THEN
  SIMP_TAC[SUBSET; FORALL_IN_IMAGE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  REWRITE_TAC[MODULE_SPAN_FREE_MODULE_BASIS]);;

let MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) h h'.
        module r (P,g) /\
        module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h /\
        module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h' /\
        (!x y. x IN group_carrier G /\ y IN group_carrier H
               ==> h(module_tensor r ((G,e),(H,f)) x y) =
                   h'(module_tensor r ((G,e),(H,f)) x y))
        ==> !z. z IN group_carrier(FST(tensor_module r ((G,e),(H,f))))
                ==> h z = h' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `P:D group`; `g:A->D->D`;
    `h:((B#C->A)->bool)->D`; `h':((B#C->A)->bool)->D`;
    `{module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y |
      x,y | x IN group_carrier G /\ y IN group_carrier H}`]
   MODULE_HOMOMORPHISM_EQ_ON_SPAN) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; MODULE_SPAN_MODULE_TENSOR] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The universal property: a bilinear map factors uniquely through the       *)
(* tensor product; tensor_lift is the induced homomorphism.                  *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_UNIVERSAL = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module r (G,e) /\ module r (H,f) /\ module r (P,g) /\
        module_bilinear r ((G,e),(H,f),(P,g)) b
        ==> ?h. module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h /\
                (!x y. x IN group_carrier G /\ y IN group_carrier H
                       ==> h(module_tensor r ((G,e),(H,f)) x y) = b x y) /\
                (!h'. module_homomorphism r
                        (tensor_module r ((G,e),(H,f)),(P,g)) h' /\
                      (!x y. x IN group_carrier G /\ y IN group_carrier H
                             ==> h'(module_tensor r ((G,e),(H,f)) x y) =
                                 b x y)
                      ==> !z. z IN
                              group_carrier(FST(tensor_module r ((G,e),(H,f))))
                              ==> h' z = h z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier H
          ==> (b:B->C->D) x y IN group_carrier P`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_bilinear r ((G:B group,e:A->B->B),(H:C group,f:A->C->C),
                         (P:D group,g:A->D->D)) b` THEN
    SIMP_TAC[MODULE_BILINEAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `group_carrier(G:B group) CROSS group_carrier(H:C group)`;
    `P:D group`; `g:A->D->D`; `\i:B#C. (b:B->C->D) (FST i) (SND i)`]
   FREE_MODULE_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:(B#C->A)->D` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `P:D group`; `g:A->D->D`;
    `\x:B y:C. free_module_basis (r:A ring)
                 (group_carrier(G:B group) CROSS group_carrier(H:C group))
                 (x,y)`;
    `k:(B#C->A)->D`]
   BILINEAR_RELATIONS_KERNEL) THEN
  REWRITE_TAC[PAIR; GSYM tensor_relations] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE;
                 IN_CROSS] THEN
    MATCH_MP_TAC MODULE_BILINEAR_EQ THEN EXISTS_TAC `b:B->C->D` THEN
    ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `SND(free_module (r:A ring)
          (group_carrier(G:B group) CROSS group_carrier(H:C group)))`;
    `tensor_relations r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `P:D group`; `g:A->D->D`; `k:(B#C->A)->D`]
   QUOTIENT_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBMODULE_TENSOR_RELATIONS;
                  GSYM tensor_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:((B#C->A)->bool)->D` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier G /\ y IN group_carrier H
          ==> h(module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                              x y) = (b:B->C->D) x y`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_tensor] THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_CROSS];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `h':((B#C->A)->bool)->D` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `P:D group`; `g:A->D->D`;
    `h':((B#C->A)->bool)->D`; `h:((B#C->A)->bool)->D`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[]);;

let tensor_lift = new_definition
 `tensor_lift r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
              (P:D group,g:A->D->D) (b:B->C->D) =
        RESTRICTION (group_carrier(FST(tensor_module r ((G,e),(H,f)))))
         (@h. module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g)) h /\
              !x y. x IN group_carrier G /\ y IN group_carrier H
                    ==> h(module_tensor r ((G,e),(H,f)) x y) = b x y)`;;

let TENSOR_LIFT = prove
 (`!r G (e:A->B->B) H (f:A->C->C) P (g:A->D->D) b.
        module r (G,e) /\ module r (H,f) /\ module r (P,g) /\
        module_bilinear r ((G,e),(H,f),(P,g)) b
        ==> module_homomorphism r (tensor_module r ((G,e),(H,f)),(P,g))
                                (tensor_lift r ((G,e),(H,f)) (P,g) b) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier H
                   ==> tensor_lift r ((G,e),(H,f)) (P,g) b
                        (module_tensor r ((G,e),(H,f)) x y) = b x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `P:D group`; `g:A->D->D`; `b:B->C->D`] TENSOR_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h0:((B#C->A)->bool)->D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`]
   MODULE_TENSOR_BILINEAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tensor_lift] THEN
  W(fun (asl,w) -> let t = find_term is_select w in
                   ABBREV_TAC(mk_eq(mk_var("k",type_of t),t))) THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)),
      (P:D group,g:A->D->D)) k /\
    !x y. x IN group_carrier G /\ y IN group_carrier H
          ==> k(module_tensor r ((G,e),(H,f)) x y) = (b:B->C->D) x y`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `h0:((B#C->A)->bool)->D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `P:D group`; `g:A->D->D`; `k:((B#C->A)->bool)->D`;
    `RESTRICTION
      (group_carrier
        (FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))))
      (k:((B#C->A)->bool)->D)`]
   MODULE_HOMOMORPHISM_EQ) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality: homomorphisms u and v induce tensor_module_map u v, which  *)
(* sends x (x) y to u x (x) v y; this respects identities and composition,   *)
(* and so takes isomorphisms to isomorphisms.                                *)
(* ------------------------------------------------------------------------- *)

let tensor_module_map = new_definition
 `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                      ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
                      (u:B->D) (v:C->E) =
        tensor_lift r ((G,e),(H,f)) (tensor_module r ((G',e'),(H',f')))
         (\x y. module_tensor r ((G',e'),(H',f')) (u x) (v y))`;;

let TENSOR_MODULE_MAP = prove
 (`!r G (e:A->B->B) H (f:A->C->C) G' (e':A->D->D) H' (f':A->E->E) u v.
        module r (G,e) /\ module r (H,f) /\
        module r (G',e') /\ module r (H',f') /\
        module_homomorphism r ((G,e),(G',e')) u /\
        module_homomorphism r ((H,f),(H',f')) v
        ==> module_homomorphism r
             (tensor_module r ((G,e),(H,f)),tensor_module r ((G',e'),(H',f')))
             (tensor_module_map r ((G,e),(H,f)) ((G',e'),(H',f')) u v) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier H
                   ==> tensor_module_map r ((G,e),(H,f)) ((G',e'),(H',f')) u v
                        (module_tensor r ((G,e),(H,f)) x y) =
                       module_tensor r ((G',e'),(H',f')) (u x) (v y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tensor_module_map] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
    `SND(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
    `\x y. module_tensor r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
                         ((u:B->D) x) ((v:C->E) y)`]
   TENSOR_LIFT) THEN
  REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
    `(G':D group,e':A->D->D)`; `(H':E group,f':A->E->E)`;
    `tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))`;
    `u:B->D`; `v:C->E`;
    `module_tensor r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))`]
   MODULE_BILINEAR_COMPOSE) THEN
  ASM_SIMP_TAC[MODULE_BILINEAR_MODULE_TENSOR]);;

let TENSOR_MODULE_MAP_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> tensor_module_map r (M,N) (M,N) (\x. x) (\y. y) z = z`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `\x:B. x`; `\y:C. y`] TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                         ((G,e),(H,f)) (\x. x) (\y. y)`;
    `\z:(B#C->A)->bool. z`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID]);;

let TENSOR_MODULE_MAP_COMPOSE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E))
     (M'':K group#(A->K->K)) (N'':L group#(A->L->L)) u v u' v'.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module r M'' /\ module r N'' /\
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v /\
        module_homomorphism r (M',M'') u' /\ module_homomorphism r (N',N'') v'
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> tensor_module_map r (M,N) (M'',N'') (u' o u) (v' o v) z =
                    tensor_module_map r (M',N') (M'',N'') u' v'
                     (tensor_module_map r (M,N) (M',N') u v z)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`; `G'':K group`;
    `e'':A->K->K`; `H'':L group`; `f'':A->L->L`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G:B group,e:A->B->B),(G'':K group,e'':A->K->K))
                         ((u':D->K) o (u:B->D)) /\
    module_homomorphism r ((H:C group,f:A->C->C),(H'':L group,f'':A->L->L))
                         ((v':E->L) o (v:C->E))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `(G':D group,e':A->D->D)`;
      EXISTS_TAC `(H':E group,f':A->E->E)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (u:B->D) x IN group_carrier G') /\
    (!y. y IN group_carrier H ==> (v:C->E) y IN group_carrier H')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`;
    `u:B->D`; `v:C->E`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`;
    `G'':K group`; `e'':A->K->K`; `H'':L group`; `f'':A->L->L`;
    `u':D->K`; `v':E->L`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G'':K group`; `e'':A->K->K`; `H'':L group`; `f'':A->L->L`;
    `(u':D->K) o (u:B->D)`; `(v':E->L) o (v:C->E)`] TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  ABBREV_TAC
   `t1 = tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
          ((G'':K group,e'':A->K->K),(H'':L group,f'':A->L->L))
          ((u':D->K) o (u:B->D)) ((v':E->L) o (v:C->E))` THEN
  ABBREV_TAC
   `t2 = tensor_module_map r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
          ((G'':K group,e'':A->K->K),(H'':L group,f'':A->L->L))
          (u':D->K) (v':E->L)` THEN
  ABBREV_TAC
   `t3 = tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
          ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
          (u:B->D) (v:C->E)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(tensor_module r
          ((G'':K group,e'':A->K->K),(H'':L group,f'':A->L->L)))`;
    `SND(tensor_module r
          ((G'':K group,e'':A->K->K),(H'':L group,f'':A->L->L)))`;
    `t1:((B#C->A)->bool)->((K#L->A)->bool)`;
    `(t2:((D#E->A)->bool)->((K#L->A)->bool)) o
     (t3:((B#C->A)->bool)->((D#E->A)->bool))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC
   `tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))` THEN
  ASM_REWRITE_TAC[]);;

let MODULE_ISOMORPHISM_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module_isomorphism r (M,M') u /\ module_isomorphism r (N,N') v
        ==> module_isomorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `G':D group`;
                 `e':A->D->D`; `u:B->D`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u':D->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `H':E group`;
                 `f':A->E->E`; `v:C->E`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':E->C` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_isomorphism]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (u:B->D) x IN group_carrier G') /\
    (!y. y IN group_carrier H ==> (v:C->E) y IN group_carrier H') /\
    (!x. x IN group_carrier G' ==> (u':D->B) x IN group_carrier G) /\
    (!y. y IN group_carrier H' ==> (v':E->C) y IN group_carrier H)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`;
    `u:B->D`; `v:C->E`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`;
    `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `u':D->B`; `v':E->C`] TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
          ((G':D group,e':A->D->D),(H':E group,f':A->E->E)) u v` THEN
  ABBREV_TAC
   `t' = tensor_module_map r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
          ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) u' v'` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E))`;
    `t:((B#C->A)->bool)->((D#E->A)->bool)`;
    `t':((D#E->A)->bool)->((B#C->A)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
      `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
      `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
      `(t':((D#E->A)->bool)->((B#C->A)->bool)) o
       (t:((B#C->A)->bool)->((D#E->A)->bool))`;
      `\z:(B#C->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ);
    MP_TAC(ISPECL
     [`r:A ring`; `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`;
      `FST(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
      `SND(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
      `(t:((B#C->A)->bool)->((D#E->A)->bool)) o
       (t':((D#E->A)->bool)->((B#C->A)->bool))`;
      `\z:(D#E->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ)] THEN
  REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; o_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  ASM_SMT_TAC[]);;

let ISOMORPHIC_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)).
        module r M /\ module r N /\ module r M' /\ module r N' /\
        isomorphic_module r (M,M') /\ isomorphic_module r (N,N')
        ==> isomorphic_module r
             (tensor_module r (M,N),tensor_module r (M',N'))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `v:C->E` o
    GEN_REWRITE_RULE I [isomorphic_module]) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `u:B->D` o
    GEN_REWRITE_RULE I [isomorphic_module]) THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  EXISTS_TAC
   `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                        ((G':D group,e':A->D->D),(H':E group,f':A->E->E))
                        (u:B->D) (v:C->E)` THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_TENSOR_MODULE_MAP THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The ring as a unit, r (x) M = M, with inverse x |-> 1 (x) x, and the      *)
(* symmetry M (x) N = N (x) M. The scalar action is bilinear on r x M, and   *)
(* on j x M for an ideal j of r.                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_ALT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module_bilinear r (M,N,P) b <=>
        (!y. y IN group_carrier(FST N)
             ==> module_homomorphism r (M,P) (\x. b x y)) /\
        (!x. x IN group_carrier(FST M)
             ==> module_homomorphism r (N,P) (b x))`,
  REWRITE_TAC[FORALL_PAIR_THM; module_bilinear]);;

let MODULE_BILINEAR_SWAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module_bilinear r (M,N,P) b
        ==> module_bilinear r (N,M,P) (\y x. b x y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[module_bilinear; ETA_AX] THEN MESON_TAC[]);;

let MODULE_BILINEAR_RING_MODULE = prove
 (`!r G (e:A->B->B).
        module r (G,e) ==> module_bilinear r (ring_module r,(G,e),(G,e)) e`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ring_module; MODULE_BILINEAR; RING_ADDITIVE_GROUP] THEN
  MODULE_ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_BILINEAR_RING_IDEAL = prove
 (`!r j (M:B group#(A->B->B)).
        ring_ideal r j /\ module r M
        ==> module_bilinear r
             ((subgroup_generated (ring_additive_group r) j,ring_mul r),M,M)
             (SND M)`,
  REWRITE_TAC[FORALL_PAIR_THM; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `j:A->bool`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MODULE_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(subgroup_generated (ring_additive_group r) (j:A->bool),
      ring_mul r:A->A->A)`;
    `(G:B group,e:A->B->B)`;
    `(ring_additive_group r:A group,ring_mul r:A->A->A)`;
    `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
    `\x:A. x`; `\x:B. x`; `e:A->B->B`] MODULE_BILINEAR_COMPOSE) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_module; module_monomorphism]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ring_module] THEN
    MATCH_MP_TAC MODULE_BILINEAR_RING_MODULE THEN ASM_REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_TENSOR_RING_MODULE = prove
 (`!r G (e:A->B->B).
        module r (G,e)
        ==> module_isomorphism r
             (tensor_module r (ring_module r,(G,e)),(G,e))
             (tensor_lift r (ring_module r,(G,e)) (G,e) e) /\
            module_isomorphism r ((G,e),tensor_module r (ring_module r,(G,e)))
                         (module_tensor r (ring_module r,(G,e)) (ring_1 r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_carrier(FST(ring_module r)) = ring_carrier(r:A ring)`
  ASSUME_TAC THENL [REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(ring_additive_group r:A group,ring_mul r:A->A->A)`;
    `(G:B group,e:A->B->B)`] MODULE_BILINEAR_MODULE_TENSOR) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT] THEN ASM_REWRITE_TAC[FST] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
    `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`; `e:A->B->B`]
   TENSOR_LIFT) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[MODULE_BILINEAR_RING_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (ring_module r,(G:B group,e:A->B->B))`;
    `(G:B group,e:A->B->B)`;
    `tensor_lift r (ring_module r,(G:B group,e:A->B->B)) (G,e) e`;
    `module_tensor r (ring_module r,(G:B group,e:A->B->B)) (ring_1 r)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_SIMP_TAC[FST; RING_1] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; MODULE_ASM_SIMP_TAC[RING_1]] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_additive_group r:A group`; `ring_mul r:A->A->A`;
    `G:B group`; `e:A->B->B`;
    `FST(tensor_module r (ring_module r,(G:B group,e:A->B->B)))`;
    `SND(tensor_module r (ring_module r,(G:B group,e:A->B->B)))`;
    `module_tensor r (ring_module r,(G:B group,e:A->B->B)) (ring_1 r) o
     tensor_lift r (ring_module r,(G:B group,e:A->B->B)) (G,e) e`;
    `\z:(A#B->A)->bool. z`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[GSYM ring_module; PAIR; RING_ADDITIVE_GROUP; o_THM;
              MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_SIMP_TAC[RING_1];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `module_tensor r (ring_module r,(G:B group,e:A->B->B))
                      (ring_mul r a (ring_1 r)) x` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_1];
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]]]);;

let ISOMORPHIC_TENSOR_RING_MODULE = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> isomorphic_module r (tensor_module r (ring_module r,M),M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  MESON_TAC[MODULE_ISOMORPHISM_TENSOR_RING_MODULE]);;

let MODULE_ISOMORPHISM_TENSOR_SWAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_isomorphism r
             (tensor_module r (M,N),tensor_module r (N,M))
             (tensor_lift r (M,N) (tensor_module r (N,M))
                          (\x y. module_tensor r (N,M) y x))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r ((G:B group,e:A->B->B),(H:C group,f:A->C->C),
                       tensor_module r ((H,f),(G,e)))
                    (\x y. module_tensor r ((H,f),(G,e)) y x) /\
    module_bilinear r ((H:C group,f:A->C->C),(G:B group,e:A->B->B),
                       tensor_module r ((G,e),(H,f)))
                    (\y x. module_tensor r ((G,e),(H,f)) x y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `(H:C group,f:A->C->C)`; `(G:B group,e:A->B->B)`;
        `tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B))`;
        `module_tensor r ((H:C group,f:A->C->C),(G:B group,e:A->B->B))`]
       MODULE_BILINEAR_SWAP);
      MP_TAC(ISPECL
       [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
        `tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
        `module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`]
       MODULE_BILINEAR_SWAP)] THEN
    ASM_SIMP_TAC[MODULE_BILINEAR_MODULE_TENSOR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `FST(tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B)))`;
    `SND(tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B)))`;
    `\x y. module_tensor r ((H:C group,f:A->C->C),(G:B group,e:A->B->B))
                         y x`]
   TENSOR_LIFT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `H:C group`; `f:A->C->C`; `G:B group`; `e:A->B->B`;
    `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
    `\y x. module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
                         x y`]
   TENSOR_LIFT) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN
  ABBREV_TAC
   `s = tensor_lift r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
         (tensor_module r ((H,f),(G,e)))
         (\x y. module_tensor r ((H,f),(G,e)) y x)` THEN
  ABBREV_TAC
   `s' = tensor_lift r ((H:C group,f:A->C->C),(G:B group,e:A->B->B))
          (tensor_module r ((G,e),(H,f)))
          (\y x. module_tensor r ((G,e),(H,f)) x y)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B))`;
    `s:((B#C->A)->bool)->((C#B->A)->bool)`;
    `s':((C#B->A)->bool)->((B#C->A)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
      `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
      `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
      `(s':((C#B->A)->bool)->((B#C->A)->bool)) o
       (s:((B#C->A)->bool)->((C#B->A)->bool))`;
      `\z:(B#C->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ);
    MP_TAC(ISPECL
     [`r:A ring`; `H:C group`; `f:A->C->C`; `G:B group`; `e:A->B->B`;
      `FST(tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B)))`;
      `SND(tensor_module r ((H:C group,f:A->C->C),(G:B group,e:A->B->B)))`;
      `(s:((B#C->A)->bool)->((C#B->A)->bool)) o
       (s':((C#B->A)->bool)->((B#C->A)->bool))`;
      `\z:(C#B->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ)] THEN
  REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; o_THM;
              MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[]);;

let ISOMORPHIC_TENSOR_MODULE_SYM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> isomorphic_module r (tensor_module r (M,N),tensor_module r (N,M))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_SWAP]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products of free modules: free_module r k (x) free_module r l is   *)
(* isomorphic to free_module r (k CROSS l), by x (x) y |-> (i,j) |-> x i y j *)
(* with inverse sending the basis vector at (i,j) to e_i (x) e_j. A tensor   *)
(* product of modules with finite bases has a finite basis                   *)
(* (TENSOR_MODULE_FINITE_BASIS).                                             *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_FREE_MODULE_CROSS = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        module_bilinear r
         (free_module r k,free_module r l,free_module r (k CROSS l))
         (\x y. RESTRICTION (k CROSS l)
                 (\p. ring_mul r (x(FST p)) (y(SND p))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(free_module (r:A ring) (l:L->bool))`;
    `SND(free_module (r:A ring) (l:L->bool))`;
    `FST(free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
    `SND(free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
    `\x y. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
             (\p. ring_mul (r:A ring) ((x:K->A)(FST p)) ((y:L->A)(SND p)))`]
   MODULE_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; FREE_MODULE_OPERATIONS; IN_ELIM_THM] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; FORALL_PAIR_THM; IN_CROSS] THEN
  SIMP_TAC[RESTRICTION; IN_CROSS] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB;
               RING_MUL_ASSOC] THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{i | i IN k /\ ~((x:K->A) i = ring_0 r)} CROSS
      {j | j IN l /\ ~((y:L->A) j = ring_0 r)}` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:K`; `j:L`] THEN
    ASM_CASES_TAC `(i:K) IN k` THEN ASM_CASES_TAC `(j:L) IN l` THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]]);;

let FREE_MODULE_BASIS_CROSS = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool) i j.
        i IN k /\ j IN l
        ==> RESTRICTION (k CROSS l)
              (\p. ring_mul r (free_module_basis r k i (FST p))
                              (free_module_basis r l j (SND p))) =
            free_module_basis r (k CROSS l) (i,j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[free_module_basis; RESTRICTION_EXTENSION; FORALL_PAIR_THM;
              IN_CROSS] THEN
  SIMP_TAC[RESTRICTION; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO; RING_0; RING_1] THEN
  ASM_MESON_TAC[]);;

let MODULE_ISOMORPHISM_TENSOR_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        module_isomorphism r
         (tensor_module r (free_module r k,free_module r l),
          free_module r (k CROSS l))
         (tensor_lift r (free_module r k,free_module r l)
                      (free_module r (k CROSS l))
            (\x y. RESTRICTION (k CROSS l)
                    (\p. ring_mul r (x(FST p)) (y(SND p)))))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(free_module (r:A ring) (l:L->bool))`;
    `SND(free_module (r:A ring) (l:L->bool))`;
    `FST(free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
    `SND(free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
    `\x y. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
             (\p. ring_mul (r:A ring) ((x:K->A)(FST p)) ((y:L->A)(SND p)))`]
   TENSOR_LIFT) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(free_module (r:A ring) (l:L->bool))`;
    `SND(free_module (r:A ring) (l:L->bool))`] MODULE_TENSOR_BILINEAR) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `free_module (r:A ring) (k:K->bool)`;
    `free_module (r:A ring) (l:L->bool)`]
   MODULE_BILINEAR_MODULE_TENSOR) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
    `free_module (r:A ring) (l:L->bool)`] MODULE_TENSOR_MODULE) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE; MODULE_BILINEAR_FREE_MODULE_CROSS] THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT] THEN
  ABBREV_TAC
   `X = tensor_module r (free_module (r:A ring) (k:K->bool),
                         free_module r (l:L->bool))` THEN
  ABBREV_TAC
   `tm = module_tensor r (free_module (r:A ring) (k:K->bool),
                          free_module r (l:L->bool))` THEN
  ABBREV_TAC
   `t = tensor_lift r (free_module (r:A ring) (k:K->bool),
                       free_module r (l:L->bool))
         (free_module r (k CROSS l))
         (\x y. RESTRICTION (k CROSS l)
                 (\p. ring_mul r (x(FST p)) (y(SND p))))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(k:K->bool) CROSS (l:L->bool)`;
    `FST(X:(((K->A)#(L->A)->A)->bool)group#
           (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool))`;
    `SND(X:(((K->A)#(L->A)->A)->bool)group#
           (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool))`;
    `\q:K#L. (tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool)
               (free_module_basis r k (FST q))
               (free_module_basis r l (SND q))`]
   FREE_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR; FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
    DISCH_THEN(X_CHOOSE_THEN
     `S:(K#L->A)->((K->A)#(L->A)->A)->bool` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(free_module r ((k:K->bool) CROSS (l:L->bool))))
        ==> (t:(((K->A)#(L->A)->A)->bool)->(K#L->A))
             ((S:(K#L->A)->((K->A)#(L->A)->A)->bool) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `(k:K->bool) CROSS (l:L->bool)`;
      `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
      `(t:(((K->A)#(L->A)->A)->bool)->(K#L->A)) o
       (S:(K#L->A)->((K->A)#(L->A)->A)->bool)`;
      `\z:K#L->A. z`]
     MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID;
                o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; FREE_MODULE_BASIS_CROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i y. i IN k /\ y IN group_carrier(FST(free_module r (l:L->bool)))
          ==> (S:(K#L->A)->((K->A)#(L->A)->A)->bool)
               ((t:(((K->A)#(L->A)->A)->bool)->(K#L->A))
                 ((tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool)
                  (free_module_basis r (k:K->bool) i) y)) =
              tm (free_module_basis r k i) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `l:L->bool`;
      `X:(((K->A)#(L->A)->A)->bool)group#
             (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool)`;
      `((S:(K#L->A)->((K->A)#(L->A)->A)->bool) o
        (t:(((K->A)#(L->A)->A)->bool)->(K#L->A))) o
       (tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool)
        (free_module_basis r (k:K->bool) i)`;
      `(tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool)
        (free_module_basis r (k:K->bool) i)`]
     MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    ASM_SIMP_TAC[PAIR; o_THM; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
             EXISTS_TAC `X:(((K->A)#(L->A)->A)->bool)group#
                  (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool)`
             THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; FREE_MODULE_BASIS_CROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(free_module r (k:K->bool))) /\
          y IN group_carrier(FST(free_module r (l:L->bool)))
          ==> (S:(K#L->A)->((K->A)#(L->A)->A)->bool)
               ((t:(((K->A)#(L->A)->A)->bool)->(K#L->A))
                 ((tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool) x y)) =
              tm x y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:K->A`; `y:L->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:K->bool`;
      `X:(((K->A)#(L->A)->A)->bool)group#
             (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool)`;
      `((S:(K#L->A)->((K->A)#(L->A)->A)->bool) o
        (t:(((K->A)#(L->A)->A)->bool)->(K#L->A))) o
       (\x. (tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool) x y)`;
      `\x. (tm:(K->A)->(L->A)->((K->A)#(L->A)->A)->bool) x y`]
     MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    ASM_SIMP_TAC[PAIR; o_THM] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `X:(((K->A)#(L->A)->A)->bool)group#
                  (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool)`
      THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `X:(((K->A)#(L->A)->A)->bool)group#
       (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool)`;
    `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
    `t:(((K->A)#(L->A)->A)->bool)->(K#L->A)`;
    `S:(K#L->A)->((K->A)#(L->A)->A)->bool`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(free_module (r:A ring) (l:L->bool))`;
    `SND(free_module (r:A ring) (l:L->bool))`;
    `FST(X:(((K->A)#(L->A)->A)->bool)group#
           (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool))`;
    `SND(X:(((K->A)#(L->A)->A)->bool)group#
           (A->(((K->A)#(L->A)->A)->bool)->((K->A)#(L->A)->A)->bool))`;
    `(S:(K#L->A)->((K->A)#(L->A)->A)->bool) o
     (t:(((K->A)#(L->A)->A)->bool)->(K#L->A))`;
    `\z:((K->A)#(L->A)->A)->bool. z`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ASM_REWRITE_TAC[PAIR; o_THM; MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[]);;

let ISOMORPHIC_TENSOR_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        isomorphic_module r
         (tensor_module r (free_module r k,free_module r l),
          free_module r (k CROSS l))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_FREE_MODULE]);;

let TENSOR_MODULE_FINITE_BASIS = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) b c.
        module r M /\ module r N /\
        FINITE b /\ module_basis r M b /\ FINITE c /\ module_basis r N c
        ==> ?k. FINITE k /\ module_basis r (tensor_module r (M,N)) k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `c:C->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `c:C->bool`]
    MODULE_ISOMORPHISM_TENSOR_FREE_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (free_module (r:A ring) (b:B->bool),
                      free_module r (c:C->bool))`;
    `free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool))`;
    `tensor_lift r (free_module (r:A ring) (b:B->bool),
                    free_module r (c:C->bool))
       (free_module r (b CROSS c))
       (\x y. RESTRICTION (b CROSS c)
               (\p. ring_mul r (x(FST p)) (y(SND p))))`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_FREE_MODULE] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(B#C->A)->((B->A)#(C->A)->A)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
    `free_module (r:A ring) (c:C->bool)`; `M:B group#(A->B->B)`;
    `N:C group#(A->C->C)`;
    `\x:B->A. group_sum (FST(M:B group#(A->B->B))) b (\y. SND M (x y) y)`;
    `\x:C->A. group_sum (FST(N:C group#(A->C->C))) c (\y. SND N (x y) y)`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `f = tensor_module_map r (free_module r b,free_module r c)
          (M:B group#(A->B->B),N:C group#(A->C->C))
          (\x:B->A. group_sum (FST M) b (\y. SND M (x y) y))
          (\x:C->A. group_sum (FST N) c (\y. SND N (x y) y)) o
        (t:(B#C->A)->((B->A)#(C->A)->A)->bool)` THEN
  SUBGOAL_THEN
   `module_isomorphism r
     (free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool)),
      tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
     (f:(B#C->A)->(B#C->A)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (free_module (r:A ring) (b:B->bool),
                                 free_module r (c:C->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (f:(B#C->A)->(B#C->A)->bool)
          (IMAGE (free_module_basis (r:A ring) ((b:B->bool) CROSS c))
                 (b CROSS c))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
  EXISTS_TAC `free_module (r:A ring) ((b:B->bool) CROSS (c:C->bool))` THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_TENSOR_MODULE;
                  MODULE_BASIS_FREE_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products distribute over binary products of modules:               *)
(* (M x N) (x) P is isomorphic to (M (x) P) x (N (x) P).                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_TENSOR_ZERO = prove
 (`!r G (e:A->B->B) H (f:A->C->C).
        module r (G,e) /\ module r (H,f)
        ==> (!y. y IN group_carrier H
                 ==> module_tensor r ((G,e),(H,f)) (group_id G) y =
                     group_id(FST(tensor_module r ((G,e),(H,f))))) /\
            (!x. x IN group_carrier G
                 ==> module_tensor r ((G,e),(H,f)) x (group_id H) =
                     group_id(FST(tensor_module r ((G,e),(H,f)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BILINEAR_MODULE_TENSOR) THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT; FST] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:C` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:C`);
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:B`)] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  SIMP_TAC[group_homomorphism; FST]);;

let MODULE_ISOMORPHISM_TENSOR_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> module_isomorphism r
             (tensor_module r (prod_module M N,P),
              prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
             (tensor_lift r (prod_module M N,P)
                (prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
                (\w z. module_tensor r (M,P) (FST w) z,
                       module_tensor r (N,P) (SND w) z))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`; `P:D group`;
    `g:A->D->D`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:D group`;
                 `g:A->D->D`] MODULE_TENSOR_BILINEAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `P:D group`;
                 `g:A->D->D`] MODULE_TENSOR_BILINEAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `P:D group`;
                 `g:A->D->D`] MODULE_TENSOR_ZERO) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `P:D group`;
                 `g:A->D->D`] MODULE_TENSOR_ZERO) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `P:D group`; `g:A->D->D`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE] THEN
  ABBREV_TAC
   `X0 = tensor_module r (prod_module (G:B group,e:A->B->B)
                          (H:C group,f:A->C->C),(P:D group,g:A->D->D))` THEN
  ABBREV_TAC
   `X1 = tensor_module r ((G:B group,e:A->B->B),(P:D group,g:A->D->D))` THEN
  ABBREV_TAC
   `X2 = tensor_module r ((H:C group,f:A->C->C),(P:D group,g:A->D->D))` THEN
  ABBREV_TAC
   `t0 = module_tensor r (prod_module (G:B group,e:A->B->B)
                          (H:C group,f:A->C->C),(P:D group,g:A->D->D))` THEN
  ABBREV_TAC
   `t1 = module_tensor r ((G:B group,e:A->B->B),(P:D group,g:A->D->D))` THEN
  ABBREV_TAC
   `t2 = module_tensor r ((H:C group,f:A->C->C),(P:D group,g:A->D->D))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C)) =
    prod_group G H /\
    SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C)) =
    (\a (x,y). e a x,f a y)`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[prod_module]; ALL_TAC] THEN
  ABBREV_TAC
   `ph = tensor_lift (r:A ring) (prod_module (G:B group,e:A->B->B)
                          (H:C group,f:A->C->C),(P:D group,g:A->D->D))
           (prod_module (X1:((B#D->A)->bool)group#
                            (A->((B#D->A)->bool)->((B#D->A)->bool)))
                        (X2:((C#D->A)->bool)group#
                            (A->((C#D->A)->bool)->((C#D->A)->bool))))
           (\w z. (t1:B->D->(B#D->A)->bool) (FST w) z,
                  (t2:C->D->(C#D->A)->bool) (SND w) z)` THEN
  SUBGOAL_THEN
   `module_bilinear (r:A ring)
     (prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C),
      (P:D group,g:A->D->D),
      prod_module (X1:((B#D->A)->bool)group#
                       (A->((B#D->A)->bool)->((B#D->A)->bool)))
                  (X2:((C#D->A)->bool)group#
                       (A->((C#D->A)->bool)->((C#D->A)->bool))))
     (\w z. (t1:B->D->(B#D->A)->bool) (FST w) z,
            (t2:C->D->(C#D->A)->bool) (SND w) z)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
      `SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
      `P:D group`; `g:A->D->D`;
      `FST(prod_module (X1:((B#D->A)->bool)group#
                            (A->((B#D->A)->bool)->((B#D->A)->bool)))
                       (X2:((C#D->A)->bool)group#
                            (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
      `SND(prod_module (X1:((B#D->A)->bool)group#
                            (A->((B#D->A)->bool)->((B#D->A)->bool)))
                       (X2:((C#D->A)->bool)group#
                            (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
      `\w z. (t1:B->D->(B#D->A)->bool) (FST w) z,
             (t2:C->D->(C#D->A)->bool) (SND w) z`]
     MODULE_BILINEAR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[PROD_MODULE_ALT; PROD_GROUP; FORALL_PAIR_THM; IN_CROSS;
                    FST; SND] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `P:D group`; `g:A->D->D`;
    `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `P:D group`; `g:A->D->D`;
    `\x:B. x,group_id(H:C group)`; `\z:D. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `H:C group`; `f:A->C->C`; `P:D group`; `g:A->D->D`;
    `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `P:D group`; `g:A->D->D`;
    `\y:C. group_id(G:B group),y`; `\z:D. z`] TENSOR_MODULE_MAP) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_HOMOMORPHISM_ID;
               MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS] THEN
  ABBREV_TAC
   `u1 = tensor_module_map (r:A ring)
          ((G:B group,e:A->B->B),(P:D group,g:A->D->D))
          (prod_module (G,e) (H:C group,f:A->C->C),(P,g))
          (\x:B. x,group_id H) (\z:D. z)` THEN
  ABBREV_TAC
   `u2 = tensor_module_map (r:A ring)
          ((H:C group,f:A->C->C),(P:D group,g:A->D->D))
          (prod_module (G:B group,e:A->B->B) (H,f),(P,g))
          (\y:C. group_id G,y) (\z:D. z)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`;
                 `prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C)`;
                 `(P:D group,g:A->D->D)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(P:D group,g:A->D->D)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,f:A->C->C)`;
                 `(P:D group,g:A->D->D)`] MODULE_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
    `P:D group`; `g:A->D->D`;
    `FST(prod_module (X1:((B#D->A)->bool)group#
                          (A->((B#D->A)->bool)->((B#D->A)->bool)))
                     (X2:((C#D->A)->bool)group#
                          (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
    `SND(prod_module (X1:((B#D->A)->bool)group#
                          (A->((B#D->A)->bool)->((B#D->A)->bool)))
                     (X2:((C#D->A)->bool)group#
                          (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
    `\w z. (t1:B->D->(B#D->A)->bool) (FST w) z,
           (t2:C->D->(C#D->A)->bool) (SND w) z`]
   TENSOR_LIFT) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_PROD_MODULE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS; FST; SND] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(X1:((B#D->A)->bool)group#(A->((B#D->A)->bool)->((B#D->A)->bool)))`;
    `SND(X1:((B#D->A)->bool)group#(A->((B#D->A)->bool)->((B#D->A)->bool)))`;
    `FST(X2:((C#D->A)->bool)group#(A->((C#D->A)->bool)->((C#D->A)->bool)))`;
    `SND(X2:((C#D->A)->bool)group#(A->((C#D->A)->bool)->((C#D->A)->bool)))`]
   MODULE_HOMOMORPHISM_PROD_MODULE_INJECTIONS) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(X1:((B#D->A)->bool)group#(A->((B#D->A)->bool)->((B#D->A)->bool)))`;
    `SND(X1:((B#D->A)->bool)group#(A->((B#D->A)->bool)->((B#D->A)->bool)))`;
    `FST(X2:((C#D->A)->bool)group#(A->((C#D->A)->bool)->((C#D->A)->bool)))`;
    `SND(X2:((C#D->A)->bool)group#(A->((C#D->A)->bool)->((C#D->A)->bool)))`;
    `FST(X0:(((B#C)#D->A)->bool)group#
             (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool)))`;
    `SND(X0:(((B#C)#D->A)->bool)group#
             (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool)))`;
    `u1:((B#D->A)->bool)->(((B#C)#D->A)->bool)`;
    `u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)`]
   MODULE_HOMOMORPHISM_PROD_MODULE_SUM) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier
               (FST(X1:((B#D->A)->bool)group#
                       (A->((B#D->A)->bool)->((B#D->A)->bool))))
         ==> (ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool))
              ((u1:((B#D->A)->bool)->(((B#C)#D->A)->bool)) s) =
             s,group_id(FST(X2:((C#D->A)->bool)group#
                               (A->((C#D->A)->bool)->((C#D->A)->bool))))) /\
    (!t. t IN group_carrier (FST X2)
         ==> ph((u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)) t) =
             group_id(FST X1),t)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `P:D group`; `g:A->D->D`;
        `FST(prod_module (X1:((B#D->A)->bool)group#
                              (A->((B#D->A)->bool)->((B#D->A)->bool)))
                         (X2:((C#D->A)->bool)group#
                              (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
        `SND(prod_module (X1:((B#D->A)->bool)group#
                              (A->((B#D->A)->bool)->((B#D->A)->bool)))
                         (X2:((C#D->A)->bool)group#
                              (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
        `(ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool)) o
         (u1:((B#D->A)->bool)->(((B#C)#D->A)->bool))`;
        `\s:(B#D->A)->bool.
           s,group_id(FST(X2:((C#D->A)->bool)group#
                              (A->((C#D->A)->bool)->((C#D->A)->bool))))`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ);
      MP_TAC(ISPECL
       [`r:A ring`; `H:C group`; `f:A->C->C`; `P:D group`; `g:A->D->D`;
        `FST(prod_module (X1:((B#D->A)->bool)group#
                              (A->((B#D->A)->bool)->((B#D->A)->bool)))
                         (X2:((C#D->A)->bool)group#
                              (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
        `SND(prod_module (X1:((B#D->A)->bool)group#
                              (A->((B#D->A)->bool)->((B#D->A)->bool)))
                         (X2:((C#D->A)->bool)group#
                              (A->((C#D->A)->bool)->((C#D->A)->bool))))`;
        `(ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool)) o
         (u2:((C#D->A)->bool)->(((B#C)#D->A)->bool))`;
        `\t:(C#D->A)->bool.
           group_id(FST(X1:((B#D->A)->bool)group#
                           (A->((B#D->A)->bool)->((B#D->A)->bool)))),t`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ)] THEN
    ASM_REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_PROD_MODULE; GROUP_ID] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) =
      `ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool)`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) =
      `u1:((B#D->A)->bool)->(((B#C)#D->A)->bool)`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> rand(concl th) =
      `u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)`)) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(prod_module
                (X1:((B#D->A)->bool)group#
                    (A->((B#D->A)->bool)->((B#D->A)->bool)))
                (X2:((C#D->A)->bool)group#
                    (A->((C#D->A)->bool)->((C#D->A)->bool)))))
        ==> (ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool))
             (group_mul (FST(X0:(((B#C)#D->A)->bool)group#
                       (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool))))
               ((u1:((B#D->A)->bool)->(((B#C)#D->A)->bool)) (FST w))
               ((u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)) (SND w))) = w`
  ASSUME_TAC THENL
   [REWRITE_TAC[PROD_MODULE_ALT; FST; SND; PROD_GROUP; FORALL_PAIR_THM;
                IN_CROSS] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[PROD_MODULE_ALT; FST; SND; PROD_GROUP] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(X0:(((B#C)#D->A)->bool)group#
                       (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool))))
        ==> group_mul (FST X0)
             ((u1:((B#D->A)->bool)->(((B#C)#D->A)->bool))
              (FST((ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool))
                   w)))
             ((u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)) (SND(ph w))) = w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
      `SND(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C))`;
      `P:D group`; `g:A->D->D`;
      `FST(X0:(((B#C)#D->A)->bool)group#
               (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool)))`;
      `SND(X0:(((B#C)#D->A)->bool)group#
               (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool)))`;
      `(\w. group_mul (FST(X0:(((B#C)#D->A)->bool)group#
                       (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool))))
             ((u1:((B#D->A)->bool)->(((B#C)#D->A)->bool)) (FST w))
             ((u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)) (SND w))) o
       (ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool))`;
      `\w:((B#C)#D->A)->bool. w`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
    ASM_REWRITE_TAC[PAIR; o_THM; MODULE_HOMOMORPHISM_ID] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PROD_GROUP; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:C`; `z:D`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(t0:B#C->D->((B#C)#D->A)->bool)
      (group_mul (FST(prod_module (G:B group,e:A->B->B) (H:C group,f:A->C->C)))
                 (x,group_id H) (group_id G,y)) z` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[PROD_GROUP; IN_CROSS] THEN ASM_SIMP_TAC[GROUP_ID];
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[PROD_GROUP] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `X0:(((B#C)#D->A)->bool)group#
        (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool))`;
    `prod_module (X1:((B#D->A)->bool)group#
                     (A->((B#D->A)->bool)->((B#D->A)->bool)))
                 (X2:((C#D->A)->bool)group#
                     (A->((C#D->A)->bool)->((C#D->A)->bool)))`;
    `ph:(((B#C)#D->A)->bool)->((B#D->A)->bool)#((C#D->A)->bool)`;
    `\w. group_mul (FST(X0:(((B#C)#D->A)->bool)group#
                       (A->(((B#C)#D->A)->bool)->(((B#C)#D->A)->bool))))
          ((u1:((B#D->A)->bool)->(((B#C)#D->A)->bool)) (FST w))
          ((u2:((C#D->A)->bool)->(((B#C)#D->A)->bool)) (SND w))`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_SIMP_TAC[]);;

let ISOMORPHIC_TENSOR_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (tensor_module r (prod_module M N,P),
              prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_PROD_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* Tensoring with r/j: (r/j) (x) M is isomorphic to M/jM, by [a] (x) x |->   *)
(* [a x], with inverse [x] |-> [1] (x) x.                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_QUOTIENT_RING_MODULE = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ ring_ideal r j
        ==> module_isomorphism r
             (tensor_module r (quotient_module (ring_module r) j,(G,e)),
              quotient_module (G,e)
               (module_ideal_product r (G,e) j (group_carrier G)))
             (tensor_lift r (quotient_module (ring_module r) j,(G,e))
               (quotient_module (G,e)
                 (module_ideal_product r (G,e) j (group_carrier G)))
               (\c x. group_setmul G
                       (module_ideal_product r (G,e) j (group_carrier G))
                       (IMAGE (\a. e a x) c)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = module_ideal_product r (G:B group,e:A->B->B) j (group_carrier G)` THEN
  SUBGOAL_THEN
   `FST(quotient_module (ring_module r) (j:A->bool)) =
    quotient_group (ring_additive_group r) j /\
    SND(quotient_module (ring_module r) (j:A->bool)) =
    (\a c. group_setmul (ring_additive_group r) j (IMAGE (ring_mul r a) c))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[QUOTIENT_MODULE_ALT; ring_module]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:B group,e:A->B->B) n` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->bool) normal_subgroup_of ring_additive_group r /\
    (n:B->bool) normal_subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_RING_ADDITIVE_GROUP;
                  RING_IDEAL_IMP_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `j:A->bool`] QUOTIENT_MODULE_SMUL) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `j:A->bool`]
                MODULE_IDEAL_PRODUCT_RIGHT_COSET_SMUL) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE;
                  SUBMODULE_RING_MODULE; RING_ADDITIVE_GROUP] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r
     (quotient_module (ring_module r) (j:A->bool),(G:B group,e:A->B->B),
      quotient_module (G,e) n)
     (\c x. group_setmul G n (IMAGE (\a. e a x) c))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(quotient_module (ring_module r) (j:A->bool))`;
      `SND(quotient_module (ring_module r) (j:A->bool))`;
      `G:B group`; `e:A->B->B`;
      `FST(quotient_module (G:B group,e:A->B->B) n)`;
      `SND(quotient_module (G:B group,e:A->B->B) n)`;
      `\c x. group_setmul G n (IMAGE (\a. (e:A->B->B) a x) c)`]
     MODULE_BILINEAR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[quotient_module] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[GSYM RING_ADDITIVE_GROUP] THEN
    MODULE_ASM_SIMP_TAC[QUOTIENT_GROUP_MUL; RING_ADDITIVE_GROUP; RING_ADD;
                        RING_MUL] THEN
    MODULE_ASM_SIMP_TAC[GROUP_SETMUL_RIGHT_COSET; RING_ADDITIVE_GROUP;
                        RING_ADD; GROUP_MUL] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(e:A->B->B) x y` THEN
      MODULE_ASM_SIMP_TAC[];
      AP_TERM_TAC THEN
      FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(quotient_module (ring_module r) (j:A->bool))`;
    `SND(quotient_module (ring_module r) (j:A->bool))`;
    `G:B group`; `e:A->B->B`;
    `FST(quotient_module (G:B group,e:A->B->B) n)`;
    `SND(quotient_module (G:B group,e:A->B->B) n)`;
    `\c x. group_setmul G n (IMAGE (\a. (e:A->B->B) a x) c)`]
   TENSOR_LIFT) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(quotient_module (ring_module r) (j:A->bool))`;
    `SND(quotient_module (ring_module r) (j:A->bool))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(quotient_module (ring_module r) (j:A->bool))`;
    `SND(quotient_module (ring_module r) (j:A->bool))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_ZERO) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `quotient_module (ring_module r) (j:A->bool)`;
    `(G:B group,e:A->B->B)`] MODULE_BILINEAR_MODULE_TENSOR) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_module (ring_module r) (j:A->bool)`;
    `(G:B group,e:A->B->B)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_module(r:A ring)`; `j:A->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; SUBMODULE_RING_MODULE; PAIR] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT; FST] THEN
  ABBREV_TAC
   `X = tensor_module r (quotient_module (ring_module r) (j:A->bool),
                         (G:B group,e:A->B->B))` THEN
  ABBREV_TAC
   `tm = module_tensor r (quotient_module (ring_module r) (j:A->bool),
                          (G:B group,e:A->B->B))` THEN
  ABBREV_TAC
   `ph = tensor_lift r (quotient_module (ring_module r) (j:A->bool),
                        (G:B group,e:A->B->B))
          (quotient_module (G,e) n)
          (\c x. group_setmul G n (IMAGE (\a. e a x) c))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `right_coset (ring_additive_group r) j (ring_1 r) IN
    group_carrier(quotient_group (ring_additive_group r) (j:A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r ((G:B group,e:A->B->B),X)
      ((tm:(A->bool)->B->(((A->bool)#B)->A)->bool)
       (right_coset (ring_additive_group r) j (ring_1 r)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier r /\ x IN group_carrier G
          ==> (tm:(A->bool)->B->(((A->bool)#B)->A)->bool)
               (right_coset (ring_additive_group r) j (ring_1 r))
               ((e:A->B->B) a x) =
              tm (right_coset (ring_additive_group r) j a) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `(tm:(A->bool)->B->(((A->bool)#B)->A)->bool)
      (group_setmul (ring_additive_group r) j
        (IMAGE (ring_mul r a) (right_coset (ring_additive_group r) j
                                           (ring_1 r)))) x` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[RING_1; RING_MUL_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n SUBSET group_kernel (G:B group,FST(X:(((A->bool)#B->A)->bool)group#
                  (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool))))
      ((tm:(A->bool)->B->(((A->bool)#B)->A)->bool)
       (right_coset (ring_additive_group r) j (ring_1 r)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`;
        `FST(X:(((A->bool)#B->A)->bool)group#
               (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool)))`;
        `SND(X:(((A->bool)#B->A)->bool)group#
               (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool)))`;
        `(tm:(A->bool)->B->(((A->bool)#B)->A)->bool)
         (right_coset (ring_additive_group r) j (ring_1 r))`]
       SUBMODULE_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[PAIR];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
      MODULE_ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `right_coset (ring_additive_group r) j (a:A) =
                    group_id(quotient_group (ring_additive_group r) j)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP;
                     RING_IDEAL_IMP_SUBGROUP; RING_ADDITIVE_GROUP];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`;
    `FST(X:(((A->bool)#B->A)->bool)group#
           (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool)))`;
    `SND(X:(((A->bool)#B->A)->bool)group#
           (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool)))`;
    `(tm:(A->bool)->B->(((A->bool)#B)->A)->bool)
     (right_coset (ring_additive_group r) j (ring_1 r))`]
   QUOTIENT_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:(B->bool)->(((A->bool)#B->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `X:(((A->bool)#B->A)->bool)group#
       (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool))`;
    `quotient_module (G:B group,e:A->B->B) n`;
    `ph:(((A->bool)#B->A)->bool)->(B->bool)`;
    `ps:(B->bool)->(((A->bool)#B->A)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[quotient_module; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    MODULE_ASM_SIMP_TAC[RING_1]] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(quotient_module (ring_module r) (j:A->bool))`;
    `SND(quotient_module (ring_module r) (j:A->bool))`;
    `G:B group`; `e:A->B->B`;
    `FST(X:(((A->bool)#B->A)->bool)group#
           (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool)))`;
    `SND(X:(((A->bool)#B->A)->bool)group#
           (A->(((A->bool)#B->A)->bool)->(((A->bool)#B->A)->bool)))`;
    `(ps:(B->bool)->(((A->bool)#B->A)->bool)) o
     (ph:(((A->bool)#B->A)->bool)->(B->bool))`;
    `\w:((A->bool)#B->A)->bool. w`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ASM_REWRITE_TAC[PAIR; o_THM; MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; RING_ADDITIVE_GROUP; IMP_CONJ;
               RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[GSYM RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN MODULE_ASM_SIMP_TAC[RING_ADDITIVE_GROUP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_ADDITIVE_GROUP]) THEN
  MODULE_ASM_SIMP_TAC[]);;

let ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE = prove
 (`!r G (e:A->B->B) j.
        module r (G,e) /\ ring_ideal r j
        ==> isomorphic_module r
             (tensor_module r (quotient_module (ring_module r) j,(G,e)),
              quotient_module (G,e)
               (module_ideal_product r (G,e) j (group_carrier G)))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_QUOTIENT_RING_MODULE]);;

(* ------------------------------------------------------------------------- *)
(* The ring is also a right unit: M (x) r is isomorphic to M.                *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_TENSOR_RING_MODULE_RIGHT = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> isomorphic_module r (tensor_module r (M,ring_module r),M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r ((G:B group,e:A->B->B),ring_module r)`;
    `tensor_module r (ring_module r,(G:B group,e:A->B->B))`;
    `(G:B group,e:A->B->B)`] ISOMORPHIC_MODULE_TRANS) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[ISOMORPHIC_TENSOR_RING_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`;
                 `(ring_additive_group r:A group,ring_mul r:A->A->A)`]
                ISOMORPHIC_TENSOR_MODULE_SYM) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Towards right exactness: tensoring with a module preserves surjections,   *)
(* and (v (x) 1) o (u (x) 1) is zero when v o u is zero.                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_EPIMORPHISM_TENSOR_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module_epimorphism r (M,M') u /\ module_epimorphism r (N,N') v
        ==> module_epimorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[module_epimorphism; group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
    `G':D group`; `e':A->D->D`; `H':E group`; `f':A->E->E`;
    `u:B->D`; `v:C->E`] TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w = tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
          ((G':D group,e':A->D->D),(H':E group,f':A->E->E)) u v` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    SIMP_TAC[group_homomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G':D group`; `e':A->D->D`; `H':E group`;
                 `f':A->E->E`] MODULE_SPAN_MODULE_TENSOR) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
    `SND(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
    `{module_tensor r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)) x y |
      x,y | x IN group_carrier G' /\ y IN group_carrier H'}`;
    `IMAGE (w:((B#C->A)->bool)->((D#E->A)->bool))
           (group_carrier(FST(tensor_module r ((G,e),(H,f)))))`]
   MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
      `SND(tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)))`;
      `FST(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
      `SND(tensor_module r ((G':D group,e':A->D->D),(H':E group,f':A->E->E)))`;
      `w:((B#C->A)->bool)->((D#E->A)->bool)`]
     SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE; group_image];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:((D#E->A)->bool)->bool) SUBSET t ==> c INTER s SUBSET t`) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
  MAP_EVERY X_GEN_TAC [`x':D`; `y':E`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x. x IN group_carrier G /\ (u:B->D) x = x'` STRIP_ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?y. y IN group_carrier H /\ (v:C->E) y = y'` STRIP_ASSUME_TAC
  THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `module_tensor r ((G:B group,e:A->B->B),(H:C group,f:A->C->C)) x y` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`] MODULE_TENSOR_BILINEAR) THEN
  ASM_SIMP_TAC[]);;

let TENSOR_MODULE_MAP_COMPOSE_ZERO = prove
 (`!r G1 (e1:A->B->B) G2 (e2:A->C->C) G3 (e3:A->D->D) H (f:A->E->E) u v.
        module r (G1,e1) /\ module r (G2,e2) /\ module r (G3,e3) /\
        module r (H,f) /\
        module_homomorphism r ((G1,e1),(G2,e2)) u /\
        module_homomorphism r ((G2,e2),(G3,e3)) v /\
        (!x. x IN group_carrier G1 ==> v(u x) = group_id G3)
        ==> !w. w IN group_carrier(FST(tensor_module r ((G1,e1),(H,f))))
                ==> tensor_module_map r ((G2,e2),(H,f)) ((G3,e3),(H,f))
                                      v (\z. z)
                     (tensor_module_map r ((G1,e1),(H,f)) ((G2,e2),(H,f))
                                        u (\z. z) w) =
                    group_id(FST(tensor_module r ((G3,e3),(H,f))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier G1 ==> (u:B->C) x IN group_carrier G2`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H:E group`; `f:A->E->E`;
    `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
    `u:B->C`; `\z:E. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
    `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`;
    `v:C->D`; `\z:E. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G3:D group`; `e3:A->D->D`; `H:E group`;
                 `f:A->E->E`] MODULE_TENSOR_ZERO) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  ABBREV_TAC
   `m1 = tensor_module_map r ((G1:B group,e1:A->B->B),(H:E group,f:A->E->E))
          ((G2:C group,e2:A->C->C),(H,f)) u (\z. z)` THEN
  ABBREV_TAC
   `m2 = tensor_module_map r ((G2:C group,e2:A->C->C),(H:E group,f:A->E->E))
          ((G3:D group,e3:A->D->D),(H,f)) v (\z. z)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H:E group`; `f:A->E->E`;
    `FST(tensor_module r ((G3:D group,e3:A->D->D),(H:E group,f:A->E->E)))`;
    `SND(tensor_module r ((G3:D group,e3:A->D->D),(H:E group,f:A->E->E)))`;
    `(m2:((C#E->A)->bool)->((D#E->A)->bool)) o
     (m1:((B#E->A)->bool)->((C#E->A)->bool))`;
    `\w:(B#E->A)->bool.
       group_id(FST(tensor_module r ((G3:D group,e3:A->D->D),
                                     (H:E group,f:A->E->E))))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[PAIR; o_THM; MODULE_TENSOR_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ZERO; MODULE_TENSOR_MODULE] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Right exactness: if M1 -u-> M2 -v-> M3 -> 0 is exact then so is           *)
(* M1 (x) N -> M2 (x) N -> M3 (x) N -> 0. The kernel of v (x) 1 lies in the  *)
(* image I of u (x) 1 because y (x) z |-> [x (x) z], for any x with v x = y, *)
(* is a well-defined bilinear map into (M2 (x) N)/I.                         *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_MAP_KERNEL_SUBSET = prove
 (`!r G1 (e1:A->B->B) G2 (e2:A->C->C) G3 (e3:A->D->D) H (f:A->E->E) u v.
        module r (G1,e1) /\ module r (G2,e2) /\ module r (G3,e3) /\
        module r (H,f) /\
        module_homomorphism r ((G1,e1),(G2,e2)) u /\
        module_epimorphism r ((G2,e2),(G3,e3)) v /\
        group_kernel (G2,G3) v SUBSET group_image (G1,G2) u
        ==> group_kernel (FST(tensor_module r ((G2,e2),(H,f))),
                          FST(tensor_module r ((G3,e3),(H,f))))
              (tensor_module_map r ((G2,e2),(H,f)) ((G3,e3),(H,f)) v (\z. z))
            SUBSET
            group_image (FST(tensor_module r ((G1,e1),(H,f))),
                         FST(tensor_module r ((G2,e2),(H,f))))
              (tensor_module_map r ((G1,e1),(H,f)) ((G2,e2),(H,f))
                                 u (\z. z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_epimorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G1 ==> (u:B->C) x IN group_carrier G2) /\
    (!x. x IN group_carrier G2 ==> (v:C->D) x IN group_carrier G3) /\
    (!x x'. x IN group_carrier G2 /\ x' IN group_carrier G2
            ==> v(group_div G2 x x') = group_div G3 (v x) (v x'))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism]) THEN
    ASM_SMT_TAC[group_homomorphism; GROUP_HOMOMORPHISM_DIV; SUBSET;
                  FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H:E group`; `f:A->E->E`;
    `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
    `u:B->C`; `\z:E. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
    `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`;
    `v:C->D`; `\z:E. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G2:C group`; `e2:A->C->C`; `H:E group`;
                 `f:A->E->E`] MODULE_TENSOR_BILINEAR) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G2:C group,e2:A->C->C)`; `(H:E group,f:A->E->E)`]
                MODULE_BILINEAR_MODULE_TENSOR) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`;
                 `(H:E group,f:A->E->E)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G2:C group,e2:A->C->C)`;
                 `(H:E group,f:A->E->E)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G3:D group,e3:A->D->D)`;
                 `(H:E group,f:A->E->E)`] MODULE_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; MODULE_BILINEAR_ALT; FST] THEN
  ABBREV_TAC
   `X1 = tensor_module r ((G1:B group,e1:A->B->B),(H:E group,f:A->E->E))` THEN
  ABBREV_TAC
   `X2 = tensor_module r ((G2:C group,e2:A->C->C),(H:E group,f:A->E->E))` THEN
  ABBREV_TAC
   `X3 = tensor_module r ((G3:D group,e3:A->D->D),(H:E group,f:A->E->E))` THEN
  ABBREV_TAC
   `tm1 = module_tensor r ((G1:B group,e1:A->B->B),(H:E group,f:A->E->E))` THEN
  ABBREV_TAC
   `tm2 = module_tensor r ((G2:C group,e2:A->C->C),(H:E group,f:A->E->E))` THEN
  ABBREV_TAC
   `tm3 = module_tensor r ((G3:D group,e3:A->D->D),(H:E group,f:A->E->E))` THEN
  ABBREV_TAC
   `m1 = tensor_module_map r ((G1:B group,e1:A->B->B),(H:E group,f:A->E->E))
          ((G2:C group,e2:A->C->C),(H,f)) u (\z. z)` THEN
  ABBREV_TAC
   `m2 = tensor_module_map r ((G2:C group,e2:A->C->C),(H:E group,f:A->E->E))
          ((G3:D group,e3:A->D->D),(H,f)) v (\z. z)` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[group_image] THEN
  ABBREV_TAC
   `Im' = IMAGE (m1:((B#E->A)->bool)->((C#E->A)->bool))
              (group_carrier(FST(X1:((B#E->A)->bool)group#
                              (A->((B#E->A)->bool)->((B#E->A)->bool)))))` THEN
  SUBGOAL_THEN
   `submodule r (FST(X2:((C#E->A)->bool)group#
                       (A->((C#E->A)->bool)->((C#E->A)->bool))),SND X2) Im'`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(X1:((B#E->A)->bool)group#(A->((B#E->A)->bool)->((B#E->A)->bool)))`;
      `SND(X1:((B#E->A)->bool)group#(A->((B#E->A)->bool)->((B#E->A)->bool)))`;
      `FST(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
      `SND(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
      `m1:((B#E->A)->bool)->((C#E->A)->bool)`] SUBMODULE_GROUP_IMAGE) THEN
    ASM_REWRITE_TAC[PAIR; group_image];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Im':((C#E->A)->bool)->bool) normal_subgroup_of
    FST(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP; PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x x' z. x IN group_carrier G2 /\ x' IN group_carrier G2 /\
             z IN group_carrier H /\ (v:C->D) x = v x'
             ==> right_coset (FST(X2:((C#E->A)->bool)group#
                                 (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'
                  ((tm2:C->E->((C#E->A)->bool)) x z) =
                 right_coset (FST X2) Im' (tm2 x' z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_div G2 x x' IN group_image (G1,G2) (u:B->C)`
    MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_SIMP_TAC[group_kernel; IN_ELIM_THM; GROUP_DIV; GROUP_DIV_REFL];
      REWRITE_TAC[group_image; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x1:B` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
     [`FST(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
      `Im':((C#E->A)->bool)->bool`;
      `(tm2:C->E->((C#E->A)->bool)) x z`; `(tm2:C->E->((C#E->A)->bool)) x' z`]
     RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:E` o
      check (can (find_term ((=)
       `module_homomorphism (r:A ring) ((G2:C group,e2:A->C->C),
          (X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool))))`))
             o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    EXPAND_TAC "Im'" THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(tm1:B->E->((B#E->A)->bool)) x1 z` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H:E group`;
                   `f:A->E->E`] MODULE_TENSOR_BILINEAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `sg = \y:D. @x:C. x IN group_carrier G2 /\ (v:C->D) x = y` THEN
  SUBGOAL_THEN
   `!x:C. x IN group_carrier G2
          ==> (sg:D->C) (v x) IN group_carrier G2 /\ v (sg (v x)) = v x`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "sg" THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier G2 /\ z IN group_carrier H
          ==> right_coset (FST(X2:((C#E->A)->bool)group#
                                 (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'
                ((tm2:C->E->((C#E->A)->bool)) ((sg:D->C) (v x)) z) =
              right_coset (FST X2) Im' (tm2 x z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x x'. x IN group_carrier G2 /\ x' IN group_carrier G2
            ==> group_mul G3 ((v:C->D) x) (v x') = v(group_mul G2 x x')) /\
    (!a x. a IN ring_carrier r /\ x IN group_carrier G2
           ==> (e3:A->D->D) a ((v:C->D) x) = v((e2:A->C->C) a x))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `module_homomorphism (r:A ring)
                    ((G2:C group,e2:A->C->C),(G3:D group,e3:A->D->D))
                    (v:C->D)`) THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G2:C group`; `e2:A->C->C`] MODULE_SMUL) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
    `SND(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
    `Im':((C#E->A)->bool)->bool`] QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(X2:((C#E->A)->bool)group#
                               (A->((C#E->A)->bool)->((C#E->A)->bool))))
        ==> right_coset (FST X2) Im' w IN
            group_carrier(quotient_group (FST X2) Im')`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `b = \y z. right_coset (FST(X2:((C#E->A)->bool)group#
                                 (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'
                ((tm2:C->E->((C#E->A)->bool)) ((sg:D->C) y) z)` THEN
  SUBGOAL_THEN
   `!x z. x IN group_carrier G2 /\ z IN group_carrier H
          ==> (b:D->E->((C#E->A)->bool)->bool) ((v:C->D) x) z =
              right_coset (FST(X2:((C#E->A)->bool)group#
                                 (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'
                ((tm2:C->E->((C#E->A)->bool)) x z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "b" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear r ((G3,e3),(H,f),
      (quotient_group (FST(X2:((C#E->A)->bool)group#
                              (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im',
       (\a c. group_setmul (FST X2) Im' (IMAGE (SND X2 a) c))))
     (b:D->E->((C#E->A)->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR] THEN
    REWRITE_TAC[SYM(ASSUME
     `IMAGE (v:C->D) (group_carrier G2) = group_carrier G3`)] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL [`r:A ring`; `H:E group`; `f:A->E->E`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_MUL];
    ALL_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[PAIR] (ASSUME
   `submodule r
     (FST(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool))),
      SND X2) Im'`)) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool))`;
    `Im':((C#E->A)->bool)->bool`] MODULE_QUOTIENT_MODULE) THEN
  ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`;
    `quotient_group (FST(X2:((C#E->A)->bool)group#
                            (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'`;
    `\a c. group_setmul (FST(X2:((C#E->A)->bool)group#
                                (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'
                        (IMAGE (SND X2 a) c)`;
    `b:D->E->((C#E->A)->bool)->bool`] TENSOR_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `psi0 = tensor_lift r ((G3:D group,e3:A->D->D),(H:E group,f:A->E->E))
            (quotient_group (FST(X2:((C#E->A)->bool)group#
                              (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im',
             (\a c. group_setmul (FST X2) Im' (IMAGE (SND X2 a) c)))
            (b:D->E->((C#E->A)->bool)->bool)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(X2:((C#E->A)->bool)group#
                               (A->((C#E->A)->bool)->((C#E->A)->bool))))
        ==> ((psi0:((D#E->A)->bool)->((C#E->A)->bool)->bool) o
             (m2:((C#E->A)->bool)->((D#E->A)->bool))) w =
            right_coset (FST X2) Im' w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
      `quotient_group (FST(X2:((C#E->A)->bool)group#
                              (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'`;
      `\a c. group_setmul (FST(X2:((C#E->A)->bool)group#
                                  (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'
                          (IMAGE (SND X2 a) c)`;
      `(psi0:((D#E->A)->bool)->((C#E->A)->bool)->bool) o
       (m2:((C#E->A)->bool)->((D#E->A)->bool))`;
      `right_coset (FST(X2:((C#E->A)->bool)group#
                           (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im'`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `X3:((D#E->A)->bool)group#(A->((D#E->A)->bool)->((D#E->A)->bool))` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`r:A ring`;
        `FST(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
        `SND(X2:((C#E->A)->bool)group#(A->((C#E->A)->bool)->((C#E->A)->bool)))`;
        `Im':((C#E->A)->bool)->bool`] MODULE_EPIMORPHISM_RIGHT_COSET) THEN
      REWRITE_TAC[quotient_module; PAIR] THEN
      ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; group_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `w:(C#E->A)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `right_coset (FST(X2:((C#E->A)->bool)group#
                        (A->((C#E->A)->bool)->((C#E->A)->bool)))) Im' w = Im'`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w:(C#E->A)->bool` o
      check (free_in `psi0:((D#E->A)->bool)->((C#E->A)->bool)->bool` o concl) o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (free_in `psi0:((D#E->A)->bool)->((C#E->A)->bool)->bool` o
             concl)) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[FST; QUOTIENT_GROUP_ID];
    ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; NORMAL_SUBGROUP_IMP_SUBGROUP]]);;

(* ------------------------------------------------------------------------- *)
(* Right exactness of - (x) N.                                               *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_RIGHT_EXACT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r M3 /\ module r N /\
        module_exactness r (M1,M2,M3) (u,v) /\ module_epimorphism r (M2,M3) v
        ==> module_exactness r
              (tensor_module r (M1,N),tensor_module r (M2,N),
               tensor_module r (M3,N))
              (tensor_module_map r (M1,N) (M2,N) u (\z. z),
               tensor_module_map r (M2,N) (M3,N) v (\z. z)) /\
            module_epimorphism r
              (tensor_module r (M2,N),tensor_module r (M3,N))
              (tensor_module_map r (M2,N) (M3,N) v (\z. z))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[module_exactness] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_epimorphism (r:A ring) ((H:E group,f:A->E->E),(H,f)) (\z. z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[module_epimorphism; group_epimorphism; MODULE_HOMOMORPHISM_ID;
                GROUP_HOMOMORPHISM_ID; IMAGE_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G1 ==> (v:C->D)((u:B->C) x) = group_id G3`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_image (G1,G2) (u:B->C) = group_kernel (G2,G3) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H:E group`; `f:A->E->E`;
    `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
    `u:B->C`; `\z:E. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G2:C group`; `e2:A->C->C`; `H:E group`; `f:A->E->E`;
    `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`;
    `v:C->D`; `\z:E. z`] TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G2:C group,e2:A->C->C)`; `(H:E group,f:A->E->E)`;
    `(G3:D group,e3:A->D->D)`; `(H:E group,f:A->E->E)`;
    `v:C->D`; `\z:E. z`] MODULE_EPIMORPHISM_TENSOR_MODULE_MAP) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`;
    `u:B->C`; `v:C->D`] TENSOR_MODULE_MAP_COMPOSE_ZERO) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G1:B group`; `e1:A->B->B`; `G2:C group`; `e2:A->C->C`;
    `G3:D group`; `e3:A->D->D`; `H:E group`; `f:A->E->E`;
    `u:B->C`; `v:C->D`] TENSOR_MODULE_MAP_KERNEL_SUBSET) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID; SUBSET_REFL] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
  ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1 o check (is_conj o concl)) THEN
  SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Hence (M/N) (x) P is (M (x) P)/image(N (x) P).                            *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_TENSOR_QUOTIENT_MODULE = prove
 (`!r G (e:A->B->B) n H (f:A->C->C).
        module r (G,e) /\ submodule r (G,e) n /\ module r (H,f)
        ==> isomorphic_module r
             (tensor_module r (quotient_module (G,e) n,(H,f)),
              quotient_module (tensor_module r ((G,e),(H,f)))
               (group_image
                 (FST(tensor_module r ((subgroup_generated G n,e),(H,f))),
                  FST(tensor_module r ((G,e),(H,f))))
                 (tensor_module_map r ((subgroup_generated G n,e),(H,f))
                                      ((G,e),(H,f)) (\x. x) (\z. z))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[quotient_module; short_exact_module_sequence] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated G (n:B->bool),e:A->B->B)`;
    `(G:B group,e:A->B->B)`;
    `(quotient_group G (n:B->bool),
      \a c. group_setmul G (n:B->bool) (IMAGE ((e:A->B->B) a) c))`;
    `(H:C group,f:A->C->C)`; `\x:B. x`; `right_coset G (n:B->bool)`]
   TENSOR_MODULE_RIGHT_EXACT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) MP_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`]
                MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `(quotient_group G (n:B->bool),
      (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)))`;
    `(H:C group,f:A->C->C)`] MODULE_TENSOR_MODULE) THEN
  (let gen s t = SPEC_TAC(t,mk_var(s,type_of t)) in
   gen "m" `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
             ((quotient_group G (n:B->bool),
               (\a c. group_setmul G n (IMAGE (e a) c))),(H,f))
             (right_coset G n) (\z. z)` THEN
   gen "M3" `tensor_module r
              ((quotient_group (G:B group) (n:B->bool),
                (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c))),
               (H:C group,f:A->C->C))` THEN
   gen "M2"
    `tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[FIRST_MODULE_EPIMORPHISM_THEOREM] THEN
  MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[SUBMODULE_GROUP_KERNEL; module_epimorphism]);;

(* ------------------------------------------------------------------------- *)
(* General-pair forms of the tensor lemmas, so that the factors of a tensor  *)
(* product can themselves be constructed modules such as tensor products.    *)
(* The distributivity isomorphism (M x N) (x) P = (M (x) P) x (N (x) P) has  *)
(* the expected values on pure tensors (TENSOR_LIFT_PROD_MODULE).            *)
(* ------------------------------------------------------------------------- *)

let TENSOR_LIFT_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b
        ==> module_homomorphism r (tensor_module r (M,N),P)
                                (tensor_lift r (M,N) P b) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> tensor_lift r (M,N) P b (module_tensor r (M,N) x y) =
                       b x y)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; TENSOR_LIFT]);;

let MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) h h'.
        module r P /\
        module_homomorphism r (tensor_module r (M,N),P) h /\
        module_homomorphism r (tensor_module r (M,N),P) h' /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> h(module_tensor r (M,N) x y) =
                   h'(module_tensor r (M,N) x y))
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N))) ==> h z = h' z`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ]);;

let MODULE_BILINEAR_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module_bilinear r (M,N,P) b <=>
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> b x y IN group_carrier(FST P)) /\
        (!x x' y. x IN group_carrier(FST M) /\ x' IN group_carrier(FST M) /\
                  y IN group_carrier(FST N)
                  ==> b (group_mul (FST M) x x') y =
                      group_mul (FST P) (b x y) (b x' y)) /\
        (!x y y'. x IN group_carrier(FST M) /\
                  y IN group_carrier(FST N) /\ y' IN group_carrier(FST N)
                  ==> b x (group_mul (FST N) y y') =
                      group_mul (FST P) (b x y) (b x y')) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                 ==> b (SND M a x) y = SND P a (b x y)) /\
        (!a x y. a IN ring_carrier r /\
                 x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                 ==> b x (SND N a y) = SND P a (b x y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_BILINEAR]);;

let MODULE_TENSOR_BILINEAR_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> module_tensor r (M,N) x y IN
                       group_carrier(FST(tensor_module r (M,N)))) /\
            (!x x' y.
                x IN group_carrier(FST M) /\ x' IN group_carrier(FST M) /\
                y IN group_carrier(FST N)
                ==> module_tensor r (M,N) (group_mul (FST M) x x') y =
                    group_mul (FST(tensor_module r (M,N)))
                     (module_tensor r (M,N) x y)
                     (module_tensor r (M,N) x' y)) /\
            (!x y y'.
                x IN group_carrier(FST M) /\
                y IN group_carrier(FST N) /\ y' IN group_carrier(FST N)
                ==> module_tensor r (M,N) x (group_mul (FST N) y y') =
                    group_mul (FST(tensor_module r (M,N)))
                     (module_tensor r (M,N) x y)
                     (module_tensor r (M,N) x y')) /\
            (!a x y.
                a IN ring_carrier r /\
                x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                ==> module_tensor r (M,N) (SND M a x) y =
                    SND(tensor_module r (M,N)) a
                     (module_tensor r (M,N) x y)) /\
            (!a x y.
                a IN ring_carrier r /\
                x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                ==> module_tensor r (M,N) x (SND N a y) =
                    SND(tensor_module r (M,N)) a
                     (module_tensor r (M,N) x y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND; MODULE_TENSOR_BILINEAR]);;

let MODULE_HOMOMORPHISM_MODULE_TENSOR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (!y. y IN group_carrier(FST N)
                 ==> module_homomorphism r (M,tensor_module r (M,N))
                                         (\x. module_tensor r (M,N) x y)) /\
            (!x. x IN group_carrier(FST M)
                 ==> module_homomorphism r (N,tensor_module r (M,N))
                                         (module_tensor r (M,N) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_BILINEAR_MODULE_TENSOR) THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT]);;

let TENSOR_LIFT_PROD_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> module_isomorphism r
             (tensor_module r (prod_module M N,P),
              prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
             (tensor_lift r (prod_module M N,P)
                (prod_module (tensor_module r (M,P)) (tensor_module r (N,P)))
                (\w z. module_tensor r (M,P) (FST w) z,
                       module_tensor r (N,P) (SND w) z)) /\
            (!w z. w IN group_carrier(FST(prod_module M N)) /\
                   z IN group_carrier(FST P)
                   ==> tensor_lift r (prod_module M N,P)
                        (prod_module (tensor_module r (M,P))
                                     (tensor_module r (N,P)))
                        (\w z. module_tensor r (M,P) (FST w) z,
                               module_tensor r (N,P) (SND w) z)
                        (module_tensor r (prod_module M N,P) w z) =
                       (module_tensor r (M,P) (FST w) z,
                        module_tensor r (N,P) (SND w) z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULE_ISOMORPHISM_TENSOR_PROD_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `prod_module (M:B group#(A->B->B)) (N:C group#(A->C->C))`;
    `P:D group#(A->D->D)`;
    `prod_module (tensor_module r (M:B group#(A->B->B),P:D group#(A->D->D)))
                 (tensor_module r (N:C group#(A->C->C),P))`;
    `\w z. module_tensor r (M:B group#(A->B->B),P:D group#(A->D->D)) (FST w) z,
           module_tensor r (N:C group#(A->C->C),P) (SND w) z`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_PROD_MODULE; MODULE_TENSOR_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `P:D group#(A->D->D)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_BILINEAR_GEN; PROD_MODULE_ALT; PROD_GROUP; FST; SND;
               FORALL_PAIR_THM; IN_CROSS; PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Lifting a family of bilinear maps that depends linearly on a parameter.   *)
(* If c z is bilinear on M x N for each z in P, and linear in z, then        *)
(* (w,z) |-> (lift of c z)(w) is bilinear on (M (x) N) x P.                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_TENSOR_LIFT_PARAM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) c.
        module r M /\ module r N /\ module r P /\ module r Q /\
        (!z. z IN group_carrier(FST P) ==> module_bilinear r (M,N,Q) (c z)) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> module_homomorphism r (P,Q) (\z. c z x y))
        ==> module_bilinear r (tensor_module r (M,N),P,Q)
                            (\w z. tensor_lift r (M,N) Q (c z) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:D group#(A->D->D)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(P:D group#(A->D->D)))
        ==> module_homomorphism r (tensor_module r (M,N),Q)
             (tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
                          (Q:E group#(A->E->E)) (c z)) /\
            (!w. w IN group_carrier(FST(tensor_module r (M,N)))
                 ==> tensor_lift r (M,N) Q (c z) w IN group_carrier(FST Q)) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> tensor_lift r (M,N) Q (c z) (module_tensor r (M,N) x y) =
                       c z x y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                   `Q:E group#(A->E->E)`; `(c:D->B->C->E) z`]
                  TENSOR_LIFT_GEN) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST(N:C group#(A->C->C)))
          ==> (!z z'. z IN group_carrier(FST(P:D group#(A->D->D))) /\
                      z' IN group_carrier(FST P)
                      ==> (c:D->B->C->E) (group_mul (FST P) z z') x y =
                          group_mul (FST(Q:E group#(A->E->E)))
                                    (c z x y) (c z' x y)) /\
              (!a z. a IN ring_carrier r /\ z IN group_carrier(FST P)
                     ==> c (SND P a z) x y = SND Q a (c z x y))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `y:C`]) THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:D` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:(B#C->A)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:D`; `z':D`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `Q:E group#(A->E->E)`;
      `tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
         (Q:E group#(A->E->E))
         ((c:D->B->C->E) (group_mul (FST(P:D group#(A->D->D))) z z'))`;
      `\w. group_mul (FST(Q:E group#(A->E->E)))
             (tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C)) Q
                          ((c:D->B->C->E) z) w)
             (tensor_lift r (M,N) Q (c z') w)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    ASM_SIMP_TAC[GROUP_MUL; MODULE_HOMOMORPHISM_GROUP_MUL_GEN; ETA_AX];
    MAP_EVERY X_GEN_TAC [`a:A`; `z:D`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `Q:E group#(A->E->E)`;
      `tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
         (Q:E group#(A->E->E))
         ((c:D->B->C->E) (SND(P:D group#(A->D->D)) a z))`;
      `SND(Q:E group#(A->E->E)) a o
       tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C)) Q
                   ((c:D->B->C->E) z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    ASM_SIMP_TAC[o_THM] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `Q:E group#(A->E->E)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN];
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* General facts on bilinear maps out of tensor products: bilinearity of a   *)
(* parametrized family of linear maps, equality of bilinear maps and         *)
(* associativity of a bilinear product can all be checked on pure tensors.   *)
(* The multiplication of an r-algebra w is bilinear on                       *)
(* algebra_module (r,w) u.                                                   *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_TENSOR_MODULE_PARAM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
     (Q:E group#(A->E->E)) (R:K group#(A->K->K)) c.
        module r P /\ module r Q /\ module r R /\
        (!u v. u IN group_carrier(FST P) /\ v IN group_carrier(FST Q)
               ==> module_homomorphism r (tensor_module r (M,N),R) (c u v)) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> module_bilinear r (P,Q,R)
                    (\u v. c u v (module_tensor r (M,N) x y)))
        ==> !w. w IN group_carrier(FST(tensor_module r (M,N)))
                ==> module_bilinear r (P,Q,R) (\u v. c u v w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:D group#(A->D->D)`] MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `Q:E group#(A->E->E)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_BILINEAR_GEN]) THEN
  SUBGOAL_THEN
   `!u v w. u IN group_carrier(FST(P:D group#(A->D->D))) /\
            v IN group_carrier(FST(Q:E group#(A->E->E))) /\
            w IN group_carrier(FST(tensor_module r
                   (M:B group#(A->B->B),N:C group#(A->C->C))))
            ==> (c:D->E->((B#C->A)->bool)->K) u v w IN
                group_carrier(FST(R:K group#(A->K->K)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`u:D`; `v:E`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  X_GEN_TAC `w:(B#C->A)->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(w:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
      (M:B group#(A->B->B),N:C group#(A->C->C))))` THEN
  SPEC_TAC(`w:(B#C->A)->bool`,`w:(B#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
  EXISTS_TAC `R:K group#(A->K->K)` THEN
  ASM_SIMP_TAC[GROUP_MUL; MODULE_HOMOMORPHISM_GROUP_MUL_GEN; ETA_AX] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `R:K group#(A->K->K)`; `R:K group#(A->K->K)`]
   MODULE_HOMOMORPHISM_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; ETA_AX]);;

let MODULE_BILINEAR_TENSOR_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) (P:K group#(A->K->K)) f g.
        module r M /\ module r N /\ module r M' /\ module r N' /\ module r P /\
        module_bilinear r (tensor_module r (M,N),tensor_module r (M',N'),P) f /\
        module_bilinear r (tensor_module r (M,N),tensor_module r (M',N'),P) g /\
        (!x y x' y'.
            x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
            x' IN group_carrier(FST M') /\ y' IN group_carrier(FST N')
            ==> f (module_tensor r (M,N) x y) (module_tensor r (M',N') x' y') =
                g (module_tensor r (M,N) x y) (module_tensor r (M',N') x' y'))
        ==> !z w. z IN group_carrier(FST(tensor_module r (M,N))) /\
                  w IN group_carrier(FST(tensor_module r (M',N')))
                  ==> f z w = g z w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_BILINEAR_ALT]) THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          y IN group_carrier(FST(N:C group#(A->C->C)))
          ==> !w. w IN group_carrier(FST(tensor_module r (M',N')))
                  ==> (f:((B#C->A)->bool)->((D#E->A)->bool)->K)
                        (module_tensor r (M,N) x y) w =
                      g (module_tensor r (M,N) x y) w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`; `N':E group#(A->E->E)`;
                   `P:K group#(A->K->K)`;
                   `(f:((B#C->A)->bool)->((D#E->A)->bool)->K)
                      (module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                                     x y)`;
                   `(g:((B#C->A)->bool)->((D#E->A)->bool)->K)
                      (module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                                     x y)`]
                  MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`z:(B#C->A)->bool`; `w:(D#E->A)->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:K group#(A->K->K)`;
                 `\z. (f:((B#C->A)->bool)->((D#E->A)->bool)->K) z w`;
                 `\z. (g:((B#C->A)->bool)->((D#E->A)->bool)->K) z w`]
                MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ASM_SIMP_TAC[]);;

let MODULE_BILINEAR_TENSOR_MODULE_ASSOC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) m.
        module r M /\ module r N /\
        module_bilinear r
         (tensor_module r (M,N),tensor_module r (M,N),tensor_module r (M,N))
         m /\
        (!x y x' y' x'' y''.
            x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
            x' IN group_carrier(FST M) /\ y' IN group_carrier(FST N) /\
            x'' IN group_carrier(FST M) /\ y'' IN group_carrier(FST N)
            ==> m (module_tensor r (M,N) x y)
                  (m (module_tensor r (M,N) x' y')
                     (module_tensor r (M,N) x'' y'')) =
                m (m (module_tensor r (M,N) x y)
                     (module_tensor r (M,N) x' y'))
                  (module_tensor r (M,N) x'' y''))
        ==> !u v w. u IN group_carrier(FST(tensor_module r (M,N))) /\
                    v IN group_carrier(FST(tensor_module r (M,N))) /\
                    w IN group_carrier(FST(tensor_module r (M,N)))
                    ==> m u (m v w) = m (m u v) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_TENSOR_MODULE) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [MODULE_BILINEAR_GEN]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_BILINEAR_ALT]) THEN
  SUBGOAL_THEN
   `!x y x' y'. x IN group_carrier(FST(M:B group#(A->B->B))) /\
                y IN group_carrier(FST(N:C group#(A->C->C))) /\
                x' IN group_carrier(FST M) /\ y' IN group_carrier(FST N)
                ==> !w. w IN group_carrier(FST(tensor_module r (M,N)))
                        ==> m (module_tensor r (M,N) x y)
                              (m (module_tensor r (M,N) x' y') w) =
                            m (m (module_tensor r (M,N) x y)
                                 (module_tensor r (M,N) x' y')) w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))` THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
      `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
      `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
     MODULE_HOMOMORPHISM_COMPOSE) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `\u v. (m:((B#C->A)->bool)->((B#C->A)->bool)->(B#C->A)->bool)
             u (m v w)`;
    `\u v. (m:((B#C->A)->bool)->((B#C->A)->bool)->(B#C->A)->bool)
             (m u v) w`]
   MODULE_BILINEAR_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `\x:(B#C->A)->bool. x`;
        `\v. (m:((B#C->A)->bool)->((B#C->A)->bool)->(B#C->A)->bool) v w`;
        `m:((B#C->A)->bool)->((B#C->A)->bool)->(B#C->A)->bool`]
       MODULE_BILINEAR_COMPOSE) THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID];
      MP_TAC(ISPECL
       [`r:A ring`; `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `m:((B#C->A)->bool)->((B#C->A)->bool)->(B#C->A)->bool`;
        `\u. (m:((B#C->A)->bool)->((B#C->A)->bool)->(B#C->A)->bool) u w`]
       MODULE_HOMOMORPHISM_COMPOSE_BILINEAR) THEN
      ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULE_BILINEAR_ALGEBRA_MODULE_MUL = prove
 (`!r w (u:A->D).
        ring_homomorphism(r,w) u
        ==> module_bilinear r
             (algebra_module (r,w) u,algebra_module (r,w) u,
              algebra_module (r,w) u)
             (ring_mul w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c. c IN ring_carrier r ==> (u:A->D) c IN ring_carrier w`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN; ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[RING_MUL; RING_ADD_LDISTRIB; RING_ADD_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL_AC; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Associativity: (M (x) N) (x) P ~= M (x) (N (x) P), (x (x) y) (x) z |->    *)
(* x (x) (y (x) z). Each direction comes from MODULE_BILINEAR_TENSOR_LIFT_   *)
(* PARAM, and the composites are the identity by a nested EQ argument.       *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_ASSOC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> ?h. module_isomorphism r
                 (tensor_module r (tensor_module r (M,N),P),
                  tensor_module r (M,tensor_module r (N,P))) h /\
                !x y z. x IN group_carrier(FST M) /\
                        y IN group_carrier(FST N) /\
                        z IN group_carrier(FST P)
                        ==> h(module_tensor r (tensor_module r (M,N),P)
                                (module_tensor r (M,N) x y) z) =
                            module_tensor r (M,tensor_module r (N,P)) x
                                (module_tensor r (N,P) y z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN group_carrier(FST P)
         ==> module_bilinear r
              (M,N,tensor_module r (M,tensor_module r (N,P)))
              (\x y. module_tensor r
                      (M:B group#(A->B->B),
                       tensor_module r (N:C group#(A->C->C),
                                        P:D group#(A->D->D)))
                      x (module_tensor r (N,P) y z))) /\
    (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
           ==> module_homomorphism r
                (P,tensor_module r (M,tensor_module r (N,P)))
                (\z. module_tensor r (M,tensor_module r (N,P)) x
                       (module_tensor r (N,P) y z))) /\
    (!x. x IN group_carrier(FST M)
         ==> module_bilinear r
              (N,P,tensor_module r (tensor_module r (M,N),P))
              (\y z. module_tensor r (tensor_module r (M,N),P)
                       (module_tensor r (M,N) x y) z)) /\
    (!y z. y IN group_carrier(FST N) /\ z IN group_carrier(FST P)
           ==> module_homomorphism r
                (M,tensor_module r (tensor_module r (M,N),P))
                (\x. module_tensor r (tensor_module r (M,N),P)
                       (module_tensor r (M,N) x y) z))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_GEN; MODULE_HOMOMORPHISM_GEN;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `P:D group#(A->D->D)`;
    `tensor_module r (M:B group#(A->B->B),
                      tensor_module r (N:C group#(A->C->C),
                                       P:D group#(A->D->D)))`;
    `\z x y. module_tensor r (M:B group#(A->B->B),
                              tensor_module r (N:C group#(A->C->C),
                                               P:D group#(A->D->D)))
                             x (module_tensor r (N,P) y z)`]
   MODULE_BILINEAR_TENSOR_LIFT_PARAM) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
    `M:B group#(A->B->B)`;
    `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)),
                      P:D group#(A->D->D))`;
    `\x y z. module_tensor r (tensor_module r (M:B group#(A->B->B),
                                               N:C group#(A->C->C)),
                              P:D group#(A->D->D))
                             (module_tensor r (M,N) x y) z`]
   MODULE_BILINEAR_TENSOR_LIFT_PARAM) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE o MATCH_MP MODULE_BILINEAR_SWAP) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `fw = tensor_lift r (tensor_module r (M:B group#(A->B->B),
                                         N:C group#(A->C->C)),
                        P:D group#(A->D->D))
          (tensor_module r (M,tensor_module r (N,P)))
          (\w z. tensor_lift r (M,N) (tensor_module r (M,tensor_module r (N,P)))
                  (\x y. module_tensor r (M,tensor_module r (N,P)) x
                           (module_tensor r (N,P) y z)) w)` THEN
  ABBREV_TAC
   `bw = tensor_lift r (M:B group#(A->B->B),
                        tensor_module r (N:C group#(A->C->C),
                                         P:D group#(A->D->D)))
          (tensor_module r (tensor_module r (M,N),P))
          (\x w. tensor_lift r (N,P) (tensor_module r (tensor_module r (M,N),P))
                  (\y z. module_tensor r (tensor_module r (M,N),P)
                           (module_tensor r (M,N) x y) z) w)` THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r (tensor_module r (M,N),P),
      tensor_module r (M,tensor_module r (N,P)))
     (fw:((((B#C->A)->bool)#D->A)->bool)->((B#((C#D->A)->bool)->A)->bool)) /\
    module_homomorphism r
     (tensor_module r (M,tensor_module r (N,P)),
      tensor_module r (tensor_module r (M,N),P))
     (bw:((B#((C#D->A)->bool)->A)->bool)->((((B#C->A)->bool)#D->A)->bool)) /\
    (!x y z. x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
             z IN group_carrier(FST P)
             ==> fw(module_tensor r (tensor_module r (M,N),P)
                     (module_tensor r (M,N) x y) z) =
                 module_tensor r (M,tensor_module r (N,P)) x
                     (module_tensor r (N,P) y z)) /\
    (!x y z. x IN group_carrier(FST M) /\ y IN group_carrier(FST N) /\
             z IN group_carrier(FST P)
             ==> bw(module_tensor r (M,tensor_module r (N,P)) x
                     (module_tensor r (N,P) y z)) =
                 module_tensor r (tensor_module r (M,N),P)
                     (module_tensor r (M,N) x y) z)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["fw"; "bw"] THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; MODULE_TENSOR_MODULE;
                 MODULE_TENSOR_BILINEAR_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (tensor_module r (tensor_module r (M,N),P),
      tensor_module r (tensor_module r (M,N),P))
     ((bw:((B#((C#D->A)->bool)->A)->bool)->((((B#C->A)->bool)#D->A)->bool)) o
      (fw:((((B#C->A)->bool)#D->A)->bool)->((B#((C#D->A)->bool)->A)->bool))) /\
    module_homomorphism r
     (tensor_module r (M,tensor_module r (N,P)),
      tensor_module r (M,tensor_module r (N,P)))
     (fw o bw)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC
       `tensor_module r (M:B group#(A->B->B),
                         tensor_module r (N:C group#(A->C->C),
                                          P:D group#(A->D->D)))`;
      EXISTS_TAC
       `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                          N:C group#(A->C->C)),
                         P:D group#(A->D->D))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                       N:C group#(A->C->C)),
                      P:D group#(A->D->D))`;
    `tensor_module r (M:B group#(A->B->B),
                      tensor_module r (N:C group#(A->C->C),
                                       P:D group#(A->D->D)))`;
    `fw:((((B#C->A)->bool)#D->A)->bool)->((B#((C#D->A)->bool)->A)->bool)`;
    `bw:((B#((C#D->A)->bool)->A)->bool)->((((B#C->A)->bool)#D->A)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`;
        `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
        `P:D group#(A->D->D)`;
        `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                           N:C group#(A->C->C)),
                          P:D group#(A->D->D))`;
        `(bw:((B#((C#D->A)->bool)->A)->bool)->((((B#C->A)->bool)#D->A)->bool)) o
         (fw:((((B#C->A)->bool)#D->A)->bool)->((B#((C#D->A)->bool)->A)->bool))`;
        `\u:((((B#C->A)->bool)#D->A)->bool). u`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_TENSOR_MODULE;
                      MODULE_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `z:D` THEN
      REWRITE_TAC[TAUT `a /\ b ==> c <=> b ==> a ==> c`;
                  RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
        `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                           N:C group#(A->C->C)),
                          P:D group#(A->D->D))`;
        `((bw:((B#((C#D->A)->bool)->A)->bool)->
              ((((B#C->A)->bool)#D->A)->bool)) o fw) o
         (\w. module_tensor r (tensor_module r (M:B group#(A->B->B),
                                                N:C group#(A->C->C)),
                               P:D group#(A->D->D)) w z)`;
        `\w. module_tensor r (tensor_module r (M:B group#(A->B->B),
                                               N:C group#(A->C->C)),
                              P:D group#(A->D->D)) w z`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_TENSOR_BILINEAR_GEN;
                   MODULE_HOMOMORPHISM_MODULE_TENSOR] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_module r (tensor_module r (M:B group#(A->B->B),
                                          N:C group#(A->C->C)),
                         P:D group#(A->D->D))` THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_MODULE_TENSOR];
      MP_TAC(ISPECL
       [`r:A ring`; `M:B group#(A->B->B)`;
        `tensor_module r (N:C group#(A->C->C),P:D group#(A->D->D))`;
        `tensor_module r (M:B group#(A->B->B),
                          tensor_module r (N:C group#(A->C->C),
                                           P:D group#(A->D->D)))`;
        `(fw:((((B#C->A)->bool)#D->A)->bool)->((B#((C#D->A)->bool)->A)->bool)) o
         (bw:((B#((C#D->A)->bool)->A)->bool)->((((B#C->A)->bool)#D->A)->bool))`;
        `\v:((B#((C#D->A)->bool)->A)->bool). v`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      ASM_REWRITE_TAC[o_THM; MODULE_TENSOR_MODULE;
                      MODULE_HOMOMORPHISM_ID] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `x:B` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`;
        `tensor_module r (M:B group#(A->B->B),
                          tensor_module r (N:C group#(A->C->C),
                                           P:D group#(A->D->D)))`;
        `((fw:((((B#C->A)->bool)#D->A)->bool)->
              ((B#((C#D->A)->bool)->A)->bool)) o bw) o
         module_tensor r (M:B group#(A->B->B),
                          tensor_module r (N:C group#(A->C->C),
                                           P:D group#(A->D->D))) x`;
        `module_tensor r (M:B group#(A->B->B),
                          tensor_module r (N:C group#(A->C->C),
                                           P:D group#(A->D->D))) x`]
       MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
      REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_TENSOR_BILINEAR_GEN;
                   MODULE_HOMOMORPHISM_MODULE_TENSOR] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `tensor_module r (M:B group#(A->B->B),
                         tensor_module r (N:C group#(A->C->C),
                                          P:D group#(A->D->D)))` THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_MODULE_TENSOR]];
    STRIP_TAC THEN
    EXISTS_TAC
     `fw:((((B#C->A)->bool)#D->A)->bool)->((B#((C#D->A)->bool)->A)->bool)` THEN
    ASM_REWRITE_TAC[]]);;

let ISOMORPHIC_TENSOR_MODULE_ASSOC = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (tensor_module r (tensor_module r (M,N),P),
              tensor_module r (M,tensor_module r (N,P)))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The lift of a bilinear map is extensional on the tensor product. The      *)
(* bilinearity relations, and so tensor_module, module_tensor and            *)
(* tensor_lift, depend only on the groups and on the scalars on the carriers *)
(* (BILINEAR_RELATIONS_SOURCE_EQ, TENSOR_MODULE_SOURCE_EQ).                  *)
(* ------------------------------------------------------------------------- *)

let TENSOR_LIFT_EXTENSIONAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        tensor_lift r (M,N) P b IN
        EXTENSIONAL (group_carrier(FST(tensor_module r (M,N))))`,
  REWRITE_TAC[FORALL_PAIR_THM; tensor_lift; RESTRICTION_IN_EXTENSIONAL]);;

let BILINEAR_RELATIONS_SOURCE_EQ = prove
 (`!r G (e:A->B->B) e' H (f:A->C->C) f' (P:D group#(A->D->D)) u.
        (!a x. a IN ring_carrier r /\ x IN group_carrier G
               ==> e' a x = e a x) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier H
               ==> f' a y = f a y)
        ==> bilinear_relations r ((G,e'),(H,f'),P) u =
            bilinear_relations r ((G,e),(H,f),P) u`,
  REPLICATE_TAC 7 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[bilinear_relations] THEN
  MATCH_MP_TAC(SET_RULE
   `(c':D->bool) = c /\ d' = d
    ==> a UNION b UNION c' UNION d' = a UNION b UNION c UNION d`) THEN
  CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
   `(!a x y. P a x y ==> (f:A->B->C->D) a x y = g a x y)
    ==> {f a x y | a,x,y | P a x y} = {g a x y | a,x,y | P a x y}`) THEN
  ASM_SIMP_TAC[]);;

let TENSOR_MODULE_SOURCE_EQ = prove
 (`!r (M:B group#(A->B->B)) M' (N:C group#(A->C->C)) N'.
        FST M' = FST M /\ FST N' = FST N /\
        (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
               ==> SND M' a x = SND M a x) /\
        (!a y. a IN ring_carrier r /\ y IN group_carrier(FST N)
               ==> SND N' a y = SND N a y)
        ==> tensor_module r (M',N') = tensor_module r (M,N) /\
            module_tensor r (M',N') = module_tensor r (M,N) /\
            tensor_lift r (M',N') =
            (tensor_lift r (M,N)
             :D group#(A->D->D)->(B->C->D)->((B#C->A)->bool)->D)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `G':B group`; `e':A->B->B`;
    `H:C group`; `f:A->C->C`; `H':C group`; `f':A->C->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `tensor_relations r ((G:B group,e':A->B->B),(H:C group,f':A->C->C)) =
    tensor_relations r ((G,e),(H,f))`
  ASSUME_TAC THENL
   [REWRITE_TAC[tensor_relations] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC BILINEAR_RELATIONS_SOURCE_EQ THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tensor_module; module_tensor; FUN_EQ_THM;
                    FORALL_PAIR_THM; tensor_lift]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor-Hom adjunction: Hom(M (x) N,P) ~= Hom(M,Hom(N,P)), sending h   *)
(* to x |-> (y |-> h(x (x) y)). Its inverse sends g to the lift of g x y.    *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_TENSOR_HOM = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> module_isomorphism r
             (hom_module r (tensor_module r (M,N),P),
              hom_module r (M,hom_module r (N,P)))
             (\h. RESTRICTION (group_carrier(FST M))
                    (\x. RESTRICTION (group_carrier(FST N))
                           (\y. h(module_tensor r (M,N) x y))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `P:D group#(A->D->D)`]
                HOM_MODULE_GEN) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `P:D group#(A->D->D)`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `hom_module r (N:C group#(A->C->C),P:D group#(A->D->D))`]
   HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`] MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (hom_module r (tensor_module r (M,N),P),
      hom_module r (M,hom_module r (N,P)))
     (\h. RESTRICTION (group_carrier(FST M))
            (\x. RESTRICTION (group_carrier(FST N))
                   (\y. (h:((B#C->A)->bool)->D)
                          (module_tensor r (M,N) x y))))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN;
                 RESTRICTION_DEFINED; RESTRICTION_EXTENSION; GROUP_MUL;
                 MODULE_TENSOR_BILINEAR_GEN; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  SUBGOAL_THEN
   `!h h'. h IN group_carrier(FST(hom_module r (tensor_module r (M,N),P))) /\
           h' IN group_carrier(FST(hom_module r (tensor_module r (M,N),P))) /\
           (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                  ==> (h:((B#C->A)->bool)->D) (module_tensor r (M,N) x y) =
                      h' (module_tensor r (M,N) x y))
           ==> h = h'`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC
     `group_carrier(FST(tensor_module r (M:B group#(A->B->B),
                                         N:C group#(A->C->C))))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `P:D group#(A->D->D)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [GROUP_HOMOMORPHISM] o check (is_comb o concl)) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `g:B->C->D` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `module_bilinear r
       (M:B group#(A->B->B),N:C group#(A->C->C),P:D group#(A->D->D))
       (\x y. (g:B->C->D) x y) /\
      g IN EXTENSIONAL (group_carrier(FST M)) /\
      (!x. x IN group_carrier(FST M)
           ==> g x IN EXTENSIONAL (group_carrier(FST N)))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(g:B->C->D) IN
        group_carrier(FST(hom_module r
         (M:B group#(A->B->B),
          hom_module r (N:C group#(A->C->C),P:D group#(A->D->D)))))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
                      SUBSET; FORALL_IN_IMAGE; MODULE_BILINEAR_GEN] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION_DEFINED];
      ALL_TAC] THEN
    EXISTS_TAC
     `tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
                  (P:D group#(A->D->D)) (\x y. (g:B->C->D) x y)` THEN
    ASM_SIMP_TAC[TENSOR_LIFT_GEN; TENSOR_LIFT_EXTENSIONAL; IN_ELIM_THM] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(M:B group#(A->B->B)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(N:C group#(A->C->C)))` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED;
                 TENSOR_LIFT_GEN];
    MAP_EVERY X_GEN_TAC
     [`h:((B#C->A)->bool)->D`; `h':((B#C->A)->bool)->D`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[]]);;

let ISOMORPHIC_TENSOR_HOM_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)).
        module r M /\ module r N /\ module r P
        ==> isomorphic_module r
             (hom_module r (tensor_module r (M,N),P),
              hom_module r (M,hom_module r (N,P)))`,
  REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
  SMT_TAC[MODULE_ISOMORPHISM_TENSOR_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Right exactness in the second factor, N (x) -, transported from the first *)
(* factor along the swap maps x (x) y <-> y (x) x.                           *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_MAP_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module_homomorphism r (M,M') u /\ module_homomorphism r (N,N') v
        ==> module_homomorphism r
             (tensor_module r (M,N),tensor_module r (M',N'))
             (tensor_module_map r (M,N) (M',N') u v) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> tensor_module_map r (M,N) (M',N') u v
                        (module_tensor r (M,N) x y) =
                       module_tensor r (M',N') (u x) (v y))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; TENSOR_MODULE_MAP]);;

let TENSOR_LIFT_IN_CARRIER = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b w.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b /\
        w IN group_carrier(FST(tensor_module r (M,N)))
        ==> tensor_lift r (M,N) P b w IN group_carrier(FST P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `b:B->C->D`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]);;

let TENSOR_LIFT_GROUP_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D)) b.
        module r M /\ module r N /\ module r P /\
        module_bilinear r (M,N,P) b
        ==> tensor_lift r (M,N) P b (group_id(FST(tensor_module r (M,N)))) =
            group_id(FST P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `P:D group#(A->D->D)`; `b:B->C->D`] TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  SIMP_TAC[group_homomorphism]);;

let TENSOR_MODULE_MAP_KERNEL_SUBSET_RIGHT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r M3 /\ module r N /\
        module_homomorphism r (M1,M2) u /\
        module_epimorphism r (M2,M3) v /\
        group_kernel (FST M2,FST M3) v SUBSET group_image (FST M1,FST M2) u
        ==> group_kernel (FST(tensor_module r (N,M2)),
                          FST(tensor_module r (N,M3)))
              (tensor_module_map r (N,M2) (N,M3) (\z. z) v)
            SUBSET
            group_image (FST(tensor_module r (N,M1)),
                         FST(tensor_module r (N,M2)))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(M1:B group#(A->B->B))`; `SND(M1:B group#(A->B->B))`;
    `FST(M2:C group#(A->C->C))`; `SND(M2:C group#(A->C->C))`;
    `FST(M3:D group#(A->D->D))`; `SND(M3:D group#(A->D->D))`;
    `FST(N:E group#(A->E->E))`; `SND(N:E group#(A->E->E))`;
    `u:B->C`; `v:C->D`] TENSOR_MODULE_MAP_KERNEL_SUBSET) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[SUBSET; group_kernel; group_image; IN_ELIM_THM; IN_IMAGE] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [MODULE_EPIMORPHISM_GEN]) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
         ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))) /\
    (!x. x IN group_carrier(FST M2)
         ==> (v:C->D) x IN group_carrier(FST(M3:D group#(A->D->D))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th) THEN
      SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear r (N,M2,tensor_module r (M2,N))
      (\y x. module_tensor r (M2:C group#(A->C->C),N:E group#(A->E->E)) x y) /\
    module_bilinear r (N,M3,tensor_module r (M3,N))
      (\y x. module_tensor r (M3:D group#(A->D->D),N:E group#(A->E->E)) x y) /\
    module_bilinear r (M1,N,tensor_module r (N,M1))
      (\x y. module_tensor r (N:E group#(A->E->E),M1:B group#(A->B->B)) y x) /\
    module_bilinear r (M2,N,tensor_module r (N,M2))
      (\x y. module_tensor r (N:E group#(A->E->E),M2:C group#(A->C->C)) y x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_BILINEAR_SWAP THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_BILINEAR_MODULE_TENSOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r (N:E group#(A->E->E),
                                                M2:C group#(A->C->C))))
        ==> tensor_module_map r (M2,N) (M3:D group#(A->D->D),N) v (\z. z)
             (tensor_lift r (N,M2) (tensor_module r (M2,N))
                (\y x. module_tensor r (M2,N) x y) w) =
            tensor_lift r (N,M3) (tensor_module r (M3,N))
             (\y x. module_tensor r (M3,N) x y)
             (tensor_module_map r (N,M2) (N,M3) (\z. z) v w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `N:E group#(A->E->E)`; `M2:C group#(A->C->C)`;
      `tensor_module r (M3:D group#(A->D->D),N:E group#(A->E->E))`;
      `tensor_module_map r (M2:C group#(A->C->C),N:E group#(A->E->E))
                           (M3:D group#(A->D->D),N) v (\z. z) o
       tensor_lift r (N,M2) (tensor_module r (M2,N))
                   (\y x. module_tensor r (M2,N) x y)`;
      `tensor_lift r (N:E group#(A->E->E),M3:D group#(A->D->D))
                   (tensor_module r (M3,N))
                   (\y x. module_tensor r (M3,N) x y) o
       tensor_module_map r (N,M2:C group#(A->C->C)) (N,M3) (\z. z) v`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
                 MODULE_HOMOMORPHISM_ID; MODULE_TENSOR_BILINEAR_GEN] THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))`;
      EXISTS_TAC
       `tensor_module r (N:E group#(A->E->E),M3:D group#(A->D->D))`] THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
                 MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r (M1:B group#(A->B->B),
                                                N:E group#(A->E->E))))
        ==> tensor_lift r (M2:C group#(A->C->C),N) (tensor_module r (N,M2))
             (\x y. module_tensor r (N,M2) y x)
             (tensor_module_map r (M1,N) (M2,N) u (\z. z) w) =
            tensor_module_map r (N,M1) (N,M2) (\z. z) u
             (tensor_lift r (M1,N) (tensor_module r (N,M1))
               (\x y. module_tensor r (N,M1) y x) w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M1:B group#(A->B->B)`; `N:E group#(A->E->E)`;
      `tensor_module r (N:E group#(A->E->E),M2:C group#(A->C->C))`;
      `tensor_lift r (M2:C group#(A->C->C),N:E group#(A->E->E))
                   (tensor_module r (N,M2))
                   (\x y. module_tensor r (N,M2) y x) o
       tensor_module_map r (M1:B group#(A->B->B),N) (M2,N) u (\z. z)`;
      `tensor_module_map r (N:E group#(A->E->E),M1:B group#(A->B->B))
                           (N,M2:C group#(A->C->C)) (\z. z) u o
       tensor_lift r (M1,N) (tensor_module r (N,M1))
                   (\x y. module_tensor r (N,M1) y x)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
                 MODULE_HOMOMORPHISM_ID; MODULE_TENSOR_BILINEAR_GEN] THEN
    CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
     [EXISTS_TAC `tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))`;
      EXISTS_TAC
       `tensor_module r (N:E group#(A->E->E),M1:B group#(A->B->B))`] THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
                 MODULE_HOMOMORPHISM_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r (N:E group#(A->E->E),
                                                M2:C group#(A->C->C))))
        ==> tensor_lift r (M2,N) (tensor_module r (N,M2))
             (\x y. module_tensor r (N,M2) y x)
             (tensor_lift r (N,M2) (tensor_module r (M2,N))
               (\y x. module_tensor r (M2,N) x y) w) = w`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `N:E group#(A->E->E)`; `M2:C group#(A->C->C)`;
      `tensor_module r (N:E group#(A->E->E),M2:C group#(A->C->C))`;
      `tensor_lift r (M2:C group#(A->C->C),N:E group#(A->E->E))
                   (tensor_module r (N,M2))
                   (\x y. module_tensor r (N,M2) y x) o
       tensor_lift r (N,M2) (tensor_module r (M2,N))
                   (\y x. module_tensor r (M2,N) x y)`;
      `\w:(E#C->A)->bool. w`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN;
                 MODULE_HOMOMORPHISM_ID; MODULE_TENSOR_BILINEAR_GEN] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (M2:C group#(A->C->C),N:E group#(A->E->E))` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN];
    ALL_TAC] THEN
  X_GEN_TAC `w:(E#C->A)->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `tensor_lift r (N:E group#(A->E->E),M2:C group#(A->C->C))
                (tensor_module r (M2,N)) (\y x. module_tensor r (M2,N) x y)
                (w:(E#C->A)->bool)` o
    check (free_in `group_id(FST(tensor_module r (M3:D group#(A->D->D),
                                                  N:E group#(A->E->E))))` o
           concl)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TENSOR_LIFT_IN_CARRIER; TENSOR_LIFT_GROUP_ID;
                 MODULE_TENSOR_MODULE];
    DISCH_THEN(X_CHOOSE_THEN `w1:(B#E->A)->bool` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC
   `tensor_lift r (M1:B group#(A->B->B),N:E group#(A->E->E))
                (tensor_module r (N,M1)) (\x y. module_tensor r (N,M1) y x)
                (w1:(B#E->A)->bool)` THEN
  ASM_SIMP_TAC[TENSOR_LIFT_IN_CARRIER; MODULE_TENSOR_MODULE] THEN
  SUBGOAL_THEN
   `(w:(E#C->A)->bool) =
    tensor_lift r (M2:C group#(A->C->C),N:E group#(A->E->E))
     (tensor_module r (N,M2)) (\x y. module_tensor r (N,M2) y x)
     (tensor_lift r (N,M2) (tensor_module r (M2,N))
       (\y x. module_tensor r (M2,N) x y) w)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]]);;

let MODULE_TENSOR_ZERO_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> (!y. y IN group_carrier(FST N)
                 ==> module_tensor r (M,N) (group_id(FST M)) y =
                     group_id(FST(tensor_module r (M,N)))) /\
            (!x. x IN group_carrier(FST M)
                 ==> module_tensor r (M,N) x (group_id(FST N)) =
                     group_id(FST(tensor_module r (M,N))))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; MODULE_TENSOR_ZERO]);;

let TENSOR_MODULE_RIGHT_EXACT_RIGHT = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (M3:D group#(A->D->D))
     (N:E group#(A->E->E)) u v.
        module r M1 /\ module r M2 /\ module r M3 /\ module r N /\
        module_exactness r (M1,M2,M3) (u,v) /\
        module_epimorphism r (M2,M3) v
        ==> module_exactness r
              (tensor_module r (N,M1),tensor_module r (N,M2),
               tensor_module r (N,M3))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u,
               tensor_module_map r (N,M2) (N,M3) (\z. z) v) /\
            module_epimorphism r
              (tensor_module r (N,M2),tensor_module r (N,M3))
              (tensor_module_map r (N,M2) (N,M3) (\z. z) v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
        ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C))) /\
            (v:C->D)(u x) = group_id(FST(M3:D group#(A->D->D)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_image (FST(M1:B group#(A->B->B)),FST(M2:C group#(A->C->C)))
                  (u:B->C) =
      group_kernel (FST M2,FST(M3:D group#(A->D->D))) (v:C->D)` THEN
    REWRITE_TAC[group_image; group_kernel; EXTENSION; IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
    `M3:D group#(A->D->D)`; `N:E group#(A->E->E)`; `u:B->C`; `v:C->D`]
   TENSOR_MODULE_MAP_KERNEL_SUBSET_RIGHT) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:E group#(A->E->E)`; `M2:C group#(A->C->C)`;
    `N:E group#(A->E->E)`; `M3:D group#(A->D->D)`; `\z:E. z`; `v:C->D`]
   MODULE_EPIMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_ID; IMAGE_ID] THEN
  ASM_SIMP_TAC[TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[group_image; group_kernel; SUBSET; FORALL_IN_IMAGE;
              IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:E group#(A->E->E)`; `M1:B group#(A->B->B)`;
    `tensor_module r (N:E group#(A->E->E),M3:D group#(A->D->D))`;
    `tensor_module_map r (N:E group#(A->E->E),M2:C group#(A->C->C))
                         (N,M3:D group#(A->D->D)) (\z. z) v o
     tensor_module_map r (N,M1:B group#(A->B->B)) (N,M2) (\z. z) u`;
    `\w:(E#B->A)->bool.
       group_id(FST(tensor_module r (N:E group#(A->E->E),
                                     M3:D group#(A->D->D))))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ZERO;
                 TENSOR_MODULE_MAP_GEN; MODULE_HOMOMORPHISM_ID;
                 MODULE_TENSOR_ZERO_GEN] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (N:E group#(A->E->E),M2:C group#(A->C->C))` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_MODULE_MAP_GEN;
                 MODULE_HOMOMORPHISM_ID];
    DISCH_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:E group#(A->E->E)`; `M1:B group#(A->B->B)`;
    `N:E group#(A->E->E)`; `M2:C group#(A->C->C)`; `\z:E. z`; `u:B->C`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
  SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Swapping the factors: u (x) 1 is injective iff 1 (x) u is, since the swap *)
(* maps x (x) y |-> y (x) x carry one to the other.                          *)
(* INJECTIVE_ON_COMMUTING_SQUARE (sets.ml) is the set-level argument.        *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_MAP_SWAP = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (N:D group#(A->D->D)) u.
        module r M1 /\ module r M2 /\ module r N /\
        module_homomorphism r (M1,M2) u
        ==> !w. w IN group_carrier(FST(tensor_module r (M1,N)))
                ==> tensor_lift r (M2,N) (tensor_module r (N,M2))
                      (\x y. module_tensor r (N,M2) y x)
                      (tensor_module_map r (M1,N) (M2,N) u (\z. z) w) =
                    tensor_module_map r (N,M1) (N,M2) (\z. z) u
                      (tensor_lift r (M1,N) (tensor_module r (N,M1))
                         (\x y. module_tensor r (N,M1) y x) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M1:B group#(A->B->B)))
        ==> (u:B->C) x IN group_carrier(FST(M2:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear r (M1,N,tensor_module r (N,M1))
      (\x y. module_tensor r (N:D group#(A->D->D),M1:B group#(A->B->B)) y x) /\
    module_bilinear r (M2,N,tensor_module r (N,M2))
      (\x y. module_tensor r (N:D group#(A->D->D),M2:C group#(A->C->C)) y x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MODULE_BILINEAR_SWAP THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_BILINEAR_MODULE_TENSOR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M1:B group#(A->B->B)`; `N:D group#(A->D->D)`;
    `tensor_module r (N:D group#(A->D->D),M2:C group#(A->C->C))`;
    `tensor_lift r (M2:C group#(A->C->C),N:D group#(A->D->D))
                 (tensor_module r (N,M2))
                 (\x y. module_tensor r (N,M2) y x) o
     tensor_module_map r (M1:B group#(A->B->B),N) (M2,N) u (\z. z)`;
    `tensor_module_map r (N:D group#(A->D->D),M1:B group#(A->B->B))
                         (N,M2:C group#(A->C->C)) (\z. z) u o
     tensor_lift r (M1,N) (tensor_module r (N,M1))
                 (\x y. module_tensor r (N,M1) y x)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID; MODULE_TENSOR_BILINEAR_GEN] THEN
  CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THENL
   [EXISTS_TAC `tensor_module r (M2:C group#(A->C->C),N:D group#(A->D->D))`;
    EXISTS_TAC
     `tensor_module r (N:D group#(A->D->D),M1:B group#(A->B->B))`] THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; TENSOR_LIFT_GEN; TENSOR_MODULE_MAP_GEN;
               MODULE_HOMOMORPHISM_ID]);;

let MODULE_MONOMORPHISM_TENSOR_MODULE_MAP_SWAP = prove
 (`!r (M1:B group#(A->B->B)) (M2:C group#(A->C->C)) (N:D group#(A->D->D)) u.
        module r M1 /\ module r M2 /\ module r N /\
        module_homomorphism r (M1,M2) u
        ==> (module_monomorphism r
              (tensor_module r (M1,N),tensor_module r (M2,N))
              (tensor_module_map r (M1,N) (M2,N) u (\z. z)) <=>
             module_monomorphism r
              (tensor_module r (N,M1),tensor_module r (N,M2))
              (tensor_module_map r (N,M1) (N,M2) (\z. z) u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `M2:C group#(A->C->C)`;
                 `N:D group#(A->D->D)`; `u:B->C`] TENSOR_MODULE_MAP_SWAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N:D group#(A->D->D)`;
                 `M2:C group#(A->C->C)`; `N:D group#(A->D->D)`;
                 `u:B->C`; `\z:D. z`] TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:D group#(A->D->D)`; `M1:B group#(A->B->B)`;
                 `N:D group#(A->D->D)`; `M2:C group#(A->C->C)`;
                 `\z:D. z`; `u:B->C`] TENSOR_MODULE_MAP_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `M1:B group#(A->B->B)`; `N:D group#(A->D->D)`]
                MODULE_ISOMORPHISM_TENSOR_SWAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `M2:C group#(A->C->C)`; `N:D group#(A->D->D)`]
                MODULE_ISOMORPHISM_TENSOR_SWAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN
  MATCH_MP_TAC INJECTIVE_ON_COMMUTING_SQUARE THEN
  MAP_EVERY EXISTS_TAC
   [`tensor_lift r (M1,N) (tensor_module r (N,M1))
       (\x y. module_tensor r (N:D group#(A->D->D),M1:B group#(A->B->B)) y x)`;
    `tensor_lift r (M2,N) (tensor_module r (N,M2))
       (\x y. module_tensor r (N:D group#(A->D->D),M2:C group#(A->C->C)) y x)`;
    `group_carrier(FST(tensor_module r (M2:C group#(A->C->C),
                                        N:D group#(A->D->D))))`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    check (fun th -> can (find_term ((=) `u:B->C`)) (concl th) &&
                     can (find_term ((=) `\z:D. z`)) (rand(concl th)) &&
                     is_comb(rand(concl th)) &&
                     rand(rand(concl th)) = `\z:D. z`)) THEN
  SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Tensor products with free modules: for any N, the map                     *)
(* N (x) r^(k) -> N^(k) with x (x) y |-> (y_i x)_i is injective, since       *)
(* w |-> sum_i w_i (x) e_i is a left inverse.                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_BILINEAR_FREE_MODULE_SUM_MODULE = prove
 (`!r (N:B group#(A->B->B)) (k:K->bool).
        module r N
        ==> module_bilinear r (N,free_module r k,sum_module k (\i. N))
              (\x y. RESTRICTION k (\i. SND N (y i) x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MODULE_BILINEAR_GEN] THEN
  REWRITE_TAC[sum_module; CARRIER_FREE_MODULE; FREE_MODULE_OPERATIONS;
              SUM_GROUP_CLAUSES; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
              FST; SND] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL [SIMP_TAC[RESTRICTION] THEN MODULE_NORM_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i | i IN k /\ ~((y:K->A) i = ring_0 r)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `i:K` THEN ASM_CASES_TAC `(i:K) IN k` THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MODULE_NORM_TAC[];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  SIMP_TAC[RESTRICTION] THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  MODULE_NORM_TAC[]);;

let MODULE_MONOMORPHISM_TENSOR_FREE_MODULE = prove
 (`!r (N:B group#(A->B->B)) (k:K->bool).
        module r N
        ==> module_monomorphism r
             (tensor_module r (N,free_module r k),sum_module k (\i. N))
             (tensor_lift r (N,free_module r k) (sum_module k (\i. N))
                (\x y. RESTRICTION k (\i. SND N (y i) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `N:B group#(A->B->B)`; `k:K->bool`]
                MODULE_BILINEAR_FREE_MODULE_SUM_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `N:B group#(A->B->B)`; `free_module (r:A ring) (k:K->bool)`;
    `sum_module (k:K->bool) (\i. N:B group#(A->B->B))`;
    `\x y. RESTRICTION (k:K->bool)
             (\i. SND (N:B group#(A->B->B)) ((y:K->A) i) (x:B))`]
   TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_SUM_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:K->bool`; `\i:K. (N:B group#(A->B->B))`;
    `FST(tensor_module r (N:B group#(A->B->B),
                          free_module (r:A ring) (k:K->bool)))`;
    `SND(tensor_module r (N:B group#(A->B->B),
                          free_module (r:A ring) (k:K->bool)))`;
    `\(i:K) (x:B). module_tensor (r:A ring)
                   (N:B group#(A->B->B),free_module r k) x
                   (free_module_basis r k i)`]
   MODULE_HOMOMORPHISM_GROUP_SUM) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_MODULE_TENSOR;
               MODULE_FREE_MODULE; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier
              (FST(tensor_module r (N:B group#(A->B->B),
                                    free_module (r:A ring) (k:K->bool))))
        ==> group_sum (FST(tensor_module r (N,free_module r k))) k
             (\i. module_tensor r (N,free_module r k)
                   (tensor_lift r (N,free_module r k) (sum_module k (\i. N))
                      (\x y. RESTRICTION k (\i. SND N (y i) x)) z i)
                   (free_module_basis r k i)) =
            z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `N:B group#(A->B->B)`; `free_module (r:A ring) (k:K->bool)`;
      `tensor_module r (N:B group#(A->B->B),
                        free_module (r:A ring) (k:K->bool))`;
      `(\w. group_sum (FST(tensor_module r (N:B group#(A->B->B),
                                            free_module (r:A ring)
                                              (k:K->bool))))
                      k (\i. module_tensor r (N,free_module r k) (w i)
                                           (free_module_basis r k i))) o
       tensor_lift r (N,free_module r k) (sum_module k (\i. N))
                   (\x y. RESTRICTION k (\i. SND N ((y:K->A) i) (x:B)))`;
      `\z:(B#(K->A)->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `sum_module (k:K->bool) (\i. N:B group#(A->B->B))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:K->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. i IN k ==> (y:K->A) i IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:K->A) IN group_carrier(FST(free_module (r:A ring) (k:K->bool)))` THEN
      SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(tensor_module r (N:B group#(A->B->B),
                                      free_module (r:A ring) (k:K->bool)))) k
        (\i. module_tensor r (N,free_module r k) x
               (SND(free_module r k) ((y:K->A) i)
                   (free_module_basis r k i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; MODULE_TENSOR_BILINEAR_GEN; MODULE_FREE_MODULE;
                   FREE_MODULE_BASIS_IN_FREE_MODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(free_module (r:A ring) (k:K->bool))`;
      `FST(tensor_module r (N:B group#(A->B->B),
                            free_module (r:A ring) (k:K->bool)))`;
      `module_tensor r (N:B group#(A->B->B),free_module (r:A ring) (k:K->bool))
                     x`;
      `k:K->bool`;
      `\i. SND(free_module (r:A ring) (k:K->bool)) ((y:K->A) i)
              (free_module_basis r k i)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FREE_MODULE_EXPANSION; o_DEF] THEN
    ANTS_TAC THENL
     [ASSUME_TAC(ISPECL [`r:A ring`; `k:K->bool`] MODULE_FREE_MODULE) THEN
      ASSUME_TAC(ISPECL [`r:A ring`; `N:B group#(A->B->B)`;
                         `free_module (r:A ring) (k:K->bool)`]
                        MODULE_TENSOR_MODULE) THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`; `SND(free_module (r:A ring) (k:K->bool))`] THEN
        ASM_REWRITE_TAC[PAIR];
        MATCH_MP_TAC MODULE_IMP_ABELIAN_GROUP THEN
        MAP_EVERY EXISTS_TAC
         [`r:A ring`;
          `SND(tensor_module r (N:B group#(A->B->B),
                                free_module (r:A ring) (k:K->bool)))`] THEN
        ASM_REWRITE_TAC[PAIR];
        MATCH_MP_TAC MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN THEN
        EXISTS_TAC `r:A ring` THEN
        ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MODULE_TENSOR];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{i | i IN k /\ ~((y:K->A) i = ring_0 r)}` THEN
        CONJ_TAC THENL
         [UNDISCH_TAC
           `(y:K->A) IN
            group_carrier(FST(free_module (r:A ring) (k:K->bool)))` THEN
          SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
          ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `i:K` THEN
        ASM_CASES_TAC `(i:K) IN k` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_THEN SUBST1_TAC THEN
        MODULE_NORM_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE];
        X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        MODULE_NORM_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_GEN] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC
   [`z:(B#(K->A)->A)->bool`; `z':(B#(K->A)->A)->bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `\w:K->B. group_sum (FST(tensor_module r (N:B group#(A->B->B),
                                            free_module (r:A ring)
                                              (k:K->bool))))
                       k (\i. module_tensor r (N,free_module r k) (w i)
                                            (free_module_basis r k i))` o
    check (is_eq o concl)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Principal ideals: for a nonzero a in a domain, the principal ideal (a)    *)
(* satisfies (a) (x) M ~= M via c (x) y |-> (c/a) y, under which the         *)
(* multiplication map becomes x |-> a x.                                     *)
(* ------------------------------------------------------------------------- *)

let MODULE_TENSOR_PRINCIPAL_IDEAL = prove
 (`!r a (M:B group#(A->B->B)).
        integral_domain r /\ a IN ring_carrier r /\ ~(a = ring_0 r) /\
        module r M
        ==> ?b. module_homomorphism r
                 (tensor_module r
                   ((subgroup_generated (ring_additive_group r)
                                        (ideal_generated r {a}),ring_mul r),M),
                  M) b /\
                (!x. x IN group_carrier(FST M)
                     ==> b(module_tensor r
                            ((subgroup_generated (ring_additive_group r)
                                         (ideal_generated r {a}),ring_mul r),M)
                            a x) = x) /\
                (!z. z IN group_carrier(FST(tensor_module r
                        ((subgroup_generated (ring_additive_group r)
                                        (ideal_generated r {a}),ring_mul r),M)))
                     ==> b z IN group_carrier(FST M) /\
                         module_tensor r
                          ((subgroup_generated (ring_additive_group r)
                                         (ideal_generated r {a}),ring_mul r),M)
                          a (b z) = z /\
                         tensor_lift r
                          ((subgroup_generated (ring_additive_group r)
                                         (ideal_generated r {a}),ring_mul r),M)
                          M (SND M) z = SND M a (b z))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `j = ideal_generated r {a:A}` THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN j <=> ?b. b IN ring_carrier r /\ ring_mul r a b = (c:A)`
  ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    SIMP_TAC[IDEAL_GENERATED_SING_ALT; ASSUME `(a:A) IN ring_carrier r`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `q = \c:A. @b. b IN ring_carrier r /\ ring_mul r a b = c` THEN
  SUBGOAL_THEN
   `!c. c IN j ==> (q:A->A) c IN ring_carrier r /\ ring_mul r a (q c) = c`
  ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:A` THEN
    DISCH_THEN(ACCEPT_TAC o SELECT_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `!b. b IN ring_carrier r ==> (q:A->A)(ring_mul r a b) = b`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul r a b IN (j:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `a:A`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_iff o snd o strip_forall o concl)) THEN
  SUBGOAL_THEN `(q:A->A) a = ring_1 r` ASSUME_TAC THENL
   [MP_TAC(SPEC `ring_1 r:A` (ASSUME
     `!b. b IN ring_carrier r ==> (q:A->A)(ring_mul r a b) = b`)) THEN
    SIMP_TAC[RING_1; RING_MUL_RID; ASSUME `(a:A) IN ring_carrier r`];
    ALL_TAC] THEN
  ABBREV_TAC
   `J = (subgroup_generated (ring_additive_group r) j,ring_mul (r:A ring))` THEN
  SUBGOAL_THEN `group_carrier(FST(J:A group#(A->A->A))) = j` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] MODULE_RING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r (J,M,M) (\c y. SND M ((q:A->A) c) (y:B))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_GEN;
                ASSUME `group_carrier(FST(J:A group#(A->A->A))) = j`] THEN
    EXPAND_TAC "J" THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; RING_ADDITIVE_GROUP] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [MODULE_NORM_TAC[];
      SUBGOAL_THEN `(q:A->A)(ring_add r x x') = ring_add r (q x) (q x')`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_add r x x' = ring_mul r a (ring_add r ((q:A->A) x) (q x'))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_ADD_LDISTRIB]; ASM_SIMP_TAC[RING_ADD]];
        MODULE_NORM_TAC[]];
      MODULE_NORM_TAC[];
      SUBGOAL_THEN `(q:A->A)(ring_mul r a' x) = ring_mul r a' (q x)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_mul r a' x = ring_mul r a (ring_mul r a' ((q:A->A) x))`
        SUBST1_TAC THENL
         [TRANS_TAC EQ_TRANS `ring_mul r a' (ring_mul r a ((q:A->A) x))` THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `r:A ring` RING_MUL_AC))) THEN
          ASM_SIMP_TAC[];
          ASM_SIMP_TAC[RING_MUL]];
        MODULE_NORM_TAC[]];
      MODULE_NORM_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`;
                 `\c y. SND (M:B group#(A->B->B)) ((q:A->A) c) (y:B)`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `M:B group#(A->B->B)`]
                MODULE_BILINEAR_RING_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
                 `M:B group#(A->B->B)`; `SND(M:B group#(A->B->B))`]
                TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `tensor_lift r (J,M) M
               (\c y. SND (M:B group#(A->B->B)) ((q:A->A) c) (y:B))` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN MODULE_NORM_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r (J,M)))
        ==> tensor_lift r (J,M) M (\c y. SND M ((q:A->A) c) (y:B)) z IN
            group_carrier(FST M)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> can (find_term ((=) `q:A->A`)) (concl th) &&
                       not(is_forall(concl th)))) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r (J,M)))
        ==> module_tensor r (J,M) a
             (tensor_lift r (J,M) M (\c y. SND M ((q:A->A) c) (y:B)) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `J:A group#(A->A->A)`; `M:B group#(A->B->B)`;
      `tensor_module r (J:A group#(A->A->A),M:B group#(A->B->B))`;
      `module_tensor r (J:A group#(A->A->A),M:B group#(A->B->B)) a o
       tensor_lift r (J,M) M (\c y. SND M ((q:A->A) c) (y:B))`;
      `\z:(A#B->A)->bool. z`] MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `M:B group#(A->B->B)` THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MODULE_TENSOR];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:A`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `module_tensor r (J,M) c y =
      module_tensor r (J:A group#(A->A->A),M:B group#(A->B->B))
                    (SND J ((q:A->A) c) a) y`
    SUBST1_TAC THENL
     [AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "J" THEN REWRITE_TAC[SND] THEN
      TRANS_TAC EQ_TRANS `ring_mul r a ((q:A->A) c)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; MATCH_MP_TAC RING_MUL_SYM] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN]];
    ALL_TAC] THEN
  X_GEN_TAC `z:(A#B->A)->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `tensor_lift r (J,M) M (SND M)
     (module_tensor r (J:A group#(A->A->A),M:B group#(A->B->B)) a
       (tensor_lift r (J,M) M (\c y. SND M ((q:A->A) c) (y:B)) z))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tensor product with a trivial module is trivial; tensor products of   *)
(* finitely generated modules are finitely generated, as the pure tensors of *)
(* spanning sets span (MODULE_SPAN_MODULE_TENSOR_SPANNING); over a local     *)
(* ring, M (x) N is nontrivial when M and N are finitely generated and       *)
(* nontrivial (Atiyah-Macdonald, exercise 2.3).                              *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_TRIVIAL_LEFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\ group_carrier(FST M) = {group_id(FST M)}
        ==> group_carrier(FST(tensor_module r (M,N))) =
            {group_id(FST(tensor_module r (M,N)))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module r (M,N)))
        ==> z = group_id(FST(tensor_module r (M:B group#(A->B->B),
                                              N:C group#(A->C->C))))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
      `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
      `\w:(B#C->A)->bool. w`;
      `\w:(B#C->A)->bool. group_id(FST(tensor_module r
                           (M:B group#(A->B->B),N:C group#(A->C->C))))`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID;
                 MODULE_HOMOMORPHISM_ZERO] THEN
    REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULE_TENSOR_ZERO_GEN];
    DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
    ASM_MESON_TAC[GROUP_ID]]);;
let FINITELY_GENERATED_TENSOR_MODULE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N
        ==> finitely_generated_module r (tensor_module r (M,N))`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
   [`module r (M:B group#(A->B->B))`; `module r (N:C group#(A->C->C))`] THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `k:B->bool` (X_CHOOSE_THEN `f:(B->A)->B` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `l:C->bool`
     (X_CHOOSE_THEN `g:(C->A)->C` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (free_module (r:A ring) (k:B->bool),
                      free_module r (l:C->bool))`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
   FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  EXISTS_TAC
   `tensor_module_map r (free_module (r:A ring) (k:B->bool),
                         free_module r (l:C->bool))
                        (M:B group#(A->B->B),N:C group#(A->C->C))
                        (f:(B->A)->B) (g:(C->A)->C)` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_EPIMORPHISM_TENSOR_MODULE_MAP;
               MODULE_FREE_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (free_module (r:A ring) (k:B->bool),
                      free_module r (l:C->bool))`;
    `free_module (r:A ring) ((k:B->bool) CROSS (l:C->bool))`]
   FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_FREE_MODULE;
               ISOMORPHIC_TENSOR_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
               FINITE_CROSS]);;

let MODULE_SPAN_MODULE_TENSOR_SPANNING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) g1 g2.
        module r M /\ module r N /\
        g1 SUBSET group_carrier(FST M) /\
        module_span r M g1 = group_carrier(FST M) /\
        g2 SUBSET group_carrier(FST N) /\
        module_span r N g2 = group_carrier(FST N)
        ==> module_span r (tensor_module r (M,N))
              {module_tensor r (M,N) x y | x IN g1 /\ y IN g2} =
            group_carrier(FST(tensor_module r (M,N)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:B. x IN g1 ==> x IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!y:C. y IN g2 ==> y IN group_carrier(FST(N:C group#(A->C->C))))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`]
   MODULE_TENSOR_BILINEAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    MODULE_BILINEAR_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[MODULE_BILINEAR_ALT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    MODULE_TENSOR_MODULE) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `S = module_span r (tensor_module r (M:B group#(A->B->B),N))
          {module_tensor r (M,N:C group#(A->C->C)) x y |
           x IN g1 /\ y IN g2}` THEN
  SUBGOAL_THEN
   `submodule r (tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))
      S`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN g1 /\ y IN g2
          ==> module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                x y IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`;
      `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `SND(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`]
     IN_MODULE_SPAN_SUPERSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IN_ELIM_THM]] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN g1 /\ y IN group_carrier(FST N)
          ==> module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                x y IN S`
  ASSUME_TAC THENL
   [REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `SND(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x`;
      `S:((B#C->A)->bool)->bool`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
      `g2:C->bool`;
      `{y | y IN group_carrier(FST(N:C group#(A->C->C))) /\
            module_tensor r (M:B group#(A->B->B),N) x y IN S}`]
     MODULE_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
          ==> module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C))
                x y IN S`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
    REWRITE_TAC[IMP_CONJ_ALT; RIGHT_FORALL_IMP_THM] THEN
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `SND(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `\x. module_tensor r (M:B group#(A->B->B),N:C group#(A->C->C)) x y`;
      `S:((B#C->A)->bool)->bool`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `g1:B->bool`;
      `{x | x IN group_carrier(FST(M:B group#(A->B->B))) /\
            module_tensor r (M,N:C group#(A->C->C)) x y IN S}`]
     MODULE_SPAN_MINIMAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [EXPAND_TAC "S" THEN
    MP_TAC(REWRITE_RULE[PAIR] (ISPECL
     [`r:A ring`;
      `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
      `SND(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`]
     MODULE_SPAN_SUBSET)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`; `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
    `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`]
   MODULE_SPAN_MODULE_TENSOR)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `SND(tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C)))`]
   MODULE_SPAN_MINIMAL)) THEN
  ASM_REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

let TENSOR_MODULE_NONTRIVIAL_LOCAL_RING = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        local_ring r /\ module r M /\ module r N /\
        finitely_generated_module r M /\ finitely_generated_module r N /\
        ~trivial_group(FST M) /\ ~trivial_group(FST N)
        ==> ~trivial_group(FST(tensor_module r (M,N)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
    FINITELY_GENERATED_MODULE_CYCLIC_QUOTIENT) THEN
  ASM_REWRITE_TAC[FST; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`n:B->bool`; `j:A->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (j:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
  ABBREV_TAC
   `k = module_ideal_product r (H:C group,f:A->C->C) j (group_carrier H)` THEN
  SUBGOAL_THEN `submodule r (H:C group,f:A->C->C) k` ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(k = group_carrier(H:C group))` MP_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~trivial_group(H:C group)` THEN
    REWRITE_TAC[trivial_group] THEN MATCH_MP_TAC MODULE_NAKAYAMA_TRIVIAL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->C->C`; `j:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC LOCAL_RING_UNIT_ADD_NONUNIT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROPER_IDEAL_SUBSET_NONUNITS) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> ~p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`H:C group`; `k:C->bool`] TRIVIAL_QUOTIENT_GROUP_EQ) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
                  SUBMODULE_IMP_SUBGROUP];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `quotient_group H k = FST(quotient_module (H:C group,f:A->C->C) k)`
  SUBST1_TAC THENL [REWRITE_TAC[quotient_module; FST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `j:A->bool`]
    ISOMORPHIC_TENSOR_QUOTIENT_RING_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_module (G:B group,e:A->B->B) n`;
    `(H:C group,f:A->C->C)`; `quotient_module (ring_module r) (j:A->bool)`;
    `(H:C group,f:A->C->C)`] ISOMORPHIC_TENSOR_MODULE) THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_QUOTIENT_RING_MODULE;
               ISOMORPHIC_MODULE_REFL] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_QUOTIENT_RING_MODULE];
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY)] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))`;
    `tensor_module r (quotient_module (G:B group,e:A->B->B) n,
                      (H:C group,f:A->C->C))`;
    `tensor_module_map r ((G:B group,e:A->B->B),(H:C group,f:A->C->C))
       (quotient_module (G,e) n,(H,f)) (right_coset G n) (\z:C. z)`]
   TRIVIAL_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_TENSOR_MODULE_MAP THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; MODULE_EPIMORPHISM_RIGHT_COSET] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_ID; IMAGE_ID]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars along a ring homomorphism h from r to s. With s      *)
(* seen as an r-module via algebra_module (r,s) h, the r-module tensor       *)
(* product s (x) M becomes an s-module, base_change_module (r,s) h M, with   *)
(* s acting on the left factor: t (c (x) x) = (t c) (x) x.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Extension of scalars: base_change_module (r,s) h M is the r-module tensor *)
(* product s (x) M, with s acting on the left factor; t sends c (x) x to     *)
(* (t c) (x) x.                                                              *)
(* ------------------------------------------------------------------------- *)

let base_change_module = new_definition
 `base_change_module (r:A ring,s:C ring) (h:A->C) (M:B group#(A->B->B)) =
        FST(tensor_module r (algebra_module (r,s) h,M)),
        (\t z. tensor_module_map r (algebra_module (r,s) h,M)
                                   (algebra_module (r,s) h,M)
                                   (ring_mul s t) (\x. x) z)`;;

let BASE_CHANGE_MODULE_ACTION = prove
 (`!r s (h:A->C) G (e:A->B->B) t.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ t IN ring_carrier s
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,(G,e)),
              tensor_module r (algebra_module (r,s) h,(G,e)))
             (SND(base_change_module (r,s) h (G,e)) t) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> SND(base_change_module (r,s) h (G,e)) t
                        (module_tensor r (algebra_module (r,s) h,(G,e)) c x) =
                       module_tensor r (algebra_module (r,s) h,(G,e))
                                     (ring_mul s t c) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[base_change_module; ETA_AX] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`; `ring_mul s (t:C)`; `\x:B. x`]
   TENSOR_MODULE_MAP) THEN
  REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID;
               MODULE_HOMOMORPHISM_ALGEBRA_MODULE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The extension of scalars is an s-module; restricting its scalars back     *)
(* along h recovers the r-module structure of the tensor product. The        *)
(* extension of scalars of a trivial module is trivial                       *)
(* (BASE_CHANGE_MODULE_TRIVIAL).                                             *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE = prove
 (`!(r:A ring) (s:C ring) (h:A->C) (M:B group#(A->B->B)).
        FST(base_change_module (r,s) h M) =
        FST(tensor_module r (algebra_module (r,s) h,M))`,
  REWRITE_TAC[base_change_module]);;

let MODULE_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> module s (base_change_module (r,s) h M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
                 `(G:B group,e:A->B->B)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ABBREV_TAC
   `X = tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                         (G:B group,e:A->B->B))` THEN
  ABBREV_TAC
   `tm = module_tensor r (algebra_module (r:A ring,s:C ring) (h:A->C),
                          (G:B group,e:A->B->B))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier s
        ==> module_homomorphism r (X,X)
             (SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> SND(base_change_module (r,s) h (G,e)) t (tm c x) =
                       tm (ring_mul s t c) x)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "tm"] THEN
    ASM_SIMP_TAC[BASE_CHANGE_MODULE_ACTION];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN
  REWRITE_TAC[module_def; BASE_CHANGE_MODULE] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t z. t IN ring_carrier s /\
          z IN group_carrier(FST(X:((C#B->A)->bool)group#
                                   (A->((C#B->A)->bool)->((C#B->A)->bool))))
          ==> SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))
                 t z IN group_carrier(FST X) /\
              (!z'. z' IN group_carrier(FST X)
                    ==> SND(base_change_module (r,s) h (G,e)) t
                         (group_mul (FST X) z z') =
                        group_mul (FST X)
                         (SND(base_change_module (r,s) h (G,e)) t z)
                         (SND(base_change_module (r,s) h (G,e)) t z'))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `module r (FST X:((C#B->A)->bool)group,
                          SND(X:((C#B->A)->bool)group#
                                (A->((C#B->A)->bool)->((C#B->A)->bool))))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:C` THEN DISCH_TAC THEN X_GEN_TAC `t':C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `G:B group`; `e:A->B->B`;
      `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
      `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
      `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))
          (ring_add s t t')`;
      `\z. group_mul (FST(X:((C#B->A)->bool)group#
                            (A->((C#B->A)->bool)->((C#B->A)->bool))))
            (SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t z)
            (SND(base_change_module (r,s) h (G,e)) t' z)`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ);
    X_GEN_TAC `t:C` THEN DISCH_TAC THEN X_GEN_TAC `t':C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `G:B group`; `e:A->B->B`;
      `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
      `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
      `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))
          (ring_mul s t t')`;
      `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t o
       SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t'`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ);
    MP_TAC(ISPECL
     [`r:A ring`;
      `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `G:B group`; `e:A->B->B`;
      `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
      `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
      `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))
          (ring_1 s)`;
      `\z:(C#B->A)->bool. z`]
     MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ)] THEN
  ASM_REWRITE_TAC[PAIR; o_THM] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; MODULE_HOMOMORPHISM_ID;
               RING_ADD_RDISTRIB; RING_MUL_ASSOC; RING_MUL_LID] THEN
  TRY(MP_TAC(ISPECL
   [`r:A ring`;
    `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t`;
    `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t'`]
   MODULE_HOMOMORPHISM_GROUP_MUL) THEN
   ASM_SIMP_TAC[PAIR] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `X:((C#B->A)->bool)group#
                    (A->((C#B->A)->bool)->((C#B->A)->bool))` THEN
      ASM_SIMP_TAC[]));;

let BASE_CHANGE_MODULE_TRIVIAL = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\ trivial_group(FST M)
        ==> trivial_group(FST(base_change_module (r,s) h M))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[base_change_module; FST] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`] ISOMORPHIC_TENSOR_MODULE_SYM) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY) THEN
  REWRITE_TAC[trivial_group] THEN MATCH_MP_TAC TENSOR_MODULE_TRIVIAL_LEFT THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; GSYM trivial_group]);;

(* ------------------------------------------------------------------------- *)
(* Restricting the scalars of the extension back along h gives the r-module  *)
(* structure of the tensor product, and x |-> 1 (x) x is r-linear into it.   *)
(* When h is onto, every element of s (x) M is 1 (x) x                       *)
(* (BASE_CHANGE_MODULE_RING_EPIMORPHISM).                                    *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE_RESTRICT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) a z.
        ring_homomorphism(r,s) h /\ module r M /\ a IN ring_carrier r /\
        z IN group_carrier(FST(base_change_module (r,s) h M))
        ==> SND(base_change_module (r,s) h M) (h a) z =
            SND(tensor_module r (algebra_module (r,s) h,M)) a z`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `(h:A->C) a`] BASE_CHANGE_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
                 `(G:B group,e:A->B->B)`] MODULE_TENSOR_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BASE_CHANGE_MODULE]) THEN
  ABBREV_TAC
   `X = tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                         (G:B group,e:A->B->B))` THEN
  ABBREV_TAC
   `tm = module_tensor r (algebra_module (r:A ring,s:C ring) (h:A->C),
                          (G:B group,e:A->B->B))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `a:A`] MODULE_HOMOMORPHISM_SCALAR) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`;
    `FST(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool)))`;
    `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) (h a)`;
    `SND(X:((C#B->A)->bool)group#(A->((C#B->A)->bool)->((C#B->A)->bool))) a`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[]);;

let MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> module_homomorphism r
             (M,(FST(base_change_module (r,s) h M),
                 \a. SND(base_change_module (r,s) h M) (h a)))
             (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `(G:B group,e:A->B->B)`] MODULE_BILINEAR_MODULE_TENSOR) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[MODULE_BILINEAR_ALT; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
              FST] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[module_homomorphism; BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 s:C`) THEN
    REWRITE_TAC[RING_1] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[FST];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_1] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC BASE_CHANGE_MODULE_RESTRICT THEN
    ASM_SIMP_TAC[BASE_CHANGE_MODULE; RING_1]]);;

let BASE_CHANGE_MODULE_RING_EPIMORPHISM = prove
 (`!r s (h:A->C) G (e:A->B->B) z.
        ring_epimorphism(r,s) h /\ module r (G,e) /\
        z IN group_carrier(FST(base_change_module (r,s) h (G,e)))
        ==> ?x. x IN group_carrier G /\
                z = module_tensor r (algebra_module (r,s) h,(G,e))
                  (ring_1 s) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier s ==> ?a. a IN ring_carrier r /\ (h:A->C) a = c`
  (LABEL_TAC "surj") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `group_carrier(FST(algebra_module (r,s) (h:A->C))) = ring_carrier s`
  ASSUME_TAC THENL
  [REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `(G:B group,e:A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(FST(tensor_module r (algebra_module (r,s) (h:A->C),
                                       (G:B group,e:A->B->B)))) SUBSET
    {module_tensor r (algebra_module (r,s) h,(G,e)) (ring_1 s) x | x |
     x IN group_carrier G}`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `z:((C#B)->A)->bool` o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(algebra_module (r,s) (h:A->C))`;
                 `SND(algebra_module (r,s) (h:A->C))`; `G:B group`;
                 `e:A->B->B`] MODULE_SPAN_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                          (G:B group,e:A->B->B)))`;
    `SND(tensor_module r (algebra_module (r,s) (h:A->C),
                          (G:B group,e:A->B->B)))`] MODULE_SPAN_MINIMAL)) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:B group`; `e:A->B->B`;
      `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                            (G:B group,e:A->B->B)))`;
      `SND(tensor_module r (algebra_module (r,s) (h:A->C),
                            (G:B group,e:A->B->B)))`;
      `module_tensor r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
                     (ring_1 s)`] SUBMODULE_GROUP_IMAGE) THEN
    REWRITE_TAC[PAIR; group_image; MODULE_TENSOR_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                    FORALL_IN_IMAGE; FST; SND] THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `w:((C#B)->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `c:C` (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
  USE_THEN "surj" (MP_TAC o SPEC `c:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC
   (SUBST_ALL_TAC o SYM))) THEN
  EXISTS_TAC `(e:A->B->B) a y` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `(h:A->C) a = SND(algebra_module (r,s) h) a (ring_1 s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ALGEBRA_MODULE] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The universal property: an r-linear map f from M to an s-module (P,g),    *)
(* seen as an r-module, extends uniquely to an s-linear map on the base      *)
(* change, which sends c (x) x to c f(x).                                    *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_LIFT = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) f.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module s (P,g) /\
        module_homomorphism r ((G,e),(P,\a. g (h a))) f
        ==> module_homomorphism s (base_change_module (r,s) h (G,e),(P,g))
             (tensor_lift r (algebra_module (r,s) h,(G,e)) (P,\a. g (h a))
                          (\c x. g c (f x))) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> tensor_lift r (algebra_module (r,s) h,(G,e))
                                     (P,\a. g (h a)) (\c x. g c (f x))
                         (module_tensor r (algebra_module (r,s) h,(G,e)) c x) =
                       g c (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (P:D group,\a. (g:C->D->D) (h(a:A)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->C) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear r
     (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B),
      (P:D group,\a. (g:C->D->D) (h a)))
     (\c x. g c ((f:B->D) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
      `G:B group`; `e:A->B->B`; `P:D group`; `\a. (g:C->D->D) (h(a:A))`;
      `\c x. (g:C->D->D) c ((f:B->D) x)`]
     MODULE_BILINEAR) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MODULE_ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL_SMUL_SYM th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`; `P:D group`; `\a. (g:C->D->D) (h(a:A))`;
    `\c x. (g:C->D->D) c ((f:B->D) x)`]
   TENSOR_LIFT) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ABBREV_TAC
   `L = tensor_lift r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
         (P:D group,\a. (g:C->D->D) (h a)) (\c x. g c ((f:B->D) x))` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; BASE_CHANGE_MODULE; FST; SND] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `t:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `t:C`] BASE_CHANGE_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r ((P:D group,\a. (g:C->D->D) (h(a:A))),
                           (P,\a. g (h a))) (g t)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
    EXISTS_TAC `s:C ring` THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`; `P:D group`; `\a. (g:C->D->D) (h(a:A))`;
    `(L:((C#B->A)->bool)->D) o
     SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t`;
    `(g:C->D->D) t o (L:((C#B->A)->bool)->D)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[PAIR; o_THM] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    MODULE_ASM_SIMP_TAC[RING_MUL]]);;

let MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) k.
        ring_homomorphism(r,s) h /\ module r (G,e) /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,g)) k
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r,s) h,(G,e)),(P,\a. g (h a)))
             k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; BASE_CHANGE_MODULE; FST; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
                 `a:A`; `x:(C#B->A)->bool`]
                BASE_CHANGE_MODULE_RESTRICT) THEN
  ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]);;

let BASE_CHANGE_MODULE_UNIVERSAL = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) f.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module s (P,g) /\
        module_homomorphism r ((G,e),(P,\a. g (h a))) f
        ==> ?k. module_homomorphism s
                  (base_change_module (r,s) h (G,e),(P,g)) k /\
                (!x. x IN group_carrier G
                     ==> k(module_tensor r (algebra_module (r,s) h,(G,e))
                                         (ring_1 s) x) = f x) /\
                (!k'. module_homomorphism s
                       (base_change_module (r,s) h (G,e),(P,g)) k' /\
                      (!x. x IN group_carrier G
                           ==> k'(module_tensor r (algebra_module (r,s) h,(G,e))
                                                (ring_1 s) x) = f x)
                      ==> !z. z IN group_carrier
                                      (FST(base_change_module (r,s) h (G,e)))
                              ==> k' z = k z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `P:D group`; `g:C->D->D`; `f:B->D`] BASE_CHANGE_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `L = tensor_lift r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
         (P:D group,\a. (g:C->D->D) (h a)) (\c x. g c ((f:B->D) x))` THEN
  STRIP_TAC THEN EXISTS_TAC `L:((C#B->A)->bool)->D` THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (f:B->D) x IN group_carrier P`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1] THEN CONJ_TAC THENL
   [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `k:((C#B->A)->bool)->D` THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (P:D group,\a. (g:C->D->D) (h(a:A)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `P:D group`; `g:C->D->D`; `L:((C#B->A)->bool)->D`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `P:D group`; `g:C->D->D`; `k:((C#B->A)->bool)->D`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`; `P:D group`; `\a. (g:C->D->D) (h(a:A))`;
    `k:((C#B->A)->bool)->D`; `L:((C#B->A)->bool)->D`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[PAIR; BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `c:C`] BASE_CHANGE_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_1 s:C`; `x:B`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC
   `module_homomorphism s
     (base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B),
      (P:D group,(g:C->D->D))) k` THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; BASE_CHANGE_MODULE; FST; SND] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_1]);;

(* ------------------------------------------------------------------------- *)
(* s-linear maps out of the extension of scalars are determined by their     *)
(* values on the 1 (x) x; functoriality, by base_change_map. Base change     *)
(* preserves epimorphisms, composites that are zero, and isomorphism of      *)
(* modules (ISOMORPHIC_BASE_CHANGE_MODULE).                                  *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE_HOMOMORPHISM_EQ = prove
 (`!r s (h:A->C) G (e:A->B->B) P (g:C->D->D) k k'.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module s (P,g) /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,g)) k /\
        module_homomorphism s (base_change_module (r,s) h (G,e),(P,g)) k' /\
        (!x. x IN group_carrier G
             ==> k(module_tensor r (algebra_module (r,s) h,(G,e))
                                 (ring_1 s) x) =
                 k'(module_tensor r (algebra_module (r,s) h,(G,e))
                                  (ring_1 s) x))
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h (G,e)))
                ==> k z = k' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (P:D group,\a. (g:C->D->D) (h(a:A)))` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `P:D group`; `g:C->D->D`; `k':((C#B->A)->bool)->D`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `P:D group`; `g:C->D->D`; `k:((C#B->A)->bool)->D`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`; `P:D group`; `\a. (g:C->D->D) (h(a:A))`;
    `k:((C#B->A)->bool)->D`; `k':((C#B->A)->bool)->D`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[PAIR; BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `c:C`] BASE_CHANGE_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_1 s:C`; `x:B`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MAP_EVERY UNDISCH_TAC
   [`module_homomorphism s
      (base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B),
       (P:D group,(g:C->D->D))) k'`;
    `module_homomorphism s
      (base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B),
       (P:D group,(g:C->D->D))) k`] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; BASE_CHANGE_MODULE; FST; SND] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_1]);;

let base_change_map = new_definition
 `base_change_map (r:A ring,s:C ring) (h:A->C)
                  ((M:B group#(A->B->B)),(M':D group#(A->D->D))) (u:B->D) =
        tensor_module_map r (algebra_module (r,s) h,M)
                            (algebra_module (r,s) h,M') (\c. c) u`;;

let BASE_CHANGE_MAP = prove
 (`!r s (h:A->C) G (e:A->B->B) G' (e':A->D->D) u.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ module r (G',e') /\
        module_homomorphism r ((G,e),(G',e')) u
        ==> module_homomorphism s
             (base_change_module (r,s) h (G,e),
              base_change_module (r,s) h (G',e'))
             (base_change_map (r,s) h ((G,e),(G',e')) u) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier G
                   ==> base_change_map (r,s) h ((G,e),(G',e')) u
                        (module_tensor r (algebra_module (r,s) h,(G,e)) c x) =
                       module_tensor r (algebra_module (r,s) h,(G',e')) c
                                     (u x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[base_change_map] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G':D group`; `e':A->D->D`; `\c:C. c`; `u:B->D`] TENSOR_MODULE_MAP) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_HOMOMORPHISM_ID] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ABBREV_TAC
   `m = tensor_module_map r
         (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
         (algebra_module (r,s) h,(G':D group,e':A->D->D)) (\c. c) u` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; BASE_CHANGE_MODULE; FST; SND] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `t:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `t:C`] BASE_CHANGE_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G':D group`;
                 `e':A->D->D`; `t:C`] BASE_CHANGE_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) (h:A->C)`;
                 `(G':D group,e':A->D->D)`] MODULE_TENSOR_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (u:B->D) x IN group_carrier G'`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[module_homomorphism; group_homomorphism;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`;
    `FST(tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                          (G':D group,e':A->D->D)))`;
    `SND(tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                          (G':D group,e':A->D->D)))`;
    `(m:((C#B->A)->bool)->((C#D->A)->bool)) o
     SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) t`;
    `SND(base_change_module (r,s) (h:A->C) (G':D group,e':A->D->D)) t o
     (m:((C#B->A)->bool)->((C#D->A)->bool))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[PAIR; o_THM] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[RING_MUL] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
  ASM_SMT_TAC[]);;

let BASE_CHANGE_MAP_EPIMORPHISM = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (M':D group#(A->D->D)) u.
        ring_homomorphism(r,s) h /\ module r M /\ module r M' /\
        module_epimorphism r (M,M') u
        ==> IMAGE (base_change_map (r,s) h (M,M') u)
                  (group_carrier(FST(base_change_module (r,s) h M))) =
            group_carrier(FST(base_change_module (r,s) h M'))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_EPIMORPHISM_GEN] THEN STRIP_TAC THEN
  REWRITE_TAC[base_change_map; BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`; `algebra_module (r,s) (h:A->C)`;
                 `M':D group#(A->D->D)`; `\c:C. c`; `u:B->D`]
         MODULE_EPIMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_EPIMORPHISM_GEN;
               MODULE_HOMOMORPHISM_ID; IMAGE_ID]);;

let BASE_CHANGE_MAP_COMPOSE_ZERO = prove
 (`!r s (h:A->C) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
     (M3:E group#(A->E->E)) u v.
        ring_homomorphism(r,s) h /\
        module r M1 /\ module r M2 /\ module r M3 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v /\
        (!x. x IN group_carrier(FST M1) ==> v(u x) = group_id(FST M3))
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M1))
                ==> base_change_map (r,s) h (M2,M3) v
                     (base_change_map (r,s) h (M1,M2) u w) =
                    group_id(FST(base_change_module (r,s) h M3))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`; `e1:A->B->B`;
    `G2:D group`; `e2:A->D->D`; `G3:E group`; `e3:A->E->E`;
    `u:B->D`; `v:D->E`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`;
                 `e1:A->B->B`; `G2:D group`; `e2:A->D->D`; `u:B->D`]
         BASE_CHANGE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G2:D group`;
                 `e2:A->D->D`; `G3:E group`; `e3:A->E->E`; `v:D->E`]
         BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`; `e1:A->B->B`;
    `FST(base_change_module (r,s) (h:A->C) (G3:E group,e3:A->E->E))`;
    `SND(base_change_module (r,s) (h:A->C) (G3:E group,e3:A->E->E))`;
    `base_change_map (r,s) (h:A->C)
      ((G2:D group,e2:A->D->D),(G3:E group,e3:A->E->E)) v o
     base_change_map (r,s) h ((G1:B group,e1:A->B->B),(G2,e2)) u`;
    `\w:(C#B->A)->bool.
       group_id(FST(base_change_module (r,s) (h:A->C)
                                       (G3:E group,e3:A->E->E)))`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[PAIR; o_THM] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `base_change_module (r,s) (h:A->C) (G2:D group,e2:A->D->D)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(u:B->D) x IN group_carrier G2` ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((G1:B group,e1:A->B->B),(G2:D group,e2:A->D->D)) u`
    THEN REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                     FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `(G3:E group,e3:A->E->E)`] MODULE_TENSOR_ZERO_GEN) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; FST; ALGEBRA_MODULE;
               RING_ADDITIVE_GROUP; RING_1]);;

let ISOMORPHIC_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)).
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        isomorphic_module r (M,N)
        ==> isomorphic_module s (base_change_module (r,s) h M,
                                 base_change_module (r,s) h N)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G':D group`; `e':A->D->D`] THEN
  REWRITE_TAC[isomorphic_module] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `f:B->D`)))) THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  EXISTS_TAC `base_change_map (r:A ring,s:C ring) (h:A->C)
               ((G:B group,e:A->B->B),(G':D group,e':A->D->D)) f` THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `G':D group`; `e':A->D->D`; `f:B->D`]
      BASE_CHANGE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[base_change_map] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
      `(G:B group,e:A->B->B)`; `algebra_module (r:A ring,s:C ring) h`;
      `(G':D group,e':A->D->D)`; `\c:C. c`; `f:B->D`]
     MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_ISOMORPHISM_ID;
                 MODULE_ISOMORPHISM_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* Extension of scalars of a free module: s (x) free_module r k is           *)
(* isomorphic to free_module s k, by c (x) x |-> c h(x) coordinatewise, with *)
(* inverse sending each basis vector e_i to 1 (x) e_i                        *)
(* (BASE_CHANGE_FREE_MODULE_BASIS). So base change preserves finite          *)
(* generation.                                                               *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_FREE_MODULE_BASIS = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> ?ps. module_isomorphism s
                  (free_module s k,base_change_module (r,s) h (free_module r k))
                  ps /\
                 !i. i IN k
                     ==> ps(free_module_basis s k i) =
                         module_tensor r
                          (algebra_module (r,s) h,free_module r k)
                          (ring_1 s) (free_module_basis r k i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     (free_module r (k:K->bool),
      (FST(free_module s k),\a. SND(free_module s k) ((h:A->C) a)))
     (\x. RESTRICTION k (\i. h(x i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_REDUCE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module r (k:K->bool)))
        ==> RESTRICTION k (\i. (h:A->C) (x i)) IN
            group_carrier(FST(free_module s k))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN k
        ==> RESTRICTION k (\j. (h:A->C) (free_module_basis r k i j)) =
            free_module_basis s (k:K->bool) i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[free_module_basis; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[MODULE_FREE_MODULE]
    (ISPECL [`s:C ring`; `free_module (s:C ring) (k:K->bool)`]
            MODULE_1_SMUL_GEN)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`;
    `FST(free_module (s:C ring) (k:K->bool))`;
    `SND(free_module (s:C ring) (k:K->bool))`;
    `\x. RESTRICTION (k:K->bool) (\i. (h:A->C) (x i))`] BASE_CHANGE_LIFT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `free_module (r:A ring) (k:K->bool)`]
                MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `free_module (r:A ring) (k:K->bool)`]
                MODULE_BASE_CHANGE_MODULE) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `FST(free_module (r:A ring) (k:K->bool))`;
    `SND(free_module (r:A ring) (k:K->bool))`] MODULE_TENSOR_BILINEAR) THEN
  REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; BASE_CHANGE_MODULE] THEN
  ABBREV_TAC
   `X = tensor_module r (algebra_module (r,s) (h:A->C),
                         free_module r (k:K->bool))` THEN
  ABBREV_TAC
   `tm = module_tensor r (algebra_module (r,s) (h:A->C),
                          free_module r (k:K->bool))` THEN
  ABBREV_TAC
   `ph = tensor_lift r (algebra_module (r,s) (h:A->C),free_module r (k:K->bool))
          (FST(free_module s k),\a. SND(free_module s k) (h a))
          (\c x. SND(free_module s k) c (RESTRICTION k (\i. h(x i))))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`s:C ring`; `k:K->bool`;
    `FST(base_change_module (r,s) (h:A->C) (free_module r (k:K->bool)))`;
    `SND(base_change_module (r,s) (h:A->C) (free_module r (k:K->bool)))`;
    `\i:K. (tm:C->(K->A)->((C#(K->A)->A)->bool))
             (ring_1 s) (free_module_basis r k i)`]
   FREE_MODULE_UNIVERSAL) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; FREE_MODULE_BASIS_IN_FREE_MODULE];
    DISCH_THEN(X_CHOOSE_THEN `ps:(K->C)->((C#(K->A)->A)->bool)`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module s (k:K->bool)))
        ==> (ph:((C#(K->A)->A)->bool)->(K->C))
             ((ps:(K->C)->((C#(K->A)->A)->bool)) y) = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`s:C ring`; `k:K->bool`;
      `free_module (s:C ring) (k:K->bool)`;
      `(ph:((C#(K->A)->A)->bool)->(K->C)) o
       (ps:(K->C)->((C#(K->A)->A)->bool))`;
      `\y:K->C. y`] MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID;
                o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN ASM_SMT_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_1; FREE_MODULE_BASIS_IN_FREE_MODULE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (FST(X:((C#(K->A)->A)->bool)group#
                    (A->((C#(K->A)->A)->bool)->((C#(K->A)->A)->bool))),
              \a. SND(base_change_module (r,s) (h:A->C)
                       (free_module r (k:K->bool))) (h a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:C ring` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `FST(X:((C#(K->A)->A)->bool)group#
            (A->((C#(K->A)->A)->bool)->((C#(K->A)->A)->bool))) =
      FST(base_change_module (r,s) (h:A->C) (free_module r (k:K->bool)))`
    SUBST1_TAC THENL
     [EXPAND_TAC "X" THEN REWRITE_TAC[BASE_CHANGE_MODULE];
      ASM_REWRITE_TAC[PAIR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module r (k:K->bool)))
        ==> (ps:(K->C)->((C#(K->A)->A)->bool))
              (RESTRICTION k (\i. (h:A->C) (x i))) =
            (tm:C->(K->A)->((C#(K->A)->A)->bool)) (ring_1 s) x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `k:K->bool`;
      `(FST(X:((C#(K->A)->A)->bool)group#
              (A->((C#(K->A)->A)->bool)->((C#(K->A)->A)->bool))),
       \a. SND(base_change_module (r,s) (h:A->C)
                (free_module r (k:K->bool))) (h a))`;
      `(ps:(K->C)->((C#(K->A)->A)->bool)) o
       (\x. RESTRICTION (k:K->bool) (\i. (h:A->C) (x i)))`;
      `(tm:C->(K->A)->((C#(K->A)->A)->bool)) (ring_1 s)`]
     MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(FST(free_module (s:C ring) (k:K->bool)),
                 \a. SND(free_module (s:C ring) (k:K->bool)) ((h:A->C) a))` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `module_homomorphism s
       (free_module s (k:K->bool),
        base_change_module (r,s) (h:A->C) (free_module r k))
       (ps:(K->C)->((C#(K->A)->A)->bool))` THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; BASE_CHANGE_MODULE; FST; SND] THEN
    SIMP_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(X:((C#(K->A)->A)->bool)group#
                    (A->((C#(K->A)->A)->bool)->((C#(K->A)->A)->bool))))
        ==> (ps:(K->C)->((C#(K->A)->A)->bool))
             ((ph:((C#(K->A)->A)->bool)->(K->C)) z) = z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(free_module (r:A ring) (k:K->bool))`;
      `SND(free_module (r:A ring) (k:K->bool))`;
      `FST(base_change_module (r,s) (h:A->C) (free_module r (k:K->bool)))`;
      `SND(base_change_module (r,s) (h:A->C) (free_module r (k:K->bool)))`;
      `(ps:(K->C)->((C#(K->A)->A)->bool)) o
       (ph:((C#(K->A)->A)->bool)->(K->C))`;
      `\z:(C#(K->A)->A)->bool. z`]
     BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
    ASM_REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID; BASE_CHANGE_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `free_module (s:C ring) (k:K->bool)` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:K->A` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(ph:((C#(K->A)->A)->bool)->(K->C))
         ((tm:C->(K->A)->((C#(K->A)->A)->bool)) (ring_1 s) x) =
        RESTRICTION k (\i. (h:A->C) (x i))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`ring_1 s:C`; `x:K->A`] o
          check (free_in `ph:((C#(K->A)->A)->bool)->(K->C)` o concl)) THEN
        ASM_SIMP_TAC[RING_1];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  EXISTS_TAC `ps:(K->C)->((C#(K->A)->A)->bool)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  MP_TAC(ISPECL
   [`s:C ring`;
    `base_change_module (r,s) (h:A->C) (free_module r (k:K->bool))`;
    `free_module (s:C ring) (k:K->bool)`;
    `ph:((C#(K->A)->A)->bool)->(K->C)`;
    `ps:(K->C)->((C#(K->A)->A)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN SIMP_TAC[]);;

let ISOMORPHIC_BASE_CHANGE_FREE_MODULE = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> isomorphic_module s
             (base_change_module (r,s) h (free_module r k),free_module s k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_FREE_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  ASM_SMT_TAC[BASE_CHANGE_FREE_MODULE_BASIS]);;

let FINITELY_GENERATED_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\
        finitely_generated_module r M
        ==> finitely_generated_module s (base_change_module (r,s) h M)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`]
                FINITELY_GENERATED_MODULE_EPIMORPHISM_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:B->bool`
    (X_CHOOSE_THEN `f:(B->A)->B` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC(ISPECL
   [`s:C ring`;
    `base_change_module (r:A ring,s:C ring) h (free_module r (k:B->bool))`;
    `base_change_module (r:A ring,s:C ring) h (G:B group,e:A->B->B)`]
   FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  EXISTS_TAC `base_change_map (r:A ring,s:C ring) h
               (free_module r (k:B->bool),(G:B group,e:A->B->B))
               (f:(B->A)->B)` THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_FREE_MODULE] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`s:C ring`;
                   `base_change_module (r:A ring,s:C ring) h
                     (free_module r (k:B->bool))`;
                   `free_module (s:C ring) (k:B->bool)`]
                  FINITELY_GENERATED_MODULE_ISOMORPHIC) THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_FREE_MODULE;
                 ISOMORPHIC_BASE_CHANGE_FREE_MODULE;
                 FINITELY_GENERATED_FREE_MODULE]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `FST(free_module (r:A ring) (k:B->bool))`;
                 `SND(free_module (r:A ring) (k:B->bool))`;
                 `G:B group`; `e:A->B->B`; `f:(B->A)->B`]
                BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
                 `free_module (r:A ring) (k:B->bool)`;
                 `algebra_module (r:A ring,s:C ring) h`;
                 `(G:B group,e:A->B->B)`; `\c:C. c`; `f:(B->A)->B`]
                MODULE_EPIMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_FREE_MODULE] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MODULE_EPIMORPHISM_GEN; MODULE_HOMOMORPHISM_ID; IMAGE_ID];
    SIMP_TAC[MODULE_EPIMORPHISM_GEN; base_change_map]]);;

(* ------------------------------------------------------------------------- *)
(* Base change of quotients: s (x) (M/n) ~= (s (x) M)/image(s (x) n), as     *)
(* s-modules, from right exactness of s (x) - and the first isomorphism      *)
(* theorem over s.                                                           *)
(* ------------------------------------------------------------------------- *)

let ISOMORPHIC_BASE_CHANGE_QUOTIENT_MODULE = prove
 (`!r s (h:A->C) G (e:A->B->B) n.
        ring_homomorphism(r,s) h /\ module r (G,e) /\ submodule r (G,e) n
        ==> isomorphic_module s
             (base_change_module (r,s) h (quotient_module (G,e) n),
              quotient_module (base_change_module (r,s) h (G,e))
               (group_image
                 (FST(base_change_module (r,s) h (subgroup_generated G n,e)),
                  FST(base_change_module (r,s) h (G,e)))
                 (base_change_map (r,s) h ((subgroup_generated G n,e),(G,e))
                                  (\x. x))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                SHORT_EXACT_MODULE_SEQUENCE_SUBMODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `n:B->bool`]
                MODULE_QUOTIENT_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `n:B->bool`]
                MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[quotient_module; short_exact_module_sequence] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(subgroup_generated G (n:B->bool),(e:A->B->B))`;
    `(G:B group,e:A->B->B)`;
    `(quotient_group G (n:B->bool),
      (\a c. group_setmul G n (IMAGE ((e:A->B->B) a) c)))`;
    `algebra_module (r:A ring,s:C ring) (h:A->C)`;
    `\x:B. x`; `right_coset G (n:B->bool)`]
   TENSOR_MODULE_RIGHT_EXACT_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  REWRITE_TAC[MODULE_EXACTNESS_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> REWRITE_TAC[base_change_map; BASE_CHANGE_MODULE;
                          CONJUNCT2(CONJUNCT2 th)]) ASSUME_TAC) THEN
  REWRITE_TAC[GSYM BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_EPIMORPHISM_QUOTIENT THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[MODULE_EPIMORPHISM_GEN; BASE_CHANGE_MODULE] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
      `quotient_group G (n:B->bool)`;
      `\a c. group_setmul G (n:B->bool) (IMAGE ((e:A->B->B) a) c)`;
      `right_coset G (n:B->bool)`] BASE_CHANGE_MAP) THEN
    ASM_REWRITE_TAC[base_change_map] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[module_epimorphism]; SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o check (is_comb o concl)) THEN
    SIMP_TAC[MODULE_EPIMORPHISM_GEN]]);;

(* ------------------------------------------------------------------------- *)
(* For an s-module P and an r-module N, P (x)_r N, with P an r-module        *)
(* through h, is an s-module with s acting on P: c (p (x) n) = (c p) (x) n.  *)
(* With P = ring_module s this is base_change_module (r,s) h N.              *)
(* ------------------------------------------------------------------------- *)

let left_tensor_module = new_definition
 `left_tensor_module (r:A ring,s:B ring) (h:A->B)
                     (P:D group#(B->D->D),N:C group#(A->C->C)) =
        FST(tensor_module r ((FST P,\a. SND P (h a)),N)),
        (\c z. tensor_module_map r ((FST P,\a. SND P (h a)),N)
                                   ((FST P,\a. SND P (h a)),N)
                                   (SND P c) (\x. x) z)`;;

let LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)).
        FST(left_tensor_module (r,s) h (P,N)) =
        FST(tensor_module r ((FST P,\a. SND P (h a)),N))`,
  REWRITE_TAC[left_tensor_module]);;

let LEFT_TENSOR_MODULE_ACTION = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)) c.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        c IN ring_carrier s
        ==> module_homomorphism r
             (tensor_module r ((FST P,\a. SND P (h a)),N),
              tensor_module r ((FST P,\a. SND P (h a)),N))
             (SND(left_tensor_module (r,s) h (P,N)) c) /\
            (!p n. p IN group_carrier(FST P) /\ n IN group_carrier(FST N)
                   ==> SND(left_tensor_module (r,s) h (P,N)) c
                        (module_tensor r ((FST P,\a. SND P (h a)),N) p n) =
                       module_tensor r ((FST P,\a. SND P (h a)),N)
                        (SND P c p) n)`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`G:D group`; `e:B->D->D`; `N:C group#(A->C->C)`; `c:B`] THEN
  REWRITE_TAC[left_tensor_module; FST; SND; ETA_AX] THEN STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:D group,\a. (e:B->D->D) ((h:A->B) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
    `N:C group#(A->C->C)`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
    `N:C group#(A->C->C)`; `(e:B->D->D) c`; `\x:C. x`]
   TENSOR_MODULE_MAP_GEN) THEN
  REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_ID] THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
  EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]);;

let MODULE_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)).
        ring_homomorphism(r,s) h /\ module s P /\ module r N
        ==> module s (left_tensor_module (r,s) h (P,N))`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:D group`; `e:B->D->D`; `N:C group#(A->C->C)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:D group,\a. (e:B->D->D) ((h:A->B) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:D group,e:B->D->D)`;
                 `N:C group#(A->C->C)`] LEFT_TENSOR_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
                 `N:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
                 `N:C group#(A->C->C)`] MODULE_TENSOR_MODULE) THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN
  REWRITE_TAC[module_def; LEFT_TENSOR_MODULE; FST; SND] THEN
  ABBREV_TAC
   `X = tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                         N:C group#(A->C->C))` THEN
  ABBREV_TAC
   `m = SND(left_tensor_module (r:A ring,s:B ring) (h:A->B)
             ((G:D group,e:B->D->D),N:C group#(A->C->C)))` THEN
  SUBGOAL_THEN
   `!c z. c IN ring_carrier s /\
          z IN group_carrier
                (FST(X:((D#C->A)->bool)group#
                       (A->((D#C->A)->bool)->((D#C->A)->bool))))
          ==> (m:B->((D#C->A)->bool)->((D#C->A)->bool)) c z IN
              group_carrier(FST X) /\
              !z'. z' IN group_carrier(FST X)
                   ==> m c (group_mul (FST X) z z') =
                       group_mul (FST X) (m c z) (m c z')`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:B` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR]; ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `module s (G:D group,e:B->D->D)`)))
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_1_SMUL] THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(x:(D#C->A)->bool) IN
    group_carrier(FST(X:((D#C->A)->bool)group#
                        (A->((D#C->A)->bool)->((D#C->A)->bool))))` THEN
  SPEC_TAC(`x:(D#C->A)->bool`,`x:(D#C->A)->bool`) THEN
  EXPAND_TAC "X" THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
  EXISTS_TAC `X:((D#C->A)->bool)group#
                (A->((D#C->A)->bool)->((D#C->A)->bool))` THEN
  ASM_REWRITE_TAC[FST] THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; MODULE_HOMOMORPHISM_ID; ETA_AX;
               MODULE_HOMOMORPHISM_GROUP_MUL_GEN] THEN
  ASM_SIMP_TAC[] THEN
  TRY(MP_TAC(ISPECL
   [`r:A ring`; `X:((D#C->A)->bool)group#
                  (A->((D#C->A)->bool)->((D#C->A)->bool))`;
    `X:((D#C->A)->bool)group#(A->((D#C->A)->bool)->((D#C->A)->bool))`;
    `X:((D#C->A)->bool)group#(A->((D#C->A)->bool)->((D#C->A)->bool))`]
   MODULE_HOMOMORPHISM_COMPOSE) THEN
   REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
   ASM_SIMP_TAC[ETA_AX] THEN NO_TAC));;

let LEFT_TENSOR_MODULE_RESTRICT = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)) a z.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        a IN ring_carrier r /\
        z IN group_carrier(FST(tensor_module r ((FST P,\a. SND P (h a)),N)))
        ==> SND(left_tensor_module (r,s) h (P,N)) (h a) z =
            SND(tensor_module r ((FST P,\a. SND P (h a)),N)) a z`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:D group`; `e:B->D->D`; `N:C group#(A->C->C)`;
                       `a:A`; `z:(D#C->A)->bool`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `module r (G:D group,\a. (e:B->D->D) ((h:A->B) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:D group,e:B->D->D)`;
                 `N:C group#(A->C->C)`; `(h:A->B) a`]
                LEFT_TENSOR_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
                 `N:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(z:(D#C->A)->bool) IN group_carrier(FST(tensor_module r
      ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),N:C group#(A->C->C))))` THEN
  SPEC_TAC(`z:(D#C->A)->bool`,`z:(D#C->A)->bool`) THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
  EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                               N:C group#(A->C->C))` THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_SCALAR_GEN;
               ETA_AX]);;

let LEFT_TENSOR_MODULE_RING_MODULE = prove
 (`!r s (h:A->B) (N:C group#(A->C->C)).
        left_tensor_module (r,s) h (ring_module s,N) =
        base_change_module (r,s) h N`,
  REWRITE_TAC[left_tensor_module; base_change_module; ring_module;
              algebra_module; FST; SND; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Cancellation: for an s-module P and an r-module N,                        *)
(* P (x)_s (s (x)_r N) ~= P (x)_r N as s-modules, with p (x) (c (x) n) |->   *)
(* (c p) (x) n and inverse p (x) n |-> p (x) (1 (x) n).                      *)
(* ------------------------------------------------------------------------- *)

let TENSOR_MODULE_BASE_CHANGE_CANCEL = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C)).
        ring_homomorphism(r,s) h /\ module s P /\ module r N
        ==> ?f g. module_isomorphism s
                   (tensor_module s (P,base_change_module (r,s) h N),
                    left_tensor_module (r,s) h (P,N)) f /\
                  module_isomorphism s
                   (left_tensor_module (r,s) h (P,N),
                    tensor_module s (P,base_change_module (r,s) h N)) g /\
                  (!z. z IN group_carrier
                             (FST(tensor_module s
                                   (P,base_change_module (r,s) h N)))
                       ==> g(f z) = z) /\
                  (!w. w IN group_carrier
                             (FST(tensor_module r
                                   ((FST P,\a. SND P (h a)),N)))
                       ==> f(g w) = w) /\
                  (!p c n. p IN group_carrier(FST P) /\
                           c IN ring_carrier s /\
                           n IN group_carrier(FST N)
                           ==> f(module_tensor s
                                  (P,base_change_module (r,s) h N) p
                                  (module_tensor r
                                    (algebra_module (r,s) h,N) c n)) =
                               module_tensor r ((FST P,\a. SND P (h a)),N)
                                             (SND P c p) n) /\
                  (!p n. p IN group_carrier(FST P) /\
                         n IN group_carrier(FST N)
                         ==> g(module_tensor r
                                ((FST P,\a. SND P (h a)),N) p n) =
                             module_tensor s
                              (P,base_change_module (r,s) h N) p
                              (module_tensor r (algebra_module (r,s) h,N)
                                             (ring_1 s) n))`,
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:B ring`; `h:A->B`] THEN
  ONCE_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`G:D group`; `e:B->D->D`; `N:C group#(A->C->C)`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module r (G:D group,\a. (e:B->D->D) ((h:A->B) a)) /\
    module r (algebra_module (r:A ring,s:B ring) (h:A->B)) /\
    module s (base_change_module (r:A ring,s:B ring) (h:A->B)
                                 (N:C group#(A->C->C))) /\
    module s (left_tensor_module (r:A ring,s:B ring) (h:A->B)
                                 ((G:D group,e:B->D->D),N:C group#(A->C->C))) /\
    (!c. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `s:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE];
      ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE];
      ASM_SIMP_TAC[MODULE_LEFT_TENSOR_MODULE];
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  MAP_EVERY (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `module s (G:D group,e:B->D->D)`)))
   [MODULE_SMUL; MODULE_ADD_SMUL; MODULE_MUL_SMUL; MODULE_1_SMUL;
    MODULE_SMUL_MUL; MODULE_SMUL_SMUL_SYM] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
                 `N:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
             REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
                 `N:C group#(A->C->C)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND]) THEN
  MP_TAC(ISPECL [`s:B ring`; `(G:D group,e:B->D->D)`;
                 `base_change_module (r:A ring,s:B ring) (h:A->B)
                                     (N:C group#(A->C->C))`]
                MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[FST; SND; BASE_CHANGE_MODULE]) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier s
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                               N:C group#(A->C->C)),
              tensor_module r (algebra_module (r,s) h,N))
             (SND(base_change_module (r,s) h N) c) /\
            (!c' n. c' IN ring_carrier s /\ n IN group_carrier(FST N)
                    ==> SND(base_change_module (r,s) h N) c
                         (module_tensor r (algebra_module (r,s) h,N) c' n) =
                        module_tensor r (algebra_module (r,s) h,N)
                         (ring_mul s c c') n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`;
                   `FST(N:C group#(A->C->C))`; `SND(N:C group#(A->C->C))`;
                   `c:B`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:D group,e:B->D->D)`;
                 `N:C group#(A->C->C)`] LEFT_TENSOR_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `(G:D group,e:B->D->D)`;
                 `N:C group#(A->C->C)`] LEFT_TENSOR_MODULE_RESTRICT) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `N:C group#(A->C->C)`]
                BASE_CHANGE_MODULE_RESTRICT) THEN
  ASM_REWRITE_TAC[FST; SND; LEFT_TENSOR_MODULE; BASE_CHANGE_MODULE] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `module r (FST(tensor_module s ((G:D group,e:B->D->D),
                   base_change_module (r:A ring,s:B ring) (h:A->B)
                                      (N:C group#(A->C->C)))),
              \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
                     (h a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `s:B ring`; `h:A->B`;
      `FST(tensor_module s ((G:D group,e:B->D->D),
            base_change_module (r:A ring,s:B ring) (h:A->B)
                               (N:C group#(A->C->C))))`;
      `SND(tensor_module s ((G:D group,e:B->D->D),
            base_change_module (r:A ring,s:B ring) (h:A->B)
                               (N:C group#(A->C->C))))`]
     MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:D group,\a. (e:B->D->D) ((h:A->B) a))`;
    `N:C group#(A->C->C)`;
    `(FST(tensor_module s ((G:D group,e:B->D->D),
           base_change_module (r:A ring,s:B ring) (h:A->B)
                              (N:C group#(A->C->C)))),
      \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
             (h a))`;
    `\p n. module_tensor s ((G:D group,e:B->D->D),
                            base_change_module (r:A ring,s:B ring) (h:A->B)
                                               (N:C group#(A->C->C))) p
            (module_tensor r (algebra_module (r,s) h,N) (ring_1 s) n)`]
   TENSOR_LIFT_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; FST; SND] THEN
    ASM_SIMP_TAC[RING_1] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `SND(tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                           N:C group#(A->C->C))) a
       (module_tensor r (algebra_module (r,s) h,N) (ring_1 s) y) =
      SND(base_change_module (r,s) h N) (h a)
       (module_tensor r (algebra_module (r,s) h,N) (ring_1 s) y)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_1]; ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  ABBREV_TAC
   `g = tensor_lift r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                       N:C group#(A->C->C))
         (FST(tensor_module s ((G,e),base_change_module (r,s) h N)),
          \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
                 (h a))
         (\p n. module_tensor s ((G,e),base_change_module (r,s) h N) p
                 (module_tensor r (algebra_module (r,s) h,N)
                                (ring_1 s) n))` THEN
  REWRITE_TAC[FST] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism s
     (left_tensor_module (r:A ring,s:B ring) (h:A->B)
                         ((G:D group,e:B->D->D),N:C group#(A->C->C)),
      tensor_module s ((G,e),base_change_module (r,s) h N))
     (g:((D#C->A)->bool)->((D#((B#C->A)->bool)->B)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE; FST; SND] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> rand(concl th) =
          `g:((D#C->A)->bool)->((D#((B#C->A)->bool)->B)->bool)`)) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:B`; `w:(D#C->A)->bool`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `(w:(D#C->A)->bool) IN group_carrier(FST(tensor_module r
        ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),N:C group#(A->C->C))))` THEN
    SPEC_TAC(`w:(D#C->A)->bool`,`w:(D#C->A)->bool`) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC
     `(FST(tensor_module s ((G:D group,e:B->D->D),
            base_change_module (r:A ring,s:B ring) (h:A->B)
                               (N:C group#(A->C->C)))),
       \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
              (h a))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                                   N:C group#(A->C->C))` THEN
      ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `(FST(tensor_module s ((G:D group,e:B->D->D),
              base_change_module (r:A ring,s:B ring) (h:A->B)
                                 (N:C group#(A->C->C)))),
         \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
                (h a))` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `s:B ring` THEN
      REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR_GEN; MODULE_TENSOR_MODULE];
      REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier G
        ==> module_homomorphism r
             (tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                               N:C group#(A->C->C)),
              tensor_module r ((G:D group,\a. (e:B->D->D) (h a)),N))
             (tensor_lift r (algebra_module (r,s) h,N)
               (tensor_module r ((G,\a. e (h a)),N))
               (\c n. module_tensor r ((G,\a. e (h a)),N) (e c p) n)) /\
            (!c n. c IN ring_carrier s /\ n IN group_carrier(FST N)
                   ==> tensor_lift r (algebra_module (r,s) h,N)
                        (tensor_module r ((G,\a. e (h a)),N))
                        (\c n. module_tensor r ((G,\a. e (h a)),N) (e c p) n)
                        (module_tensor r (algebra_module (r,s) h,N) c n) =
                       module_tensor r ((G,\a. e (h a)),N) (e c p) n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:D` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r:A ring,s:B ring) (h:A->B)`;
      `N:C group#(A->C->C)`;
      `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                        N:C group#(A->C->C))`;
      `\c n. module_tensor r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                              N:C group#(A->C->C)) (e c (p:D)) n`]
     TENSOR_LIFT_GEN) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; ALGEBRA_MODULE;
                    RING_ADDITIVE_GROUP] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MODULE_BILINEAR_GEN; ALGEBRA_MODULE; RING_ADDITIVE_GROUP;
                  FST; SND] THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `u (p:D) = tensor_lift r (algebra_module (r:A ring,s:B ring) (h:A->B),
                             N:C group#(A->C->C))
               (tensor_module r ((G:D group,\a. (e:B->D->D) (h a)),N))
               (\c n. module_tensor r ((G,\a. e (h a)),N) (e c p) n)` THEN
  SUBGOAL_THEN
   `!p q. p IN group_carrier G /\
          q IN group_carrier(FST(tensor_module r
                 (algebra_module (r:A ring,s:B ring) (h:A->B),
                  N:C group#(A->C->C))))
          ==> (u:D->((B#C->A)->bool)->((D#C->A)->bool)) p q IN
              group_carrier(FST(tensor_module r
                ((G:D group,\a. (e:B->D->D) (h a)),N)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `p:D` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      can (find_term ((=) `u:D->((B#C->A)->bool)->((D#C->A)->bool)`))
          (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_bilinear s
     ((G:D group,e:B->D->D),
      base_change_module (r:A ring,s:B ring) (h:A->B) (N:C group#(A->C->C)),
      left_tensor_module (r,s) h ((G,e),N))
     (u:D->((B#C->A)->bool)->((D#C->A)->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_ALT; BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
     [X_GEN_TAC `q:(B#C->A)->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE; FST; SND;
                  GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC
       `(q:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
          (algebra_module (r:A ring,s:B ring) (h:A->B),
           N:C group#(A->C->C))))` THEN
      SPEC_TAC(`q:(B#C->A)->bool`,`q:(B#C->A)->bool`) THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
      EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                                   N:C group#(A->C->C))` THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; ETA_AX; GROUP_MUL;
                   MODULE_HOMOMORPHISM_GROUP_MUL_GEN] THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN
      TRY(MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
          EXISTS_TAC `tensor_module r
            ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),N:C group#(A->C->C))` THEN
          ASM_SIMP_TAC[ETA_AX]);
      X_GEN_TAC `p:D` THEN DISCH_TAC THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE;
                  BASE_CHANGE_MODULE; FST; SND] THEN
      CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `p:D` o check (fun th ->
          is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
          can (find_term ((=) `u:D->((B#C->A)->bool)->((D#C->A)->bool)`))
              (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP
          MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`c:B`; `q:(B#C->A)->bool`] THEN STRIP_TAC THEN
      UNDISCH_TAC
       `(q:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
          (algebra_module (r:A ring,s:B ring) (h:A->B),
           N:C group#(A->C->C))))` THEN
      SPEC_TAC(`q:(B#C->A)->bool`,`q:(B#C->A)->bool`) THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
      EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                                   N:C group#(A->C->C))` THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE] THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THENL
       [EXISTS_TAC `tensor_module r
                      (algebra_module (r:A ring,s:B ring) (h:A->B),
                       N:C group#(A->C->C))`;
        EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                                     N:C group#(A->C->C))`] THEN
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:B ring`; `(G:D group,e:B->D->D)`;
    `base_change_module (r:A ring,s:B ring) (h:A->B) (N:C group#(A->C->C))`;
    `left_tensor_module (r:A ring,s:B ring) (h:A->B)
                        ((G:D group,e:B->D->D),N:C group#(A->C->C))`;
    `u:D->((B#C->A)->bool)->((D#C->A)->bool)`] TENSOR_LIFT_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MODULE_TENSOR_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE; FST] THEN
  ABBREV_TAC
   `f = tensor_lift s ((G:D group,e:B->D->D),
                       base_change_module (r:A ring,s:B ring) (h:A->B)
                                          (N:C group#(A->C->C)))
                      (left_tensor_module (r,s) h ((G,e),N))
                      (u:D->((B#C->A)->bool)->((D#C->A)->bool))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!p:D. p IN group_carrier G
          ==> module_homomorphism r
               (tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                                 N:C group#(A->C->C)),
                (FST(tensor_module s ((G:D group,e:B->D->D),
                      base_change_module (r,s) h N)),
                 \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
                        (h a)))
               (\q. module_tensor s ((G,e),base_change_module (r,s) h N) p q)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:D` THEN DISCH_TAC THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
                FORALL_IN_IMAGE; FST; SND] THEN
    ASM_SIMP_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `q:(B#C->A)->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `SND(tensor_module r (algebra_module (r:A ring,s:B ring) (h:A->B),
                           N:C group#(A->C->C))) a q =
      SND(base_change_module (r,s) h N) (h a) q`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(tensor_module s ((G:D group,e:B->D->D),
                base_change_module (r:A ring,s:B ring) (h:A->B)
                                   (N:C group#(A->C->C)))))
        ==> (g:((D#C->A)->bool)->((D#((B#C->A)->bool)->B)->bool))
             ((f:((D#((B#C->A)->bool)->B)->bool)->((D#C->A)->bool)) z) = z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `tensor_module s ((G:D group,e:B->D->D),
                  base_change_module (r:A ring,s:B ring) (h:A->B)
                                     (N:C group#(A->C->C)))` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `left_tensor_module (r:A ring,s:B ring) (h:A->B)
                    ((G:D group,e:B->D->D),N:C group#(A->C->C))` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[BASE_CHANGE_MODULE; FST] THEN
    MAP_EVERY X_GEN_TAC [`p:D`; `q:(B#C->A)->bool`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `(q:(B#C->A)->bool) IN group_carrier(FST(tensor_module r
        (algebra_module (r:A ring,s:B ring) (h:A->B),
         N:C group#(A->C->C))))` THEN
    SPEC_TAC(`q:(B#C->A)->bool`,`q:(B#C->A)->bool`) THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC
     `(FST(tensor_module s ((G:D group,e:B->D->D),
            base_change_module (r:A ring,s:B ring) (h:A->B)
                               (N:C group#(A->C->C)))),
       \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
              (h a))` THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                                   N:C group#(A->C->C))` THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    MAP_EVERY X_GEN_TAC [`c:B`; `n:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `module_tensor r (algebra_module (r:A ring,s:B ring) (h:A->B),
                       N:C group#(A->C->C)) c n =
      SND(base_change_module (r,s) h N) c
       (module_tensor r (algebra_module (r,s) h,N) (ring_1 s) n)`
    (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[RING_1; RING_MUL_RID]; ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((FST(tensor_module s ((G:D group,e:B->D->D),
            base_change_module (r:A ring,s:B ring) (h:A->B)
                               (N:C group#(A->C->C)))),
       \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N)) (h a)),
      tensor_module r ((G,\a. e (h a)),N))
     (f:((D#((B#C->A)->bool)->B)->bool)->((D#C->A)->bool))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      rand(concl th) =
      `f:((D#((B#C->A)->bool)->B)->bool)->((D#C->A)->bool)`)) THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE; FST; SND;
                GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(tensor_module r
                ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),N:C group#(A->C->C))))
        ==> (f:((D#((B#C->A)->bool)->B)->bool)->((D#C->A)->bool))
             ((g:((D#C->A)->bool)->((D#((B#C->A)->bool)->B)->bool)) w) = w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN THEN
    EXISTS_TAC `tensor_module r ((G:D group,\a. (e:B->D->D) ((h:A->B) a)),
                                 N:C group#(A->C->C))` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_HOMOMORPHISM_ID] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `(FST(tensor_module s ((G:D group,e:B->D->D),
              base_change_module (r:A ring,s:B ring) (h:A->B)
                                 (N:C group#(A->C->C)))),
         \a. SND(tensor_module s ((G,e),base_change_module (r,s) h N))
                (h a))` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FST] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_1]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`f:((D#((B#C->A)->bool)->B)->bool)->((D#C->A)->bool)`;
    `g:((D#C->A)->bool)->((D#((B#C->A)->bool)->B)->bool)`] THEN
  MP_TAC(ISPECL
   [`s:B ring`;
    `tensor_module s ((G:D group,e:B->D->D),
       base_change_module (r:A ring,s:B ring) (h:A->B) (N:C group#(A->C->C)))`;
    `left_tensor_module (r:A ring,s:B ring) (h:A->B)
                        ((G:D group,e:B->D->D),N:C group#(A->C->C))`;
    `f:((D#((B#C->A)->bool)->B)->bool)->((D#C->A)->bool)`;
    `g:((D#C->A)->bool)->((D#((B#C->A)->bool)->B)->bool)`]
   MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ASM_REWRITE_TAC[LEFT_TENSOR_MODULE; FST; SND] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The r-module underlying left_tensor_module (r,s) h (P,N) is the tensor    *)
(* product (P viewed over r) (x)_r N, so s-linear maps into or out of it are *)
(* r-linear maps into or out of that tensor product.                         *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_INTO_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (M:K group#(B->K->K)) f.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        module_homomorphism s (M,left_tensor_module (r,s) h (P,N)) f
        ==> module_homomorphism r
             ((FST M,\a. SND M (h a)),
              tensor_module r ((FST P,\a. SND P (h a)),N)) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE; FST; SND;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC LEFT_TENSOR_MODULE_RESTRICT THEN
  ASM_SIMP_TAC[]);;

let MODULE_HOMOMORPHISM_FROM_LEFT_TENSOR_MODULE = prove
 (`!r s (h:A->B) (P:D group#(B->D->D)) (N:C group#(A->C->C))
     (M:K group#(B->K->K)) g.
        ring_homomorphism(r,s) h /\ module s P /\ module r N /\
        module_homomorphism s (left_tensor_module (r,s) h (P,N),M) g
        ==> module_homomorphism r
             (tensor_module r ((FST P,\a. SND P (h a)),N),
              (FST M,\a. SND M (h a))) g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; LEFT_TENSOR_MODULE; FST; SND] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `w:(D#C->A)->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `h:A->B`; `P:D group#(B->D->D)`;
                 `N:C group#(A->C->C)`; `a:A`; `w:(D#C->A)->bool`]
                LEFT_TENSOR_MODULE_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Duality for finite free modules: the toolkit for Cartier duality.         *)
(*                                                                           *)
(* dual_module r M = Hom_r(M,r) is in modules.ml, with DUAL_MODULE, which    *)
(* unfolds it for a general M. Transposes: dual_module_map M f is            *)
(* contravariant, functorial and an isomorphism when f is. Dual bases: for   *)
(* finite k, evaluation on the basis is an isomorphism (free_module r k)* =  *)
(* free_module r k (MODULE_ISOMORPHISM_DUAL_FREE_MODULE), and a module with  *)
(* a finite basis b is isomorphic to free_module r b                         *)
(* (MODULE_ISOMORPHISM_FREE_MODULE_BASIS, modules.ml). Biduality:            *)
(* dual_module_eval r M : M -> M** is an isomorphism when M has a finite     *)
(* basis (MODULE_ISOMORPHISM_DUAL_MODULE_EVAL). The dual of a tensor         *)
(* product: dual_tensor_map r (M,N) : M* (x) N* -> (M (x) N)*, sending       *)
(* f (x) g to x (x) y |-> f(x) g(y), is natural, and an isomorphism when M   *)
(* and N have finite bases (MODULE_ISOMORPHISM_DUAL_TENSOR_MAP). Rank: the   *)
(* dual of a module with a finite basis b has a finite basis of the same     *)
(* size CARD b (DUAL_MODULE_FINITE_BASIS).                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Transposes: dual_module_map M f sends a functional ph on N to ph o f,     *)
(* restricted to M. It is a homomorphism N* -> M* (DUAL_MODULE_MAP),         *)
(* injective on the functionals of an algebra s' when f maps the ring s onto *)
(* s' (DUAL_MODULE_MAP_EPIMORPHISM_INJECTIVE), functorial                    *)
(* (DUAL_MODULE_MAP_ID, DUAL_MODULE_MAP_COMPOSE), and an isomorphism when f  *)
(* is (MODULE_ISOMORPHISM_DUAL_MODULE_MAP). Dual modules in general form     *)
(* (DUAL_MODULE, IN_DUAL_MODULE) and isomorphisms recognized from an inverse *)
(* function or by cancelling isomorphisms on either side are in modules.ml.  *)
(* ------------------------------------------------------------------------- *)

let dual_module_map = new_definition
 `dual_module_map (M:B group#(A->B->B)) (f:B->C) =
        \ph:C->A. RESTRICTION (group_carrier(FST M)) (\x. ph(f x))`;;

let DUAL_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_homomorphism r (M,N) f
        ==> module_homomorphism r (dual_module r N,dual_module r M)
                                  (dual_module_map M f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> (f:B->C) x IN group_carrier(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`] DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [MODULE_HOMOMORPHISM_GEN] THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                  dual_module_map] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ph:C->A` THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `N:C group#(A->C->C)` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED];
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED]]);;

let DUAL_MODULE_MAP_EPIMORPHISM_INJECTIVE = prove
 (`!k s s' (h:A->B) (h':A->C) f p q.
        ring_homomorphism(k,s') h' /\
        IMAGE f (ring_carrier s) = ring_carrier s' /\
        p IN group_carrier(FST(dual_module k (algebra_module (k,s') h'))) /\
        q IN group_carrier(FST(dual_module k (algebra_module (k,s') h'))) /\
        dual_module_map (algebra_module (k,s) h) f p =
        dual_module_map (algebra_module (k,s) h) f q
        ==> p = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ALGEBRA_MODULE o
    check (fun th -> concl th =
           `ring_homomorphism(k:A ring,s':C ring) h'`)) THEN
  DISCH_THEN(fun th ->
             RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP IN_DUAL_MODULE th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:C` THEN
  ASM_CASES_TAC `(y:C) IN ring_carrier s'` THENL
   [UNDISCH_TAC `(y:C) IN ring_carrier s'` THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
        check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
          (let f,_ = strip_comb(lhs(concl th)) in is_const f &&
           fst(dest_const f) = "IMAGE"))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
        is_eq(concl th) && is_comb(lhs(concl th)) &&
        (let f,_ = strip_comb(lhs(concl th)) in is_const f &&
         fst(dest_const f) = "dual_module_map"))) THEN
      ASM_REWRITE_TAC[dual_module_map; RESTRICTION; ALGEBRA_MODULE;
                      RING_ADDITIVE_GROUP];
    SUBGOAL_THEN `(p:C->A) IN EXTENSIONAL (ring_carrier s') /\
                    (q:C->A) IN EXTENSIONAL (ring_carrier s')` MP_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[EXTENSIONAL; IN_ELIM_THM] THEN
        DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `y:C`)) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let DUAL_MODULE_MAP_ID = prove
 (`!r (M:B group#(A->B->B)) ph.
        module r M /\ ph IN group_carrier(FST(dual_module r M))
        ==> dual_module_map M (\x. x) ph = ph`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM; dual_module_map; ETA_AX;
               RESTRICTION_FIXPOINT]);;

let DUAL_MODULE_MAP_COMPOSE = prove
 (`!(M:B group#(A->B->B)) (N:C group#(A->C->C)) (f:B->C) (g:C->D)
    (ph:D->A).
        (!x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N))
        ==> dual_module_map M (g o f) ph =
            dual_module_map M f (dual_module_map N g ph)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dual_module_map; o_THM] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let MODULE_ISOMORPHISM_DUAL_MODULE_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f.
        module r M /\ module r N /\ module_isomorphism r (M,N) f
        ==> module_isomorphism r (dual_module r N,dual_module r M)
                                 (dual_module_map M f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`; `e':A->C->C`;
    `f:B->C`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `e':A->C->C`; `f:B->C`] MODULE_ISOMORPHISM_INVERSE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:C->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G ==> (f:B->C) x IN group_carrier H) /\
    (!y. y IN group_carrier H ==> (g:C->B) y IN group_carrier G)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_isomorphism (r:A ring)
                  ((G,(e:A->B->B)),(H,(e':A->C->C))) (f:B->C)` THEN
    UNDISCH_TAC `module_isomorphism (r:A ring)
                  ((H,(e':A->C->C)),(G,(e:A->B->B))) (g:C->B)` THEN
    REWRITE_TAC[module_isomorphism; module_homomorphism;
                group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (H:C group,(e':A->C->C))`;
                 `dual_module r (G:B group,(e:A->B->B))`;
                 `dual_module_map (G:B group,(e:A->B->B)) (f:B->C)`;
                 `dual_module_map (H:C group,(e':A->C->C)) (g:C->B)`]
    MODULE_ISOMORPHISM_FROM_INVERSES_GEN) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[DUAL_MODULE_MAP; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,(e:A->B->B))`] DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(H:C group,(e':A->C->C))`] DUAL_MODULE) THEN
  ASM_REWRITE_TAC[FST] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[IN_ELIM_THM; dual_module_map] THEN CONJ_TAC THENL
   [X_GEN_TAC `ph:C->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(H:C group)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED];
    X_GEN_TAC `ph:B->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `group_carrier(G:B group)` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION_DEFINED]]);;

(* ------------------------------------------------------------------------- *)
(* Dual bases and biduality. For finite k, a functional on free_module r k   *)
(* is determined by its values on the basis, and all values occur            *)
(* (MODULE_ISOMORPHISM_DUAL_FREE_MODULE; the inverse is the pairing x |-> (y *)
(* |-> sum_i y_i x_i)). A finite basis b of M gives M = free_module r b. The *)
(* evaluation map dual_module_eval r M is natural. For free_module r k it is *)
(* the transpose of the dual-basis isomorphism composed with its inverse; in *)
(* general it is an isomorphism by transport along the basis. The mu_p       *)
(* pairing: for a finite module M over the field r with p elements, p prime, *)
(* and an element rt of order p in a field k0, b,m |-> rt^b(m) is            *)
(* bihomomorphic from the dual of M and M into k0^x, twisted linear in the   *)
(* scalars and perfect (DUAL_MODULE_ROOT_OF_UNITY_PAIRING).                  *)
(* The proof: char r = p, ring_of_num r is onto, the p-th roots of unity are *)
(* the powers of rt (ROOTS_OF_UNITY_BOUND), M has a finite basis, and a      *)
(* functional on the dual is evaluation at a unique m                        *)
(* (MODULE_ISOMORPHISM_DUAL_MODULE_EVAL).                                    *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_DUAL_FREE_MODULE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k
        ==> module_isomorphism r
             (dual_module r (free_module r k),free_module r k)
             (\f. RESTRICTION k (\i. f(free_module_basis r k i))) /\
            module_isomorphism r
             (free_module r k,dual_module r (free_module r k))
             (\x. RESTRICTION (group_carrier(FST(free_module r k)))
                    (\y. group_sum (ring_additive_group r) k
                           (\i. ring_mul r (y i) (x i))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`]
    DUAL_MODULE) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_FROM_INVERSE THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN REPEAT CONJ_TAC THENL
   [GEN_REWRITE_TAC I [MODULE_HOMOMORPHISM_GEN] THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_DUAL_MODULE;
             MODULE_FREE_MODULE] THEN
    ASM_REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `f:(K->A)->A` THEN STRIP_TAC THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
      REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`f:(K->A)->A`; `g:(K->A)->A`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE];
      MAP_EVERY X_GEN_TAC [`a:A`; `f:(K->A)->A`] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE]];
    X_GEN_TAC `y:K->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `y IN EXTENSIONAL k /\ !i. i IN k ==> (y:K->A) i IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:K->A) IN group_carrier(FST(free_module r k))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN SIMP_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `y:K->A`]
      MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
                    RING_ADDITIVE_GROUP] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL] THEN
      SIMP_TAC[MODULE_HOMOMORPHISM_RESTRICTION_GEN; MODULE_FREE_MODULE] THEN
      ASM_REWRITE_TAC[ring_module];
      MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
      MATCH_MP_TAC GROUP_SUM_FREE_MODULE_BASIS THEN
      ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE;
                      RING_ADDITIVE_GROUP]];
    X_GEN_TAC `f:(K->A)->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `group_carrier(FST(free_module (r:A ring) (k:K->bool)))` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `z:K->A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `ring_additive_group r:A group`;
                   `ring_mul r:A->A->A`; `f:(K->A)->A`; `z:K->A`]
      MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REWRITE_RULE[ring_module] MODULE_RING_MODULE] THEN
      ASM_REWRITE_TAC[GSYM ring_module];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION_DEFINED]]);;

let DUAL_FREE_MODULE_EXPANSION = prove
 (`!(r:A ring) (k:K->bool) f x.
        f IN group_carrier(FST(dual_module r (free_module r k))) /\
        x IN group_carrier(FST(free_module r k))
        ==> f x = group_sum (ring_additive_group r) k
                   (\i. ring_mul r (x i) (f(free_module_basis r k i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `ring_additive_group r:A group`;
                 `ring_mul r:A->A->A`; `f:(K->A)->A`; `x:K->A`]
    MODULE_HOMOMORPHISM_FREE_MODULE_EXPANSION) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  UNDISCH_TAC
   `f IN group_carrier(FST(dual_module (r:A ring)
                                (free_module r (k:K->bool))))` THEN
  SIMP_TAC[DUAL_MODULE; MODULE_FREE_MODULE; IN_ELIM_THM]);;

let dual_module_eval = new_definition
 `dual_module_eval r (M:B group#(A->B->B)) =
        \x:B. RESTRICTION (group_carrier(FST(dual_module r M))) (\f. f x)`;;

let DUAL_MODULE_EVAL = prove
 (`!r (M:B group#(A->B->B)).
        module r M
        ==> module_homomorphism r (M,dual_module r (dual_module r M))
                                  (dual_module_eval r M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_DUAL_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] DUAL_MODULE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!f:B->A. f IN group_carrier(FST(dual_module r M))
             ==> (!x. x IN group_carrier(FST M) ==> f x IN ring_carrier r) /\
                 (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST M)
                        ==> f(group_mul (FST M) x y) =
                            ring_add r (f x) (f y)) /\
                 (!a x. a IN ring_carrier r /\ x IN group_carrier(FST M)
                        ==> f(SND M a x) = ring_mul r a (f x))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    MODULE_SMUL_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [MODULE_HOMOMORPHISM_GEN] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              dual_module_eval] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
       `RESTRICTION (group_carrier(FST(dual_module r M)))
          (\f:B->A. f x)`] IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; GROUP_MUL];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
      DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    ASM_SIMP_TAC[RESTRICTION_DEFINED; MODULE_SMUL_GEN]]);;

let DUAL_MODULE_EVAL_NATURAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f x.
        module r M /\ module r N /\ module_homomorphism r (M,N) f /\
        x IN group_carrier(FST M)
        ==> dual_module_map (dual_module r N) (dual_module_map M f)
              (dual_module_eval r M x) =
            dual_module_eval r N (f x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[dual_module_eval; RESTRICTION_EXTENSION] THEN
  REWRITE_TAC[dual_module_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:C->A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `f:B->C`] DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              dual_module_map] THEN
  DISCH_THEN(MP_TAC o SPEC `g:C->A` o CONJUNCT1) THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED]);;

let MODULE_ISOMORPHISM_DUAL_MODULE_EVAL_FREE = prove
 (`!(r:A ring) (k:K->bool).
        FINITE k
        ==> module_isomorphism r
             (free_module r k,dual_module r (dual_module r (free_module r k)))
             (dual_module_eval r (free_module r k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D = \f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis r k i))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
    `dual_module r (dual_module r (free_module (r:A ring) (k:K->bool)))`;
    `dual_module r (free_module (r:A ring) (k:K->bool))`;
    `dual_module_eval r (free_module (r:A ring) (k:K->bool))`;
    `D:((K->A)->A)->K->A`;
    `dual_module_map (dual_module r (free_module (r:A ring) (k:K->bool)))
                     (D:((K->A)->A)->K->A)`]
   MODULE_ISOMORPHISM_CANCEL_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_DUAL_MODULE;
               MODULE_ISOMORPHISM_DUAL_MODULE_MAP] THEN
  X_GEN_TAC `f:(K->A)->A` THEN DISCH_TAC THEN
  REWRITE_TAC[dual_module_eval; dual_module_map; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `g:(K->A)->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h. h IN group_carrier(FST(dual_module r (free_module r k)))
        ==> (D:((K->A)->A)->K->A) h IN group_carrier(FST(free_module r k)) /\
            !i. i IN k ==> D h i = h(free_module_basis r k i) /\
                           h(free_module_basis r k i) IN ring_carrier r`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:(K->A)->A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `module_isomorphism r
       (dual_module r (free_module r k),free_module (r:A ring) (k:K->bool))
       (D:((K->A)->A)->K->A)` THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[RESTRICTION_DEFINED] THEN
      MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                     `h:(K->A)->A`] IN_DUAL_MODULE) THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
      DISCH_THEN(MP_TAC o SPEC `free_module_basis (r:A ring) (k:K->bool) i` o
        CONJUNCT1 o CONJUNCT2) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(MATCH_MP th (ASSUME
     `f IN group_carrier(FST(dual_module (r:A ring)
                              (free_module r (k:K->bool))))`)) THEN
    MP_TAC(MATCH_MP th (ASSUME
     `g IN group_carrier(FST(dual_module (r:A ring)
                              (free_module r (k:K->bool))))`))) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `g:(K->A)->A`;
                 `(D:((K->A)->A)->K->A) f`] DUAL_FREE_MODULE_EXPANSION) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `f:(K->A)->A`;
                 `(D:((K->A)->A)->K->A) g`] DUAL_FREE_MODULE_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]);;

let MODULE_ISOMORPHISM_DUAL_MODULE_EVAL = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> module_isomorphism r (M,dual_module r (dual_module r M))
                                 (dual_module_eval r M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = \c:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (c x) x)` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `dual_module r (dual_module r (M:B group#(A->B->B)))`;
    `free_module (r:A ring) (b:B->bool)`;
    `dual_module_eval r (M:B group#(A->B->B))`; `u:(B->A)->B`;
    `dual_module_map (dual_module r (M:B group#(A->B->B)))
       (dual_module_map (free_module (r:A ring) (b:B->bool)) (u:(B->A)->B)) o
     dual_module_eval r (free_module (r:A ring) (b:B->bool))`]
   MODULE_ISOMORPHISM_CANCEL_RIGHT) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_DUAL_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
      `dual_module r (dual_module r (free_module (r:A ring) (b:B->bool)))`;
      `dual_module r (dual_module r (M:B group#(A->B->B)))`;
      `dual_module_eval r (free_module (r:A ring) (b:B->bool))`;
      `dual_module_map (dual_module r (M:B group#(A->B->B)))
        (dual_module_map (free_module (r:A ring) (b:B->bool))
                         (u:(B->A)->B))`]
     MODULE_ISOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_DUAL_MODULE_EVAL_FREE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE];
    X_GEN_TAC `z:B->A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC DUAL_MODULE_EVAL_NATURAL THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

let DUAL_MODULE_ROOT_OF_UNITY_PAIRING = prove
 (`!p (k0:B ring) rt (r:K ring) (M:X group#(K->X->X)).
     prime p /\ field k0 /\ rt IN ring_carrier k0 /\ ring_order k0 rt = p /\
     field r /\ FINITE(ring_carrier r) /\ CARD(ring_carrier r) = p /\
     module r M /\ FINITE(group_carrier(FST M))
     ==> (!b. b IN group_carrier(FST(dual_module r M))
              ==> group_homomorphism (FST M,unit_group k0)
                   (\m. ring_pow k0 rt (@n. ring_of_num r n = b m))) /\
         (!m. m IN group_carrier(FST M)
              ==> group_homomorphism (FST(dual_module r M),unit_group k0)
                   (\b. ring_pow k0 rt (@n. ring_of_num r n = b m))) /\
         (!b m e. b IN group_carrier(FST(dual_module r M)) /\
                  m IN group_carrier(FST M)
                  ==> ring_pow k0 rt
                       (@n. ring_of_num r n =
                            ring_mul r (ring_of_num r e) (b m)) =
                      ring_pow k0 (ring_pow k0 rt
                                    (@n. ring_of_num r n = b m)) e) /\
         (!c. group_homomorphism (FST(dual_module r M),unit_group k0) c
              ==> ?!m. m IN group_carrier(FST M) /\
                       !b. b IN group_carrier(FST(dual_module r M))
                           ==> ring_pow k0 rt (@n. ring_of_num r n = b m) =
                               c b)`,
  let mentions s th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = s)) (concl th) in
  let eqv_check th =
    is_forall(concl th) && mentions "ring_pow" th &&
    mentions "ring_of_num" th && not(mentions "@" th) in
  let mu_finite_basis = prove
   (`!r (M:B group#(A->B->B)).
          field r /\ module r M /\ FINITE(group_carrier(FST M))
          ==> ?b. FINITE b /\ module_basis r M b`,
    REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
    MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `?n s. s SUBSET group_carrier G /\
            module_span r (G,e:A->B->B) s = group_carrier G /\ CARD s = n`
    MP_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`CARD(group_carrier(G:B group))`; `group_carrier(G:B group)`] THEN
      ASM_SIMP_TAC[SUBSET_REFL; MODULE_SPAN_EQ_SELF; SUBMODULE_CARRIER];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC) (LABEL_TAC "MIN"))) THEN
    EXISTS_TAC `s:B->bool` THEN
    SUBGOAL_THEN `FINITE(s:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[module_basis; module_independent] THEN
    MAP_EVERY X_GEN_TAC [`t:B->bool`; `c:B->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN s` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "MIN" (MP_TAC o SPEC `CARD(s DELETE (a:B))`) THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> (p ==> ~q) ==> F`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_DELETE] THEN
      SUBGOAL_THEN `~(CARD(s:B->bool) = 0)` MP_TAC THENL
       [ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ASM_ARITH_TAC];
      ALL_TAC] THEN
    EXISTS_TAC `s DELETE (a:B)` THEN
    REPEAT CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC; REFL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`;
                   `\x:B. if x IN t then (c:B->A) x else ring_0 r`; `a:B`]
      MODULE_SPAN_DELETE_UNIT_RELATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        TRANS_TAC EQ_TRANS
         `group_sum (G:B group) t
           (\x:B. (e:A->B->B) (if x IN t then (c:B->A) x else ring_0 r) x)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
          CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(MATCH_MP MODULE_0_SMUL
           (ASSUME `module (r:A ring) (G:B group,e:A->B->B)`)) THEN
          ASM SET_TAC[];
          ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `group_sum (G:B group) t (\x:B. (e:A->B->B) ((c:B->A) x) x)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[];
          FIRST_ASSUM ACCEPT_TAC];
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_UNIT]];
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* r is the prime field: characteristic p, and ring_of_num r is onto.    *)
  SUBGOAL_THEN `ring_char(r:K ring) = p` ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:K ring` RING_CHAR_DIVIDES_ORDER) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `prime p` THEN REWRITE_TAC[prime] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_char(r:K ring)` o CONJUNCT2) THEN
    MATCH_MP_TAC(TAUT `~p ==> (q ==> p \/ r) ==> q ==> r`) THEN
    REWRITE_TAC[RING_CHAR_EQ_1; TRIVIAL_RING_10] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(r:K ring) ==> ?n. ring_of_num r n = a`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE (ring_of_num (r:K ring)) {n | n < p} = ring_carrier r`
     (fun th -> REWRITE_TAC[GSYM th; IN_IMAGE] THEN MESON_TAC[]) THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_OF_NUM] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {n:num | n < p}` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN MESON_TAC[CONG_IMP_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(r:K ring)
        ==> ring_of_num r (@n. ring_of_num r n = a) = a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* rt is a unit of order p; its powers agree as ring_of_num r agrees.    *)
  SUBGOAL_THEN `ring_unit (k0:B ring) rt` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:B ring`; `rt:B`] RING_POW_RING_ORDER) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; FIELD_NONTRIVIAL; GSYM TRIVIAL_RING_10] THEN
    ASM_MESON_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. ring_pow (k0:B ring) rt m = ring_pow k0 rt n <=>
          ring_of_num (r:K ring) m = ring_of_num r n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ; RING_OF_NUM_EQ; RING_UNIT_IMP_REGULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a n. a IN ring_carrier(r:K ring) /\ ring_of_num r n = a
          ==> ring_pow (k0:B ring) rt (@n. ring_of_num r n = a) =
              ring_pow k0 rt n`
  (LABEL_TAC "KA") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow (k0:B ring) rt n IN group_carrier(unit_group k0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_POW]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_DUAL_MODULE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!b x. b IN group_carrier(FST(dual_module r M)) /\
          x IN group_carrier(FST M)
          ==> (b:X->K) x IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DUAL_MODULE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* (1) bihomomorphic in m.                                             *)
    X_GEN_TAC `b:X->K` THEN DISCH_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:X`; `y:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(b:X->K) (group_mul (FST(M:X group#(K->X->X))) x y) =
      ring_add r (b x) (b y)`
    SUBST1_TAC THENL [ASM_SMT_TAC[IN_DUAL_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[UNIT_GROUP; GSYM RING_POW_ADD; RING_OF_NUM_ADD; RING_ADD];
    (* (2) bihomomorphic in b.                                             *)
    X_GEN_TAC `m:X` THEN DISCH_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`b1:X->K`; `b2:X->K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DUAL_MODULE_APPLY; UNIT_GROUP; GSYM RING_POW_ADD;
                 RING_OF_NUM_ADD; RING_ADD];
    (* (3) the twist.                                                       *)
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_POW_POW; RING_MUL; RING_OF_NUM; RING_OF_NUM_MUL] THEN
    ASM_SMT_TAC[RING_MUL_SYM; RING_OF_NUM];
    ALL_TAC] THEN
  (* (4) perfect: the values of c are p-th roots of unity, i.e. powers of *)
  (* rt, and their exponents form a functional on the dual, which is      *)
  (* evaluation at a unique m (M has a finite basis).                      *)
  X_GEN_TAC `ch:(X->K)->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier k0 /\ ring_pow k0 y p = ring_1 k0
        ==> ?i. y = ring_pow (k0:B ring) rt i`
  (LABEL_TAC "ROOTS") THENL
   [SUBGOAL_THEN
     `IMAGE (ring_pow (k0:B ring) rt) {i | i < p} =
      {y | y IN ring_carrier k0 /\ ring_pow k0 y p = ring_1 k0}`
     (fun th -> X_GEN_TAC `y:B` THEN DISCH_TAC THEN
                MP_TAC(SPEC `y:B`
                  (REWRITE_RULE[EXTENSION; IN_IMAGE; IN_ELIM_THM] th)) THEN
                ASM_REWRITE_TAC[] THEN MESON_TAC[]) THEN
    MP_TAC(ISPECL [`k0:B ring`; `p:num`] ROOTS_OF_UNITY_BOUND) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_GE_2;
                 ARITH_RULE `2 <= p ==> 1 <= p`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (ring_pow (k0:B ring) rt) {i | i < p} SUBSET
      {y | y IN ring_carrier k0 /\ ring_pow k0 y p = ring_1 k0}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
      REWRITE_TAC[SYM(ISPECL [`k0:B ring`; `rt:B`] RING_POW_0)] THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `CARD(IMAGE (ring_pow (k0:B ring) rt) {i | i < p}) = p`
    ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `CARD {i:num | i < p}` THEN
      CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CARD_NUMSEG_LT]] THEN
      MATCH_MP_TAC CARD_IMAGE_INJ THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN MESON_TAC[CONG_IMP_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`IMAGE (ring_pow (k0:B ring) rt) {i | i < p}`;
      `{y | y IN ring_carrier k0 /\ ring_pow k0 y p = ring_1 (k0:B ring)}`]
     CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(FST(dual_module r M))
        ==> ?i. (ch:(X->K)->B) b = ring_pow k0 rt i`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:X->K` THEN DISCH_TAC THEN USE_THEN "ROOTS" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(ch:(X->K)->B) b IN group_carrier(unit_group k0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
        check (fun th -> can (find_term ((=) `ch:(X->K)->B`)) (concl th) &&
                         not(is_forall(concl th)))) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(ch:(X->K)->B) b IN group_carrier(unit_group k0)` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM UNIT_GROUP_POW] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th)
        (ASSUME `(b:X->K) IN group_carrier(FST(dual_module r M))`))]) THEN
    SUBGOAL_THEN
     `group_pow (FST(dual_module r M)) b p =
      group_id(FST(dual_module (r:K ring) (M:X group#(K->X->X))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:K ring`; `FST(dual_module (r:K ring)
                                       (M:X group#(K->X->X)))`;
                     `SND(dual_module (r:K ring) (M:X group#(K->X->X)))`]
        MODULE_OF_NUM_SMUL) THEN
      MP_TAC(ISPECL [`r:K ring`; `FST(dual_module (r:K ring)
                                       (M:X group#(K->X->X)))`;
                     `SND(dual_module (r:K ring) (M:X group#(K->X->X)))`]
        MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(fun th ->
        DISCH_THEN(MP_TAC o SPECL [`p:num`; `b:X->K`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        MP_TAC th) THEN
      SUBGOAL_THEN `ring_of_num (r:K ring) p = ring_0 r` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM RING_OF_NUM_0; RING_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(FST(dual_module r M))
        ==> ring_pow (k0:B ring) rt (@i. (ch:(X->K)->B) b = ring_pow k0 rt i) =
            ch b`
  (LABEL_TAC "CHS") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN CONV_TAC SELECT_CONV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `phl = RESTRICTION (group_carrier(FST(dual_module r M)))
           (\b. ring_of_num (r:K ring)
                 (@i. (ch:(X->K)->B) b = ring_pow (k0:B ring) rt i))` THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(FST(dual_module r M))
        ==> phl b = ring_of_num (r:K ring)
                     (@i. (ch:(X->K)->B) b = ring_pow (k0:B ring) rt i)`
  (LABEL_TAC "PHL") THENL
   [EXPAND_TAC "phl" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `phl IN group_carrier(FST(dual_module r (dual_module (r:K ring)
                                              (M:X group#(K->X->X)))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:K ring`; `dual_module (r:K ring) (M:X group#(K->X->X))`;
                   `phl:(X->K)->K`] IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "phl" THEN REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL];
      ASM_SIMP_TAC[RING_OF_NUM];
      MAP_EVERY X_GEN_TAC [`b1:X->K`; `b2:X->K`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM RING_OF_NUM_ADD] THEN
      FIRST_ASSUM((fun th -> ONCE_REWRITE_TAC[GSYM th]) o check eqv_check) THEN
      TRANS_TAC EQ_TRANS
       `(ch:(X->K)->B) (group_mul (FST(dual_module r M)) b1 b2)` THEN
      CONJ_TAC THENL
       [USE_THEN "CHS" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
        check (fun th -> can (find_term ((=) `ch:(X->K)->B`)) (concl th) &&
                         not(is_forall(concl th)))) THEN
      ASM_SIMP_TAC[UNIT_GROUP];
      MAP_EVERY X_GEN_TAC [`a:K`; `b:X->K`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `?e. ring_of_num (r:K ring) e = a`
        (X_CHOOSE_THEN `e:num` (SUBST_ALL_TAC o SYM)) THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:K ring`; `FST(dual_module (r:K ring)
                                       (M:X group#(K->X->X)))`;
                     `SND(dual_module (r:K ring) (M:X group#(K->X->X)))`]
        MODULE_OF_NUM_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(b:X->K) IN group_carrier(FST(dual_module r M))`)]) THEN
      ASM_SIMP_TAC[GROUP_POW; GSYM RING_OF_NUM_MUL] THEN
      FIRST_ASSUM((fun th -> ONCE_REWRITE_TAC[GSYM th]) o check eqv_check) THEN
      TRANS_TAC EQ_TRANS
       `(ch:(X->K)->B) (group_pow (FST(dual_module r M)) b e)` THEN
      CONJ_TAC THENL
       [USE_THEN "CHS" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM RING_POW_POW] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
        (MATCH_MP GROUP_HOMOMORPHISM_POW th)
        (ASSUME `(b:X->K) IN group_carrier(FST(dual_module r M))`)]) THEN
      REWRITE_TAC[UNIT_GROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?bb. FINITE bb /\ module_basis r (M:X group#(K->X->X)) bb`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC mu_finite_basis THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:K ring`; `M:X group#(K->X->X)`; `bb:X->bool`]
    MODULE_ISOMORPHISM_DUAL_MODULE_EVAL) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "EVIM") (LABEL_TAC "EVINJ")))) THEN
  SUBGOAL_THEN
   `?m. m IN group_carrier(FST M) /\
        dual_module_eval r (M:X group#(K->X->X)) m = phl`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `phl IN group_carrier(FST(dual_module r (dual_module (r:K ring)
                                                (M:X group#(K->X->X)))))` THEN
    USE_THEN "EVIM" (SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN group_carrier(FST(dual_module r M)) ==> (b:X->K) m = phl b`
  (LABEL_TAC "BM") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o C AP_THM `b:X->K` o check (fun th ->
      is_eq(concl th) && mentions "dual_module_eval" th)) THEN
    REWRITE_TAC[dual_module_eval; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [EXISTS_TAC `m:X` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:X->K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_pow (k0:B ring) rt (@i. (ch:(X->K)->B) b = ring_pow k0 rt i)` THEN
    CONJ_TAC THENL
     [USE_THEN "KA" MATCH_MP_TAC THEN REWRITE_TAC[RING_OF_NUM];
      USE_THEN "CHS" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m1:X`; `m2:X`] THEN STRIP_TAC THEN
  USE_THEN "EVINJ" MATCH_MP_TAC THEN ASM_REWRITE_TAC[dual_module_eval] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `b:X->K` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_pow (k0:B ring) rt (@n. ring_of_num r n = (b:X->K) m1) =
    ring_pow k0 rt (@n. ring_of_num r n = b m2)`
  MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM((fun th -> REWRITE_TAC[th]) o check eqv_check) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dual of a tensor product. dual_tensor_map r (M,N) lifts the bilinear  *)
(* map (f,g) |-> (x (x) y |-> f(x) g(y)) (DUAL_TENSOR_LIFT), and it is       *)
(* natural in M and N (DUAL_TENSOR_MAP_NATURAL). For free modules it is an   *)
(* isomorphism: through the dual bases and free k (x) free l = free (k CROSS *)
(* l), both sides are free (k CROSS l), and the two maps agree on the basis  *)
(* (MODULE_ISOMORPHISM_DUAL_TENSOR_MAP_FREE). For finite bases it transports *)
(* by naturality (MODULE_ISOMORPHISM_DUAL_TENSOR_MAP).                       *)
(* ------------------------------------------------------------------------- *)

let dual_tensor_map = new_definition
 `dual_tensor_map r (M:B group#(A->B->B),N:C group#(A->C->C)) =
        tensor_lift r (dual_module r M,dual_module r N)
         (dual_module r (tensor_module r (M,N)))
         (\f g. tensor_lift r (M,N) (ring_module r)
                  (\x y. ring_mul r (f x) (g y)))`;;

let DUAL_TENSOR_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) u v.
        module r M /\ module r N /\
        u IN group_carrier(FST(dual_module r (tensor_module r (M,N)))) /\
        v IN group_carrier(FST(dual_module r (tensor_module r (M,N)))) /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> u(module_tensor r (M,N) x y) =
                   v(module_tensor r (M,N) x y))
        ==> u = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`]
    DUAL_MODULE) THEN
  REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(CONJUNCT2 th); IN_ELIM_THM])) THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(tensor_module r
    (M:B group#(A->B->B),N:C group#(A->C->C))))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `ring_module(r:A ring)`; `u:((B#C->A)->bool)->A`;
    `v:((B#C->A)->bool)->A`] MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE]);;

let DUAL_TENSOR_LIFT = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f g.
        module r M /\ module r N /\
        f IN group_carrier(FST(dual_module r M)) /\
        g IN group_carrier(FST(dual_module r N))
        ==> tensor_lift r (M,N) (ring_module r) (\x y. ring_mul r (f x) (g y))
            IN group_carrier(FST(dual_module r (tensor_module r (M,N)))) /\
            !x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                  ==> tensor_lift r (M,N) (ring_module r)
                        (\x y. ring_mul r (f x) (g y))
                        (module_tensor r (M,N) x y) =
                      ring_mul r (f x) (g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_bilinear r (M,N,ring_module r)
      (\x y. ring_mul r ((f:B->A) x) ((g:C->A) y))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `f:B->A`]
      IN_DUAL_MODULE) THEN
    MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `g:C->A`]
      IN_DUAL_MODULE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[MODULE_BILINEAR_GEN; ring_module; RING_ADDITIVE_GROUP;
                FST; SND] THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD_RDISTRIB; RING_ADD_LDISTRIB;
     RING_RULE
     `ring_mul r (ring_mul r a x) y = ring_mul r a (ring_mul r x y) /\
      ring_mul r x (ring_mul r a y) = ring_mul r a (ring_mul r x y):A`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `ring_module(r:A ring)`;
                 `\x y. ring_mul r ((f:B->A) x) ((g:C->A) y)`]
    TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DUAL_MODULE; MODULE_TENSOR_MODULE; IN_ELIM_THM;
               TENSOR_LIFT_EXTENSIONAL]);;

let DUAL_TENSOR_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> module_homomorphism r
             (tensor_module r (dual_module r M,dual_module r N),
              dual_module r (tensor_module r (M,N)))
             (dual_tensor_map r (M,N)) /\
            (!f g x y.
                f IN group_carrier(FST(dual_module r M)) /\
                g IN group_carrier(FST(dual_module r N)) /\
                x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                ==> dual_tensor_map r (M,N)
                     (module_tensor r (dual_module r M,dual_module r N) f g)
                     (module_tensor r (M,N) x y) =
                    ring_mul r (f x) (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f x. f IN group_carrier(FST(dual_module r (M:B group#(A->B->B)))) /\
           x IN group_carrier(FST M) ==> (f:B->A) x IN ring_carrier r) /\
    (!g y. g IN group_carrier(FST(dual_module r (N:C group#(A->C->C)))) /\
           y IN group_carrier(FST N) ==> (g:C->A) y IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_DUAL_MODULE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (M:B group#(A->B->B))`]
    MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (N:C group#(A->C->C))`]
    MODULE_SMUL_GEN) THEN
  MP_TAC(ISPECL [`r:A ring`; `dual_module r (tensor_module r
                   (M:B group#(A->B->B),N:C group#(A->C->C)))`]
    MODULE_SMUL_GEN) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
    `dual_module r (N:C group#(A->C->C))`;
    `dual_module r (tensor_module r
       (M:B group#(A->B->B),N:C group#(A->C->C)))`;
    `\f g. tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
             (ring_module r) (\x y. ring_mul r ((f:B->A) x) ((g:C->A) y))`]
    TENSOR_LIFT_GEN) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE;
               GSYM dual_tensor_map] THEN
  ANTS_TAC THENL [ALL_TAC; ASM_SIMP_TAC[DUAL_TENSOR_LIFT]] THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN] THEN ASM_SIMP_TAC[DUAL_TENSOR_LIFT] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                       `N:C group#(A->C->C)`] DUAL_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[DUAL_TENSOR_LIFT; GROUP_MUL; DUAL_MODULE_APPLY; ETA_AX;
               MODULE_TENSOR_BILINEAR_GEN; MODULE_TENSOR_MODULE;
               RING_ADD_RDISTRIB; RING_ADD_LDISTRIB; RING_MUL;
     RING_RULE
     `ring_mul r (ring_mul r a x) y = ring_mul r a (ring_mul r x y) /\
      ring_mul r x (ring_mul r a y) = ring_mul r a (ring_mul r x y):A`]);;

let DUAL_TENSOR_MAP_NATURAL = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v w.
        module r M /\ module r N /\ module r M' /\ module r N' /\
        module_homomorphism r (M',M) u /\ module_homomorphism r (N',N) v /\
        w IN group_carrier
              (FST(tensor_module r (dual_module r M,dual_module r N)))
        ==> dual_module_map (tensor_module r (M',N'))
              (tensor_module_map r (M',N') (M,N) u v)
              (dual_tensor_map r (M,N) w) =
            dual_tensor_map r (M',N')
             (tensor_module_map r (dual_module r M,dual_module r N)
                (dual_module r M',dual_module r N')
                (dual_module_map M' u) (dual_module_map N' v) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> ASSUME_TAC(MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER th))
   [ASSUME `module_homomorphism (r:A ring)
              (M':D group#(A->D->D),M:B group#(A->B->B)) (u:D->B)`;
    ASSUME `module_homomorphism (r:A ring)
              (N':E group#(A->E->E),N:C group#(A->C->C)) (v:E->C)`] THEN
  MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`; `N':E group#(A->E->E)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `u:D->B`; `v:E->C`] TENSOR_MODULE_MAP_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`; `M:B group#(A->B->B)`;
                 `u:D->B`] DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `N':E group#(A->E->E)`; `N:C group#(A->C->C)`;
                 `v:E->C`] DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
    `dual_module r (N:C group#(A->C->C))`;
    `dual_module r (M':D group#(A->D->D))`;
    `dual_module r (N':E group#(A->E->E))`;
    `dual_module_map (M':D group#(A->D->D)) (u:D->B)`;
    `dual_module_map (N':E group#(A->E->E)) (v:E->C)`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`]
    DUAL_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`; `N':E group#(A->E->E)`]
    DUAL_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E))`;
    `tensor_module r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `tensor_module_map r (M':D group#(A->D->D),N':E group#(A->E->E))
       (M:B group#(A->B->B),N:C group#(A->C->C)) (u:D->B) (v:E->C)`]
   DUAL_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (M:B group#(A->B->B))`;
    `dual_module r (N:C group#(A->C->C))`;
    `dual_module r (tensor_module r
       (M':D group#(A->D->D),N':E group#(A->E->E)))`;
    `\w. dual_module_map
          (tensor_module r (M':D group#(A->D->D),N':E group#(A->E->E)))
          (tensor_module_map r (M',N') (M:B group#(A->B->B),N:C group#(A->C->C))
            (u:D->B) (v:E->C))
          (dual_tensor_map r (M,N) w)`;
    `\w. dual_tensor_map r (M':D group#(A->D->D),N':E group#(A->E->E))
          (tensor_module_map r
            (dual_module r (M:B group#(A->B->B)),
             dual_module r (N:C group#(A->C->C)))
            (dual_module r M',dual_module r N')
            (dual_module_map M' (u:D->B)) (dual_module_map N' (v:E->C)) w)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `w:(((B->A)#(C->A))->A)->bool`) THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_TENSOR_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `dual_module r (tensor_module r
                  (M:B group#(A->B->B),N:C group#(A->C->C)))` THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `tensor_module r (dual_module r (M':D group#(A->D->D)),
                                 dual_module r (N':E group#(A->E->E)))` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B->A`; `g:C->A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_tensor r (dual_module r (M:B group#(A->B->B)),
                     dual_module r (N:C group#(A->C->C))) f g IN
    group_carrier(FST(tensor_module r (dual_module r M,dual_module r N)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN; MODULE_DUAL_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_tensor r (dual_module r (M':D group#(A->D->D)),
                     dual_module r (N':E group#(A->E->E)))
     (dual_module_map M' (u:D->B) f) (dual_module_map N' (v:E->C) g) IN
    group_carrier(FST(tensor_module r (dual_module r M',dual_module r N')))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN; MODULE_DUAL_MODULE]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`r:A ring`; `M':D group#(A->D->D)`;
                       `N':E group#(A->E->E)`] DUAL_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:D`; `y:E`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN] THEN
  REWRITE_TAC[dual_module_map] THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; MODULE_TENSOR_BILINEAR_GEN]);;

let MODULE_ISOMORPHISM_DUAL_TENSOR_MAP_FREE = prove
 (`!(r:A ring) (k:K->bool) (l:L->bool).
        FINITE k /\ FINITE l
        ==> module_isomorphism r
             (tensor_module r (dual_module r (free_module r k),
                               dual_module r (free_module r l)),
              dual_module r (tensor_module r (free_module r k,free_module r l)))
             (dual_tensor_map r (free_module r k,free_module r l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `l:L->bool`]
    MODULE_ISOMORPHISM_TENSOR_FREE_MODULE) THEN
  ABBREV_TAC
   `tc = tensor_lift r (free_module r (k:K->bool),free_module r (l:L->bool))
          (free_module r (k CROSS l))
          (\x y. RESTRICTION (k CROSS l)
                  (\p. ring_mul (r:A ring) (x(FST p)) (y(SND p))))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
    `free_module (r:A ring) (l:L->bool)`;
    `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
    `\x y. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
            (\p. ring_mul (r:A ring) ((x:K->A)(FST p)) ((y:L->A)(SND p)))`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BILINEAR_FREE_MODULE_CROSS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (free_module (r:A ring) (k:K->bool),
                      free_module (r:A ring) (l:L->bool))`;
    `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
    `tc:(((K->A)#(L->A)->A)->bool)->K#L->A`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(K#L->A)->(((K->A)#(L->A)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:L->bool`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `(k:K->bool) CROSS (l:L->bool)`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  ASM_SIMP_TAC[FINITE_CROSS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `free_module (r:A ring) (l:L->bool)`] DUAL_TENSOR_MAP) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (free_module (r:A ring) (k:K->bool))`;
    `dual_module r (free_module (r:A ring) (l:L->bool))`;
    `free_module (r:A ring) (k:K->bool)`;
    `free_module (r:A ring) (l:L->bool)`;
    `\f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis (r:A ring) k i))`;
    `\f:(L->A)->A. RESTRICTION l (\i. f(free_module_basis (r:A ring) l i))`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (dual_module r (free_module (r:A ring) (k:K->bool)),
                      dual_module r (free_module (r:A ring) (l:L->bool)))`;
    `dual_module r (tensor_module r (free_module (r:A ring) (k:K->bool),
                                     free_module (r:A ring) (l:L->bool)))`;
    `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
    `dual_tensor_map r (free_module (r:A ring) (k:K->bool),
                        free_module (r:A ring) (l:L->bool))`;
    `(\f:(K#L->A)->A. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
        (\i. f(free_module_basis (r:A ring) (k CROSS l) i))) o
     dual_module_map (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))
       (S:(K#L->A)->(((K->A)#(L->A)->A)->bool))`;
    `(tc:(((K->A)#(L->A)->A)->bool)->K#L->A) o
     tensor_module_map r
      (dual_module r (free_module (r:A ring) (k:K->bool)),
       dual_module r (free_module (r:A ring) (l:L->bool)))
      (free_module r k,free_module r l)
      (\f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis r k i)))
      (\f:(L->A)->A. RESTRICTION l (\i. f(free_module_basis r l i)))`]
   MODULE_ISOMORPHISM_CANCEL_LEFT) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_DUAL_MODULE;
               MODULE_FREE_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `dual_module r (free_module (r:A ring)
                  ((k:K->bool) CROSS (l:L->bool)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE; MODULE_FREE_MODULE];
    MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (free_module (r:A ring) (k:K->bool),
                                 free_module (r:A ring) (l:L->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  MAP_EVERY (fun th -> ASSUME_TAC(BETA_RULE(MATCH_MP
    MODULE_HOMOMORPHISM_IN_CARRIER
    (MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM th))))
   [ASSUME `module_isomorphism (r:A ring)
      (dual_module r (free_module r (k:K->bool)),free_module r k)
      (\f. RESTRICTION k (\i. f(free_module_basis r k i)))`;
    ASSUME `module_isomorphism (r:A ring)
      (dual_module r (free_module r (l:L->bool)),free_module r l)
      (\f. RESTRICTION l (\i. f(free_module_basis r l i)))`;
    ASSUME `module_isomorphism (r:A ring)
      (free_module r ((k:K->bool) CROSS (l:L->bool)),
       tensor_module r (free_module r k,free_module r l))
      (S:(K#L->A)->(((K->A)#(L->A)->A)->bool))`] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (free_module (r:A ring) (k:K->bool))`;
    `dual_module r (free_module (r:A ring) (l:L->bool))`;
    `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
    `\w. (\f:(K#L->A)->A. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
             (\i. f(free_module_basis (r:A ring) (k CROSS l) i)))
         (dual_module_map
            (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))
            (S:(K#L->A)->(((K->A)#(L->A)->A)->bool))
            (dual_tensor_map r (free_module r k,free_module r l) w))`;
    `\w. (tc:(((K->A)#(L->A)->A)->bool)->K#L->A)
          (tensor_module_map r
            (dual_module r (free_module (r:A ring) (k:K->bool)),
             dual_module r (free_module (r:A ring) (l:L->bool)))
            (free_module r k,free_module r l)
            (\f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis r k i)))
            (\f:(L->A)->A. RESTRICTION l (\i. f(free_module_basis r l i)))
            w)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (dual_module r (free_module (r:A ring) (k:K->bool)),
                        dual_module r (free_module (r:A ring) (l:L->bool)))`;
      `dual_module r (tensor_module r (free_module (r:A ring) (k:K->bool),
                                       free_module (r:A ring) (l:L->bool)))`;
      `dual_module r (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
      `dual_tensor_map r (free_module (r:A ring) (k:K->bool),
                          free_module (r:A ring) (l:L->bool))`;
      `dual_module_map
         (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))
         (S:(K#L->A)->(((K->A)#(L->A)->A)->bool))`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DUAL_MODULE_MAP THEN
      ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_FREE_MODULE;
                   MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (dual_module r (free_module (r:A ring) (k:K->bool)),
                        dual_module r (free_module (r:A ring) (l:L->bool)))`;
      `dual_module r (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))`;
      `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
      `\x. dual_module_map
             (free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool)))
             (S:(K#L->A)->(((K->A)#(L->A)->A)->bool))
             (dual_tensor_map r (free_module r k,free_module r l) x)`;
      `\f:(K#L->A)->A. RESTRICTION ((k:K->bool) CROSS (l:L->bool))
         (\i. f(free_module_basis (r:A ring) (k CROSS l) i))`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (dual_module r (free_module (r:A ring) (k:K->bool)),
                        dual_module r (free_module (r:A ring) (l:L->bool)))`;
      `tensor_module r (free_module (r:A ring) (k:K->bool),
                        free_module (r:A ring) (l:L->bool))`;
      `free_module (r:A ring) ((k:K->bool) CROSS (l:L->bool))`;
      `tensor_module_map r
        (dual_module r (free_module (r:A ring) (k:K->bool)),
         dual_module r (free_module (r:A ring) (l:L->bool)))
        (free_module r k,free_module r l)
        (\f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis r k i)))
        (\f:(L->A)->A. RESTRICTION l (\i. f(free_module_basis r l i)))`;
      `tc:(((K->A)#(L->A)->A)->bool)->K#L->A`]
     MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f1:(K->A)->A`; `f2:(L->A)->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `dual_module r (free_module (r:A ring) (k:K->bool))`;
    `dual_module r (free_module (r:A ring) (l:L->bool))`;
    `free_module (r:A ring) (k:K->bool)`;
    `free_module (r:A ring) (l:L->bool)`;
    `\f:(K->A)->A. RESTRICTION k (\i. f(free_module_basis (r:A ring) k i))`;
    `\f:(L->A)->A. RESTRICTION l (\i. f(free_module_basis (r:A ring) l i))`]
   TENSOR_MODULE_MAP_GEN) THEN
  ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE;
               MODULE_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[dual_module_map; RESTRICTION_EXTENSION; FORALL_PAIR_THM;
              IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `j:L`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; FREE_MODULE_BASIS_IN_FREE_MODULE;
               IN_CROSS] THEN
  SUBGOAL_THEN
   `free_module_basis (r:A ring) ((k:K->bool) CROSS (l:L->bool)) (i,j) =
    (tc:(((K->A)#(L->A)->A)->bool)->K#L->A)
     (module_tensor r (free_module r k,free_module r l)
       (free_module_basis r k i) (free_module_basis r l j))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; FREE_MODULE_BASIS_CROSS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_TENSOR_BILINEAR_GEN; MODULE_FREE_MODULE;
               FREE_MODULE_BASIS_IN_FREE_MODULE]);;

let MODULE_ISOMORPHISM_DUAL_TENSOR_MAP = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) b c.
        module r M /\ module r N /\
        FINITE b /\ module_basis r M b /\ FINITE c /\ module_basis r N c
        ==> module_isomorphism r
             (tensor_module r (dual_module r M,dual_module r N),
              dual_module r (tensor_module r (M,N)))
             (dual_tensor_map r (M,N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  MP_TAC(ISPECL [`r:A ring`; `N:C group#(A->C->C)`; `c:C->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = \d:C->A. group_sum (FST(N:C group#(A->C->C))) c
                           (\y. SND N (d y) y)` THEN
  ABBREV_TAC
   `u = \d:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (d x) x)` THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (dual_module r (M:B group#(A->B->B)),
                      dual_module r (N:C group#(A->C->C)))`;
    `dual_module r (tensor_module r (M:B group#(A->B->B),
                                     N:C group#(A->C->C)))`;
    `dual_module r (tensor_module r (free_module (r:A ring) (b:B->bool),
                                     free_module (r:A ring) (c:C->bool)))`;
    `dual_tensor_map r (M:B group#(A->B->B),N:C group#(A->C->C))`;
    `dual_module_map (tensor_module r (free_module (r:A ring) (b:B->bool),
                                       free_module (r:A ring) (c:C->bool)))
       (tensor_module_map r (free_module r b,free_module r c)
          (M:B group#(A->B->B),N:C group#(A->C->C))
          (u:(B->A)->B) (v:(C->A)->C))`;
    `dual_tensor_map r (free_module (r:A ring) (b:B->bool),
                        free_module (r:A ring) (c:C->bool)) o
     tensor_module_map r
       (dual_module r (M:B group#(A->B->B)),
        dual_module r (N:C group#(A->C->C)))
       (dual_module r (free_module r b),dual_module r (free_module r c))
       (dual_module_map (free_module r b) (u:(B->A)->B))
       (dual_module_map (free_module r c) (v:(C->A)->C))`]
   MODULE_ISOMORPHISM_CANCEL_LEFT) THEN
  ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_DUAL_MODULE; DUAL_TENSOR_MAP] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_TENSOR_MODULE_MAP THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE];
    MATCH_MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (dual_module r (M:B group#(A->B->B)),
                        dual_module r (N:C group#(A->C->C)))`;
      `tensor_module r (dual_module r (free_module (r:A ring) (b:B->bool)),
                        dual_module r (free_module (r:A ring) (c:C->bool)))`;
      `dual_module r (tensor_module r (free_module (r:A ring) (b:B->bool),
                                       free_module (r:A ring) (c:C->bool)))`;
      `tensor_module_map r
         (dual_module r (M:B group#(A->B->B)),
          dual_module r (N:C group#(A->C->C)))
         (dual_module r (free_module (r:A ring) (b:B->bool)),
          dual_module r (free_module (r:A ring) (c:C->bool)))
         (dual_module_map (free_module r b) (u:(B->A)->B))
         (dual_module_map (free_module r c) (v:(C->A)->C))`;
      `dual_tensor_map r (free_module (r:A ring) (b:B->bool),
                          free_module (r:A ring) (c:C->bool))`]
     MODULE_ISOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_DUAL_TENSOR_MAP_FREE] THEN
    MATCH_MP_TAC MODULE_ISOMORPHISM_TENSOR_MODULE_MAP THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE; MODULE_FREE_MODULE;
                 MODULE_ISOMORPHISM_DUAL_MODULE_MAP];
    REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DUAL_TENSOR_MAP_NATURAL THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

(* ------------------------------------------------------------------------- *)
(* Rank. An isomorphism carries a basis to a basis                           *)
(* (MODULE_BASIS_ISOMORPHIC_IMAGE_GEN, modules.ml). A module M with a finite *)
(* basis b is isomorphic to its dual, through free_module r b and the        *)
(* dual-basis isomorphism (DUAL_MODULE_ISOMORPHIC_FINITE_BASIS), so the dual *)
(* has a finite basis of size CARD b (DUAL_MODULE_FINITE_BASIS).             *)
(* ------------------------------------------------------------------------- *)

let DUAL_MODULE_ISOMORPHIC_FINITE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> ?f. module_isomorphism r (M,dual_module r M) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u = \c:B->A. group_sum (FST(M:B group#(A->B->B))) b
                           (\x. SND M (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (b:B->bool)`;
                 `M:B group#(A->B->B)`; `u:(B->A)->B`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B->B->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `b:B->bool`]
    MODULE_ISOMORPHISM_DUAL_FREE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC
   `dual_module_map (M:B group#(A->B->B)) (v:B->B->A) o
    (\x. RESTRICTION (group_carrier(FST(free_module (r:A ring) (b:B->bool))))
           (\y. group_sum (ring_additive_group r) b
                  (\i. ring_mul r (y i) (x i)))) o v` THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`;
    `dual_module r (free_module (r:A ring) (b:B->bool))`;
    `dual_module r (M:B group#(A->B->B))`;
    `(\x. RESTRICTION (group_carrier(FST(free_module (r:A ring) (b:B->bool))))
           (\y. group_sum (ring_additive_group r) b
                  (\i. ring_mul r (y i) (x i)))) o (v:B->B->A)`;
    `dual_module_map (M:B group#(A->B->B)) (v:B->B->A)`]
   MODULE_ISOMORPHISM_COMPOSE) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (r:A ring) (b:B->bool)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_ISOMORPHISM_DUAL_MODULE_MAP THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE]]);;

let DUAL_MODULE_FINITE_BASIS = prove
 (`!r (M:B group#(A->B->B)) b.
        module r M /\ FINITE b /\ module_basis r M b
        ==> ?c. FINITE c /\ CARD c = CARD b /\
                module_basis r (dual_module r M) c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    DUAL_MODULE_ISOMORPHIC_FINITE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:B->B->A`) THEN
  EXISTS_TAC `IMAGE (f:B->B->A) b` THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:B->bool) SUBSET group_carrier(FST(M:B group#(A->B->B)))`
    MP_TAC THENL
     [UNDISCH_TAC `module_basis r (M:B group#(A->B->B)) b` THEN
      SPEC_TAC(`M:B group#(A->B->B)`,`M:B group#(A->B->B)`) THEN
      REWRITE_TAC[FORALL_PAIR_THM; FST; module_basis] THEN
      MESON_TAC[MODULE_INDEPENDENT_IMP_SUBSET];
      UNDISCH_TAC `module_isomorphism r
        (M:B group#(A->B->B),dual_module r M) (f:B->B->A)` THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN SET_TAC[]];
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
    EXISTS_TAC `M:B group#(A->B->B)` THEN
    ASM_SIMP_TAC[MODULE_DUAL_MODULE]]);;

(* ========================================================================= *)
(* Semilinear tensor maps, semilinear base change, functoriality of base     *)
(* change and base change of finite free modules.                            *)
(*                                                                           *)
(* For a ring homomorphism h from r to r' and h-semilinear maps u, v (module *)
(* homomorphisms into restrict_scalars h M' and restrict_scalars h N'),      *)
(* semilinear_tensor_map (r,r') h (M,N) (M',N') u v is the h-semilinear map  *)
(* M (x)_r N -> M' (x)_r' N' sending x (x) y to u x (x) v y                  *)
(* (SEMILINEAR_TENSOR_MAP); tensor_module_map is the case h = identity       *)
(* (TENSOR_MODULE_MAP_SEMILINEAR). semilinear_base_change_map is the induced *)
(* map s (x)_r M -> s' (x)_r' M' of a square of rings, q-semilinear over s   *)
(* (SEMILINEAR_BASE_CHANGE_MAP); base_change_map is the case of the identity *)
(* square (BASE_CHANGE_MAP_SEMILINEAR). Both respect identities and          *)
(* composition, and so does base_change_map (BASE_CHANGE_MAP_ID,             *)
(* BASE_CHANGE_MAP_COMPOSE). A finite basis b of M gives the basis 1 (x) b   *)
(* of s (x)_r M, of the same size when s is nontrivial                       *)
(* (MODULE_BASIS_BASE_CHANGE_MODULE), and s (x)_r r^k is s^k by c (x) x |->  *)
(* c free_module_map k h x (BASE_CHANGE_FREE_MODULE_MAP).                    *)
(* ========================================================================= *)


(* ------------------------------------------------------------------------- *)
(* Semilinear tensor maps. For h-semilinear u and v the lift of (x,y) |-> u  *)
(* x (x) v y is h-semilinear and is the only such map with these values      *)
(* (SEMILINEAR_TENSOR_MAP_UNIQUE); the identity and composition laws follow  *)
(* (SEMILINEAR_TENSOR_MAP_ID, SEMILINEAR_TENSOR_MAP_COMPOSE).                *)
(* ------------------------------------------------------------------------- *)

let semilinear_tensor_map = new_definition
 `semilinear_tensor_map (r:A ring,r':K ring) (h:A->K)
     ((M:B group#(A->B->B)),(N:C group#(A->C->C)))
     ((M':D group#(K->D->D)),(N':E group#(K->E->E))) (u:B->D) (v:C->E) =
        tensor_lift r (M,N) (restrict_scalars h (tensor_module r' (M',N')))
                    (\x y. module_tensor r' (M',N') (u x) (v y))`;;

let SEMILINEAR_TENSOR_MAP = prove
 (`!r r' (h:A->K) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E)) u v.
        ring_homomorphism(r,r') h /\
        module r M /\ module r N /\ module r' M' /\ module r' N' /\
        module_homomorphism r (M,restrict_scalars h M') u /\
        module_homomorphism r (N,restrict_scalars h N') v
        ==> module_homomorphism r
             (tensor_module r (M,N),
              restrict_scalars h (tensor_module r' (M',N')))
             (semilinear_tensor_map (r,r') h (M,N) (M',N') u v) /\
            (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                   ==> semilinear_tensor_map (r,r') h (M,N) (M',N') u v
                        (module_tensor r (M,N) x y) =
                       module_tensor r' (M',N') (u x) (v y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[semilinear_tensor_map] THEN
  MATCH_MP_TAC TENSOR_LIFT_GEN THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `module r (restrict_scalars (h:A->K)
               (tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `r':K ring` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->K) a IN ring_carrier r'`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r':K ring`; `M':D group#(K->D->D)`; `N':E group#(K->E->E)`]
    MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[MODULE_BILINEAR_GEN; RESTRICT_SCALARS] THEN ASM_SIMP_TAC[]);;

let SEMILINEAR_TENSOR_MAP_UNIQUE = prove
 (`!r r' (h:A->K) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E)) u v t.
        ring_homomorphism(r,r') h /\
        module r M /\ module r N /\ module r' M' /\ module r' N' /\
        module_homomorphism r (M,restrict_scalars h M') u /\
        module_homomorphism r (N,restrict_scalars h N') v /\
        module_homomorphism r
         (tensor_module r (M,N),
          restrict_scalars h (tensor_module r' (M',N'))) t /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> t(module_tensor r (M,N) x y) =
                   module_tensor r' (M',N') (u x) (v y))
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> t z = semilinear_tensor_map (r,r') h (M,N) (M',N') u v z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':K ring`; `h:A->K`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `M':D group#(K->D->D)`;
                 `N':E group#(K->E->E)`; `u:B->D`; `v:C->E`]
    SEMILINEAR_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `restrict_scalars (h:A->K)
      (tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E)))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  ASM_SIMP_TAC[ETA_AX] THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN
  EXISTS_TAC `r':K ring` THEN ASM_SIMP_TAC[MODULE_TENSOR_MODULE]);;

let TENSOR_MODULE_MAP_SEMILINEAR = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u v.
        tensor_module_map r (M,N) (M',N') u v =
        semilinear_tensor_map (r,r) (\a. a) (M,N) (M',N') u v`,
  REWRITE_TAC[FORALL_PAIR_THM; tensor_module_map; semilinear_tensor_map;
              RESTRICT_SCALARS_ID]);;

let SEMILINEAR_TENSOR_MAP_ID = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)).
        module r M /\ module r N
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> semilinear_tensor_map (r,r) (\a. a) (M,N) (M,N)
                      (\x. x) (\y. y) z = z`,
  REWRITE_TAC[GSYM TENSOR_MODULE_MAP_SEMILINEAR] THEN
  MATCH_ACCEPT_TAC TENSOR_MODULE_MAP_ID);;

let SEMILINEAR_TENSOR_MAP_COMPOSE = prove
 (`!r r' r'' (h:A->K) (h':K->L) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E))
    (M'':P group#(L->P->P)) (N'':Q group#(L->Q->Q)) u v u' v'.
        ring_homomorphism(r,r') h /\ ring_homomorphism(r',r'') h' /\
        module r M /\ module r N /\ module r' M' /\ module r' N' /\
        module r'' M'' /\ module r'' N'' /\
        module_homomorphism r (M,restrict_scalars h M') u /\
        module_homomorphism r (N,restrict_scalars h N') v /\
        module_homomorphism r' (M',restrict_scalars h' M'') u' /\
        module_homomorphism r' (N',restrict_scalars h' N'') v'
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                ==> semilinear_tensor_map (r,r'') (h' o h) (M,N) (M'',N'')
                      (u' o u) (v' o v) z =
                    semilinear_tensor_map (r',r'') h' (M',N') (M'',N'') u' v'
                     (semilinear_tensor_map (r,r') h (M,N) (M',N') u v z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,r'') ((h':K->L) o (h:A->K))`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism r (M,restrict_scalars ((h':K->L) o (h:A->K)) M'')
      ((u':D->P) o (u:B->D)) /\
    module_homomorphism r (N,restrict_scalars ((h':K->L) o (h:A->K)) N'')
      ((v':E->Q) o (v:C->E))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE THENL
     [EXISTS_TAC `r':K ring` THEN EXISTS_TAC `M':D group#(K->D->D)`;
      EXISTS_TAC `r':K ring` THEN EXISTS_TAC `N':E group#(K->E->E)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':K ring`; `h:A->K`; `M:B group#(A->B->B)`;
                 `N:C group#(A->C->C)`; `M':D group#(K->D->D)`;
                 `N':E group#(K->E->E)`; `u:B->D`; `v:C->E`]
    SEMILINEAR_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r':K ring`; `r'':L ring`; `h':K->L`;
                 `M':D group#(K->D->D)`; `N':E group#(K->E->E)`;
                 `M'':P group#(L->P->P)`; `N'':Q group#(L->Q->Q)`;
                 `u':D->P`; `v':E->Q`]
    SEMILINEAR_TENSOR_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `r'':L ring`; `(h':K->L) o (h:A->K)`;
                 `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
                 `M'':P group#(L->P->P)`; `N'':Q group#(L->Q->Q)`;
                 `(u':D->P) o (u:B->D)`; `(v':E->Q) o (v:C->E)`]
    SEMILINEAR_TENSOR_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `restrict_scalars ((h':K->L) o (h:A->K))
      (tensor_module r'' (M'':P group#(L->P->P),N'':Q group#(L->Q->Q)))`;
    `semilinear_tensor_map (r,r'') ((h':K->L) o (h:A->K))
      (M:B group#(A->B->B),N:C group#(A->C->C))
      (M'':P group#(L->P->P),N'':Q group#(L->Q->Q))
      ((u':D->P) o (u:B->D)) ((v':E->Q) o (v:C->E))`;
    `semilinear_tensor_map (r',r'') (h':K->L)
      (M':D group#(K->D->D),N':E group#(K->E->E))
      (M'':P group#(L->P->P),N'':Q group#(L->Q->Q)) (u':D->P) (v':E->Q) o
     semilinear_tensor_map (r,r') (h:A->K)
      (M:B group#(A->B->B),N:C group#(A->C->C)) (M',N') (u:B->D) (v:C->E)`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `r'':L ring` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_COMPOSE THEN
    MAP_EVERY EXISTS_TAC
     [`r':K ring`;
      `tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E))`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:C`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS;
      group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Base change along a square of rings: r -h-> s, r' -h'-> s', p from r to   *)
(* r' and q from s to s' with q o h = h' o p on r. For a p-semilinear f from *)
(* M to M', semilinear_base_change_map sends c (x) x to q c (x) f x and is   *)
(* q-semilinear over s.                                                      *)
(* ------------------------------------------------------------------------- *)

let semilinear_base_change_map = new_definition
 `semilinear_base_change_map (r:A ring,s:C ring) (r':K ring,s':L ring)
       (h:A->C,h':K->L) (p:A->K,q:C->L)
       ((M:B group#(A->B->B)),(M':D group#(K->D->D))) (f:B->D) =
        semilinear_tensor_map (r,r') p (algebra_module (r,s) h,M)
                              (algebra_module (r',s') h',M') q f`;;

let SEMILINEAR_BASE_CHANGE_MAP = prove
 (`!r s r' s' (h:A->C) (h':K->L) (p:A->K) (q:C->L)
    (M:B group#(A->B->B)) (M':D group#(K->D->D)) f.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r',s') h' /\
        ring_homomorphism(r,r') p /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        module r M /\ module r' M' /\
        module_homomorphism r (M,restrict_scalars p M') f
        ==> module_homomorphism s
             (base_change_module (r,s) h M,
              restrict_scalars q (base_change_module (r',s') h' M'))
             (semilinear_base_change_map (r,s) (r',s') (h,h') (p,q) (M,M') f) /\
            (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                   ==> semilinear_base_change_map (r,s) (r',s') (h,h') (p,q)
                         (M,M') f
                         (module_tensor r (algebra_module (r,s) h,M) c x) =
                       module_tensor r' (algebra_module (r',s') h',M')
                                     (q c) (f x))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `r':K ring`; `s':L ring`; `h:A->C`; `h':K->L`;
    `p:A->K`; `q:C->L`; `G:B group`; `e:A->B->B`; `G':D group`;
    `e':K->D->D`; `f:B->D`] THEN
  STRIP_TAC THEN REWRITE_TAC[semilinear_base_change_map] THEN
  MP_TAC(ISPECL [`r:A ring`; `r':K ring`; `p:A->K`;
                 `algebra_module (r:A ring,s:C ring) h`;
                 `(G:B group,e:A->B->B)`;
                 `algebra_module (r':K ring,s':L ring) h'`;
                 `(G':D group,e':K->D->D)`; `q:C->L`; `f:B->D`]
    SEMILINEAR_TENSOR_MAP) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE;
               MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; FST] THEN
  ABBREV_TAC
   `t = semilinear_tensor_map (r,r') (p:A->K)
         (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B))
         (algebra_module (r',s') (h':K->L),(G':D group,e':K->D->D))
         (q:C->L) (f:B->D)` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS;
              BASE_CHANGE_MODULE] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r
       (tensor_module r (algebra_module (r,s) (h:A->C),(G:B group,e:A->B->B)),
        restrict_scalars (p:A->K)
         (tensor_module r' (algebra_module (r',s') (h':K->L),
                            (G':D group,e':K->D->D))))
       (t:((C#B->A)->bool)->((L#D->K)->bool))` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `a:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:C->L) a IN ring_carrier s'` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `a:C`] BASE_CHANGE_MODULE_ACTION) THEN
  MP_TAC(ISPECL [`r':K ring`; `s':L ring`; `h':K->L`; `G':D group`;
                 `e':K->D->D`; `(q:C->L) a`] BASE_CHANGE_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
    `(G:B group,e:A->B->B)`;
    `restrict_scalars (p:A->K)
      (tensor_module r' (algebra_module (r':K ring,s':L ring) h',
                         (G':D group,e':K->D->D)))`;
    `(t:((C#B->A)->bool)->((L#D->K)->bool)) o
     SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B)) a`;
    `SND(base_change_module (r',s') (h':K->L) (G':D group,e':K->D->D))
        ((q:C->L) a) o (t:((C#B->A)->bool)->((L#D->K)->bool))`]
   MODULE_HOMOMORPHISM_TENSOR_MODULE_EQ_GEN) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `r':K ring` THEN
    ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_ALGEBRA_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tensor_module r (algebra_module (r:A ring,s:C ring) h,
                                 (G:B group,e:A->B->B))` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `restrict_scalars (p:A->K)
       (tensor_module r' (algebra_module (r':K ring,s':L ring) h',
                          (G':D group,e':K->D->D)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
    EXISTS_TAC `r':K ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; FST] THEN
    MAP_EVERY X_GEN_TAC [`c:C`; `x:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(q:C->L) c IN ring_carrier s' /\
                  (f:B->D) x IN group_carrier G'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      UNDISCH_TAC
       `module_homomorphism r
         ((G:B group,e:A->B->B),
          restrict_scalars (p:A->K) (G':D group,e':K->D->D)) (f:B->D)` THEN
      REWRITE_TAC[MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS; FST;
                  group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(s:C ring,s':L ring) q`)]]);;

let SEMILINEAR_BASE_CHANGE_MAP_ID = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h M))
                ==> semilinear_base_change_map (r,s) (r,s) (h,h)
                      ((\a. a),(\c. c)) (M,M) (\x. x) z = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[semilinear_base_change_map] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BASE_CHANGE_MODULE]) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
                 `M:B group#(A->B->B)`] SEMILINEAR_TENSOR_MAP_ID) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]);;

let SEMILINEAR_BASE_CHANGE_MAP_COMPOSE = prove
 (`!r s r' s' r'' s'' (h:A->C) (h':K->L) (h'':E->F) (p:A->K) (q:C->L)
    (p':K->E) (q':L->F) (M:B group#(A->B->B)) (M':D group#(K->D->D))
    (M'':G group#(E->G->G)) f f'.
        ring_homomorphism(r,s) h /\ ring_homomorphism(r',s') h' /\
        ring_homomorphism(r'',s'') h'' /\
        ring_homomorphism(r,r') p /\ ring_homomorphism(s,s') q /\
        ring_homomorphism(r',r'') p' /\ ring_homomorphism(s',s'') q' /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        (!a. a IN ring_carrier r' ==> q'(h' a) = h''(p' a)) /\
        module r M /\ module r' M' /\ module r'' M'' /\
        module_homomorphism r (M,restrict_scalars p M') f /\
        module_homomorphism r' (M',restrict_scalars p' M'') f'
        ==> !z. z IN group_carrier(FST(base_change_module (r,s) h M))
                ==> semilinear_base_change_map (r,s) (r'',s'') (h,h'')
                      (p' o p,q' o q) (M,M'') (f' o f) z =
                    semilinear_base_change_map (r',s') (r'',s'') (h',h'')
                      (p',q') (M',M'') f'
                     (semilinear_base_change_map (r,s) (r',s') (h,h')
                        (p,q) (M,M') f z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[semilinear_base_change_map; BASE_CHANGE_MODULE] THEN
  MATCH_MP_TAC SEMILINEAR_TENSOR_MAP_COMPOSE THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN CONJ_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_ALGEBRA_MODULE_SEMILINEAR THEN
  ASM_REWRITE_TAC[]);;

let BASE_CHANGE_MAP_SEMILINEAR = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (M':D group#(A->D->D)) u.
        base_change_map (r,s) h (M,M') u =
        semilinear_base_change_map (r,s) (r,s) (h,h) ((\a. a),(\c. c))
                                   (M,M') u`,
  REWRITE_TAC[base_change_map; semilinear_base_change_map;
              TENSOR_MODULE_MAP_SEMILINEAR]);;

(* ------------------------------------------------------------------------- *)
(* Functoriality of base change along a fixed homomorphism h: base change    *)
(* maps of homomorphisms that agree on M agree (BASE_CHANGE_MAP_EQ), and     *)
(* base change respects composition and identities (BASE_CHANGE_MAP_COMPOSE, *)
(* BASE_CHANGE_MAP_ID). The unit x |-> 1 (x) x is h-semilinear               *)
(* (MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT_GEN, the restrict_scalars form of   *)
(* MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT).                                    *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MAP_EQ = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) u u'.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_homomorphism r (M,N) u /\ module_homomorphism r (M,N) u' /\
        (!x. x IN group_carrier(FST M) ==> u x = u' x)
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M))
                ==> base_change_map (r,s) h (M,N) u w =
                    base_change_map (r,s) h (M,N) u' w`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`; `e1:A->B->B`;
    `G2:D group`; `e2:A->D->D`; `u:B->D`; `u':B->D`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`;
                 `e1:A->B->B`; `G2:D group`; `e2:A->D->D`; `u:B->D`]
         BASE_CHANGE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`;
                 `e1:A->B->B`; `G2:D group`; `e2:A->D->D`; `u':B->D`]
         BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`; `e1:A->B->B`;
    `FST(base_change_module (r,s) (h:A->C) (G2:D group,e2:A->D->D))`;
    `SND(base_change_module (r,s) (h:A->C) (G2:D group,e2:A->D->D))`;
    `base_change_map (r,s) (h:A->C)
      ((G1:B group,e1:A->B->B),(G2:D group,e2:A->D->D)) u`;
    `base_change_map (r,s) (h:A->C)
      ((G1:B group,e1:A->B->B),(G2:D group,e2:A->D->D)) u'`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; RING_1]);;

let BASE_CHANGE_MAP_COMPOSE = prove
 (`!r s (h:A->C) (M1:B group#(A->B->B)) (M2:D group#(A->D->D))
     (M3:E group#(A->E->E)) u v.
        ring_homomorphism(r,s) h /\
        module r M1 /\ module r M2 /\ module r M3 /\
        module_homomorphism r (M1,M2) u /\ module_homomorphism r (M2,M3) v
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M1))
                ==> base_change_map (r,s) h (M1,M3) (v o u) w =
                    base_change_map (r,s) h (M2,M3) v
                     (base_change_map (r,s) h (M1,M2) u w)`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`; `e1:A->B->B`;
    `G2:D group`; `e2:A->D->D`; `G3:E group`; `e3:A->E->E`;
    `u:B->D`; `v:D->E`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `module_homomorphism r
     ((G1:B group,e1:A->B->B),(G3:E group,e3:A->E->E))
     ((v:D->E) o (u:B->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(G2:D group,e2:A->D->D)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`;
                 `e1:A->B->B`; `G2:D group`; `e2:A->D->D`; `u:B->D`]
         BASE_CHANGE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G2:D group`;
                 `e2:A->D->D`; `G3:E group`; `e3:A->E->E`; `v:D->E`]
         BASE_CHANGE_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`;
                 `e1:A->B->B`; `G3:E group`; `e3:A->E->E`;
                 `(v:D->E) o (u:B->D)`]
         BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G1:B group`; `e1:A->B->B`;
    `FST(base_change_module (r,s) (h:A->C) (G3:E group,e3:A->E->E))`;
    `SND(base_change_module (r,s) (h:A->C) (G3:E group,e3:A->E->E))`;
    `base_change_map (r,s) (h:A->C)
      ((G1:B group,e1:A->B->B),(G3:E group,e3:A->E->E))
      ((v:D->E) o (u:B->D))`;
    `base_change_map (r,s) (h:A->C)
      ((G2:D group,e2:A->D->D),(G3:E group,e3:A->E->E)) v o
     base_change_map (r,s) h ((G1:B group,e1:A->B->B),(G2,e2)) u`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[PAIR; o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `base_change_module (r,s) (h:A->C) (G2:D group,e2:A->D->D)` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(u:B->D) x IN group_carrier G2` ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism r ((G1:B group,e1:A->B->B),(G2:D group,e2:A->D->D)) u`
    THEN REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                     FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_1; o_THM]);;

let BASE_CHANGE_MAP_ID = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> !w. w IN group_carrier(FST(base_change_module (r,s) h M))
                ==> base_change_map (r,s) h (M,M) (\x. x) w = w`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                 `e:A->B->B`; `G:B group`; `e:A->B->B`; `\x:B. x`]
         BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `FST(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))`;
    `SND(base_change_module (r,s) (h:A->C) (G:B group,e:A->B->B))`;
    `base_change_map (r,s) (h:A->C)
      ((G:B group,e:A->B->B),(G:B group,e:A->B->B)) (\x. x)`;
    `\w:(C#B->A)->bool. w`]
   BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_HOMOMORPHISM_ID; RING_1]);;

let MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT_GEN = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M
        ==> module_homomorphism r
             (M,restrict_scalars h (base_change_module (r,s) h M))
             (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))`,
  REWRITE_TAC[restrict_scalars; MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* Base change of finite free modules. The base change of an isomorphism is  *)
(* an isomorphism (MODULE_ISOMORPHISM_BASE_CHANGE_MAP); a finite basis b of  *)
(* M gives the basis {1 (x) x | x in b} of s (x)_r M, with x |-> 1 (x) x     *)
(* injective on b when s is nontrivial (MODULE_BASIS_BASE_CHANGE_MODULE), so *)
(* base change preserves finite free modules                                 *)
(* (FINITE_FREE_MODULE_BASE_CHANGE). For free modules the isomorphism s      *)
(* (x)_r free_module r k -> free_module s k is c (x) x |-> c times the       *)
(* coordinatewise image of x (BASE_CHANGE_FREE_MODULE_MAP).                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_BASE_CHANGE_MAP = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) (N:D group#(A->D->D)) f.
        ring_homomorphism(r,s) h /\ module r M /\ module r N /\
        module_isomorphism r (M,N) f
        ==> module_isomorphism s
             (base_change_module (r,s) h M,base_change_module (r,s) h N)
             (base_change_map (r,s) h (M,N) f)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
    `G':D group`; `e':A->D->D`; `f:B->D`] THEN
  STRIP_TAC THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; BASE_CHANGE_MODULE] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
                   `e:A->B->B`; `G':D group`; `e':A->D->D`; `f:B->D`]
      BASE_CHANGE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[base_change_map] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`;
      `(G:B group,e:A->B->B)`; `algebra_module (r:A ring,s:C ring) h`;
      `(G':D group,e':A->D->D)`; `\c:C. c`; `f:B->D`]
     MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_ISOMORPHISM_ID;
                 MODULE_ISOMORPHISM_GEN]]);;

let MODULE_BASIS_BASE_CHANGE_MODULE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)) b.
        ring_homomorphism(r,s) h /\ module r M /\
        module_basis r M b /\ FINITE b
        ==> module_basis s (base_change_module (r,s) h M)
              (IMAGE (module_tensor r (algebra_module (r,s) h,M) (ring_1 s))
                     b) /\
            (~trivial_ring s
             ==> !x y. x IN b /\ y IN b /\
                       module_tensor r (algebra_module (r,s) h,M)
                                     (ring_1 s) x =
                       module_tensor r (algebra_module (r,s) h,M)
                                     (ring_1 s) y
                       ==> x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `b:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `ph = \c:B->A. group_sum (FST M) b
                    (\x. SND (M:B group#(A->B->B)) (c x) x)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `b:B->bool`]
    BASE_CHANGE_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:(B->C)->((C#(B->A)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `free_module (r:A ring) (b:B->bool)`;
                 `M:B group#(A->B->B)`; `ph:(B->A)->B`]
    MODULE_ISOMORPHISM_BASE_CHANGE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `Ps = base_change_map (r,s) (h:A->C)
          (free_module r (b:B->bool),M:B group#(A->B->B)) ph o
         (ps:(B->C)->((C#(B->A)->A)->bool))` THEN
  SUBGOAL_THEN
   `module_isomorphism s
     (free_module s (b:B->bool),
      base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))
     (Ps:(B->C)->((C#B->A)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Ps" THEN MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC `base_change_module (r,s) (h:A->C)
                 (free_module (r:A ring) (b:B->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN b
        ==> (Ps:(B->C)->((C#B->A)->bool)) (free_module_basis s b x) =
            module_tensor r (algebra_module (r,s) (h:A->C),
                             M:B group#(A->B->B)) (ring_1 s) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EXPAND_TAC "Ps" THEN
    ASM_SIMP_TAC[o_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(free_module (r:A ring) (b:B->bool))`;
      `SND(free_module (r:A ring) (b:B->bool))`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`;
      `ph:(B->A)->B`] BASE_CHANGE_MAP) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
                 RING_1; FREE_MODULE_BASIS_IN_FREE_MODULE] THEN
    DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN EXPAND_TAC "ph" THEN
    MP_TAC(ISPECL [`r:A ring`; `b:B->bool`; `FST(M:B group#(A->B->B))`;
                   `SND(M:B group#(A->B->B))`; `\j:B. j`; `x:B`]
      GROUP_SUM_FREE_MODULE_BASIS) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[module_basis; MODULE_INDEPENDENT_IMP_SUBSET; PAIR; SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (module_tensor r (algebra_module (r,s) (h:A->C),
                              M:B group#(A->B->B)) (ring_1 s)) b =
      IMAGE (Ps:(B->C)->((C#B->A)->bool))
            (IMAGE (free_module_basis s b) b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
      EXISTS_TAC `free_module (s:C ring) (b:B->bool)` THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASE_CHANGE_MODULE;
                   MODULE_BASIS_FREE_MODULE]];
    REWRITE_TAC[TRIVIAL_RING_10] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`s:C ring`; `b:B->bool`] FREE_MODULE_BASIS_INJECTIVE)
    THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
      [MODULE_ISOMORPHISM_GEN] o check (fun th ->
        can (find_term ((=) `Ps:(B->C)->((C#B->A)->bool)`)) (concl th) &&
        is_comb(concl th) &&
        fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism")) THEN
    REWRITE_TAC[GROUP_ISOMORPHISM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]]);;

let FINITE_FREE_MODULE_BASE_CHANGE = prove
 (`!r s (h:A->C) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ module r M /\ finite_free_module r M
        ==> finite_free_module s (base_change_module (r,s) h M)`,
  REWRITE_TAC[finite_free_module] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (module_tensor r (algebra_module (r,s) (h:A->C),
                            M:B group#(A->B->B)) (ring_1 s)) b` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `M:B group#(A->B->B)`;
                 `b:B->bool`] MODULE_BASIS_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let BASE_CHANGE_FREE_MODULE_MAP = prove
 (`!r s (h:A->C) (k:K->bool).
        ring_homomorphism(r,s) h
        ==> ?ps. module_isomorphism s
                  (base_change_module (r,s) h (free_module r k),
                   free_module s k) ps /\
                 !c x. c IN ring_carrier s /\
                       x IN group_carrier(FST(free_module r k))
                       ==> ps(module_tensor r
                               (algebra_module (r,s) h,free_module r k) c x) =
                           SND(free_module s k) c (free_module_map k h x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `k:K->bool` o
    MATCH_MP BASE_CHANGE_FREE_MODULE_BASIS) THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:(K->C)->((C#(K->A)->A)->bool)`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`s:C ring`; `free_module (s:C ring) (k:K->bool)`;
                 `base_change_module (r,s) (h:A->C)
                    (free_module (r:A ring) (k:K->bool))`;
                 `ps:(K->C)->((C#(K->A)->A)->bool)`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_BASE_CHANGE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `qs:((C#(K->A)->A)->bool)->(K->C)`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `qs:((C#(K->A)->A)->bool)->(K->C)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module r k))
        ==> (qs:((C#(K->A)->A)->bool)->(K->C))
             (module_tensor r (algebra_module (r,s) (h:A->C),
                               free_module (r:A ring) (k:K->bool))
                            (ring_1 s) x) =
            free_module_map k h x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:A ring`; `k:K->bool`;
      `restrict_scalars (h:A->C) (free_module (s:C ring) (k:K->bool))`]
      MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
    REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS_GEN THEN EXISTS_TAC `s:C ring` THEN
      ASM_REWRITE_TAC[MODULE_FREE_MODULE];
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC `restrict_scalars (h:A->C)
                   (base_change_module (r,s) h
                     (free_module (r:A ring) (k:K->bool)))` THEN
      REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT_GEN;
                   MODULE_FREE_MODULE] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS_GEN THEN
      EXISTS_TAC `s:C ring` THEN
      ASM_SIMP_TAC[MODULE_ISOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FREE_MODULE_MAP];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_MAP_BASIS] THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM(MATCH_MP th (ASSUME `(i:K) IN k`))]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `x:K->A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `FST(free_module (r:A ring) (k:K->bool))`;
                 `SND(free_module (r:A ring) (k:K->bool))`; `c:C`]
    BASE_CHANGE_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_1 s:C`; `x:K->A`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (ASSUME `(x:K->A) IN group_carrier(FST(free_module r k))`))]) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_comb(concl th) &&
    fst(dest_const(fst(strip_comb(concl th)))) = "module_isomorphism" &&
    can (find_term ((=) `qs:((C#(K->A)->A)->bool)->(K->C)`)) (concl th))) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
                 `free_module (r:A ring) (k:K->bool)`]
    MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_INTO_RESTRICT_SCALARS;
                  group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Supplements: base change along two ring homomorphisms that agree on the   *)
(* ring, and along a composite of ring homomorphisms.                        *)
(* ========================================================================= *)

let BASE_CHANGE_MODULE_EQ = prove
 (`!r s (h:A->C) h' (M:B group#(A->B->B)).
        (!a. a IN ring_carrier r ==> h' a = h a)
        ==> base_change_module (r,s) h' M = base_change_module (r,s) h M`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:C ring`; `h:A->C`; `h':A->C`;
                       `G:B group`; `e:A->B->B`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`;
     `(ring_additive_group (s:C ring),(\a x. ring_mul s ((h:A->C) a) x))`;
     `(ring_additive_group (s:C ring),(\a x. ring_mul s ((h':A->C) a) x))`;
     `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`]
    (INST_TYPE [`:(B#C->A)->bool`,`:D`] TENSOR_MODULE_SOURCE_EQ)) THEN
  ANTS_TAC THENL [REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[base_change_module; algebra_module; tensor_module_map; th]));;

let ISOMORPHIC_BASE_CHANGE_MODULE_COMPOSE = prove
 (`!r s t (h:A->C) (k:C->E) (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) k /\ module r M
        ==> isomorphic_module t
             (base_change_module (r,t) (k o h) M,
              base_change_module (s,t) k (base_change_module (r,s) h M))`,
  let lemma = prove
   (`!(r:A ring) (s:C ring) (t:E ring) h k (G:B group) e (G1:D group) e1
        (G2:F group) e2 (G3:H group) e3 i1 i2 i3.
         ring_homomorphism(r,s) h /\ ring_homomorphism(s,t) k /\
         module s (G1,e1) /\ module t (G2,e2) /\ module t (G3,e3) /\
         module_homomorphism r ((G,e),(G1,\a. e1 (h a))) i1 /\
         module_homomorphism s ((G1,e1),(G2,\a. e2 (k a))) i2 /\
         module_homomorphism r ((G,e),(G3,\a. e3 (k (h a)))) i3 /\
         (!f. module_homomorphism r ((G,e),(G2,\a. e2 (k (h a)))) f
              ==> ?q. module_homomorphism t ((G3,e3),(G2,e2)) q /\
                      !x. x IN group_carrier G ==> q(i3 x) = f x) /\
         (!f. module_homomorphism r ((G,e),(G3,\a. e3 (k (h a)))) f
              ==> ?q. module_homomorphism s ((G1,e1),(G3,\b. e3 (k b))) q /\
                      !x. x IN group_carrier G ==> q(i1 x) = f x) /\
         (!f. module_homomorphism s ((G1,e1),(G3,\b. e3 (k b))) f
              ==> ?q. module_homomorphism t ((G2,e2),(G3,e3)) q /\
                      !x. x IN group_carrier G1 ==> q(i2 x) = f x) /\
         (!q q'. module_homomorphism t ((G3,e3),(G3,e3)) q /\
                 module_homomorphism t ((G3,e3),(G3,e3)) q' /\
                 (!x. x IN group_carrier G ==> q(i3 x) = q'(i3 x))
                 ==> !z. z IN group_carrier G3 ==> q z = q' z) /\
         (!q q'. module_homomorphism t ((G2,e2),(G2,e2)) q /\
                 module_homomorphism t ((G2,e2),(G2,e2)) q' /\
                 (!x. x IN group_carrier G1 ==> q(i2 x) = q'(i2 x))
                 ==> !z. z IN group_carrier G2 ==> q z = q' z) /\
         (!q q'. module_homomorphism s ((G1,e1),(G2,\b. e2 (k b))) q /\
                 module_homomorphism s ((G1,e1),(G2,\b. e2 (k b))) q' /\
                 (!x. x IN group_carrier G ==> q(i1 x) = q'(i1 x))
                 ==> !z. z IN group_carrier G1 ==> q z = q' z)
         ==> isomorphic_module t ((G3,e3),(G2,e2))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rh") (CONJUNCTS_THEN2
        (LABEL_TAC "rk")
     (CONJUNCTS_THEN2 (LABEL_TAC "m1") (CONJUNCTS_THEN2 (LABEL_TAC "m2")
     (CONJUNCTS_THEN2 (LABEL_TAC "m3") (CONJUNCTS_THEN2 (LABEL_TAC "h1")
     (CONJUNCTS_THEN2 (LABEL_TAC "h2") (CONJUNCTS_THEN2 (LABEL_TAC "h3")
     (CONJUNCTS_THEN2 (LABEL_TAC "u3") (CONJUNCTS_THEN2 (LABEL_TAC "u1")
     (CONJUNCTS_THEN2 (LABEL_TAC "u2") (CONJUNCTS_THEN2 (LABEL_TAC "e3")
     (CONJUNCTS_THEN2 (LABEL_TAC "e2") (LABEL_TAC "e1")))))))))))))) THEN
    SUBGOAL_THEN `!x. x IN group_carrier G ==> (i1:B->D) x IN group_carrier G1`
    (LABEL_TAC "in1") THENL
     [REMOVE_THEN "h1" (MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `module_homomorphism (r:A ring)
       ((G:B group,e:A->B->B),(G2:F group,\a. (e2:E->F->F)
           ((k:C->E)((h:A->C) a))))
       ((i2:D->F) o (i1:B->D))` (LABEL_TAC "c21") THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `(G1:D group,\a. (e1:C->D->D) ((h:A->C) a))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G1:D group`;
        `e1:C->D->D`; `G2:F group`; `\a. (e2:E->F->F) ((k:C->E) a)`;
        `i2:D->F`] MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "u3" (MP_TAC o SPEC `(i2:D->F) o (i1:B->D)`) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `fwd:H->F` (CONJUNCTS_THEN2 (LABEL_TAC "phm")
      (LABEL_TAC "ph"))) THEN
    REMOVE_THEN "u1" (MP_TAC o SPEC `i3:B->H`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `f1:D->H` (CONJUNCTS_THEN2 (LABEL_TAC "f1m")
      (LABEL_TAC "f1"))) THEN
    REMOVE_THEN "u2" (MP_TAC o SPEC `f1:D->H`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `bwd:F->H` (CONJUNCTS_THEN2 (LABEL_TAC "psm")
      (LABEL_TAC "ps"))) THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN EXISTS_TAC `fwd:H->F` THEN
    MP_TAC(ISPECL
     [`t:E ring`; `G3:H group`; `e3:E->H->H`; `G2:F group`; `e2:E->F->F`;
      `fwd:H->F`; `bwd:F->H`] MODULE_ISOMORPHISM_FROM_INVERSES) THEN
    MATCH_MP_TAC(TAUT `p ==> (p ==> q /\ r) ==> q`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REMOVE_THEN "e3" (MP_TAC o SPECL [`(bwd:F->H) o (fwd:H->F)`;
         `\x:H. x`]) THEN
      REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(G2:F group,e2:E->F->F)` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN `!x. x IN group_carrier G1 ==> (fwd:H->F)((f1:D->H) x) =
          (i2:D->F) x`
      (LABEL_TAC "pf") THENL
       [REMOVE_THEN "e1" (MP_TAC o SPECL [`(fwd:H->F) o (f1:D->H)`;
           `i2:D->F`]) THEN
        REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(G3:H group,\b. (e3:E->H->H) ((k:C->E) b))` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `G3:H group`;
          `e3:E->H->H`; `G2:F group`; `e2:E->F->F`; `fwd:H->F`]
          MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "e2" (MP_TAC o SPECL [`(fwd:H->F) o (bwd:F->H)`;
          `\x:F. x`]) THEN
      REWRITE_TAC[o_THM; MODULE_HOMOMORPHISM_ID] THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `(G3:H group,e3:E->H->H)` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]]) in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `s:C ring`; `t:E ring`; `h:A->C`;
    `k:C->E`; `G:B group`; `e:A->B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,t:E ring) ((k:C->E) o (h:A->C))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `base_change_module (r:A
      ring,s:C ring) (h:A->C) (G:B group,e:A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `t:E ring`; `(k:C->E) o (h:A->C)`;
    `(G:B group,e:A->B->B)`] MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `FST(base_change_module
      (r:A ring,t:E ring) ((k:C->E) o (h:A->C)) (G:B group,e:A->B->B))`;
          `SND(base_change_module (r:A ring,t:E ring) ((k:C->E) o (h:A->C))
              (G:B group,e:A->B->B))`]
    MODULE_RESTRICT_SCALARS) THEN ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `FST(base_change_module
      (s:C ring,t:E ring) (k:C->E) (base_change_module (r:A ring,s:C ring)
          (h:A->C) (G:B group,e:A->B->B)))`; `SND(base_change_module (s:C
              ring,t:E ring) (k:C->E) (base_change_module (r:A ring,s:C ring)
                  (h:A->C) (G:B group,e:A->B->B)))`]
    MODULE_RESTRICT_SCALARS) THEN ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PAIR] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM PAIR] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `t:E ring`; `h:A->C`; `k:C->E`;
    `G:B group`; `e:A->B->B`; `FST(base_change_module (r:A ring,s:C ring)
        (h:A->C) (G:B group,e:A->B->B))`; `SND(base_change_module (r:A
            ring,s:C ring) (h:A->C) (G:B group,e:A->B->B))`;
                `FST(base_change_module (s:C ring,t:E ring) (k:C->E)
                    (base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
                        group,e:A->B->B)))`;
    `SND(base_change_module (s:C ring,t:E ring) (k:C->E) (base_change_module
        (r:A ring,s:C ring) (h:A->C) (G:B group,e:A->B->B)))`;
            `FST(base_change_module (r:A ring,t:E ring) ((k:C->E) o (h:A->C))
                (G:B group,e:A->B->B))`; `SND(base_change_module (r:A ring,t:E
                    ring) ((k:C->E) o (h:A->C)) (G:B group,e:A->B->B))`;
    `module_tensor (r:A ring) (algebra_module (r,s:C ring) (h:A->C),
       (G:B group,e:A->B->B)) (ring_1 s)`;
    `module_tensor (s:C ring) (algebra_module (s,t:E ring)
        (k:C->E),base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
            group,e:A->B->B))
       (ring_1 t)`;
    `module_tensor (r:A ring) (algebra_module (r,t:E ring) ((k:C->E) o h),
       (G:B group,e:A->B->B)) (ring_1 t)`] lemma) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `base_change_module (r:A
        ring,s:C ring) (h:A->C) (G:B group,e:A->B->B)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `t:E ring`; `(k:C->E) o (h:A->C)`;
      `(G:B group,e:A->B->B)`] MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_REWRITE_TAC[o_THM];
    MP_TAC(ISPECL [`r:A ring`; `t:E ring`; `(k:C->E) o (h:A->C)`;
      `G:B group`; `e:A->B->B`; `FST(base_change_module (s:C ring,t:E ring)
          (k:C->E) (base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
              group,e:A->B->B)))`; `SND(base_change_module (s:C ring,t:E ring)
                  (k:C->E) (base_change_module (r:A ring,s:C ring) (h:A->C)
                      (G:B group,e:A->B->B)))`]
      BASE_CHANGE_MODULE_UNIVERSAL) THEN
    ASM_REWRITE_TAC[PAIR; o_THM] THEN SMT_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
      `e:A->B->B`; `FST(base_change_module (r:A ring,t:E ring) ((k:C->E) o
          (h:A->C)) (G:B group,e:A->B->B))`; `\b. SND(base_change_module (r:A
              ring,t:E ring) ((k:C->E) o (h:A->C)) (G:B group,e:A->B->B))
                  ((k:C->E) b)`]
      BASE_CHANGE_MODULE_UNIVERSAL) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[PAIR] THEN SMT_TAC[];
    MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `FST(base_change_module
        (r:A ring,s:C ring) (h:A->C) (G:B group,e:A->B->B))`;
      `SND(base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
          group,e:A->B->B))`; `FST(base_change_module (r:A ring,t:E ring)
              ((k:C->E) o (h:A->C)) (G:B group,e:A->B->B))`;
                  `SND(base_change_module (r:A ring,t:E ring) ((k:C->E) o
                      (h:A->C)) (G:B group,e:A->B->B))`]
                          BASE_CHANGE_MODULE_UNIVERSAL) THEN
    ASM_REWRITE_TAC[PAIR] THEN SMT_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `t:E ring`; `(k:C->E) o (h:A->C)`;
      `G:B group`; `e:A->B->B`; `FST(base_change_module (r:A ring,t:E ring)
          ((k:C->E) o (h:A->C)) (G:B group,e:A->B->B))`;
              `SND(base_change_module (r:A ring,t:E ring) ((k:C->E) o
                  (h:A->C)) (G:B group,e:A->B->B))`]
      BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
    MP_TAC(ISPECL [`s:C ring`; `t:E ring`; `k:C->E`; `FST(base_change_module
        (r:A ring,s:C ring) (h:A->C) (G:B group,e:A->B->B))`;
      `SND(base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
          group,e:A->B->B))`; `FST(base_change_module (s:C ring,t:E ring)
              (k:C->E) (base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
                  group,e:A->B->B)))`; `SND(base_change_module (s:C ring,t:E
                      ring) (k:C->E) (base_change_module (r:A ring,s:C ring)
                          (h:A->C) (G:B group,e:A->B->B)))`]
      BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`;
      `e:A->B->B`; `FST(base_change_module (s:C ring,t:E ring) (k:C->E)
          (base_change_module (r:A ring,s:C ring) (h:A->C) (G:B
              group,e:A->B->B)))`; `\b. SND(base_change_module (s:C ring,t:E
                  ring) (k:C->E) (base_change_module (r:A ring,s:C ring)
                      (h:A->C) (G:B group,e:A->B->B))) ((k:C->E) b)`]
      BASE_CHANGE_MODULE_HOMOMORPHISM_EQ) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[PAIR] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements.                                                              *)
(* ------------------------------------------------------------------------- *)

let DUAL_MODULE_MAP_INJECTIVE = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (u:B->C) ph1 ph2.
        module r M /\ module r N /\
        IMAGE u (group_carrier(FST M)) = group_carrier(FST N) /\
        ph1 IN group_carrier(FST(dual_module r N)) /\
        ph2 IN group_carrier(FST(dual_module r N)) /\
        dual_module_map M u ph1 = dual_module_map M u ph2
        ==> ph1 = ph2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `group_carrier(FST(N:C group#(A->C->C)))` THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(dual_module r (N:C group#(A->C->C))))
        ==> w IN EXTENSIONAL (group_carrier(FST N))`
  (fun th -> ASM_SIMP_TAC[th]) THENL
   [ASM_SIMP_TAC[DUAL_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  UNDISCH_TAC `IMAGE (u:B->C) (group_carrier(FST(M:B group#(A->B->B)))) =
               group_carrier(FST(N:C group#(A->C->C)))` THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `y:C`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `x:B` o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "dual_module_map"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[dual_module_map; RESTRICTION]);;

let TENSOR_MODULE_MAP_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C))
     (M':D group#(A->D->D)) (N':E group#(A->E->E)) u u' v v'.
        (!x. x IN group_carrier(FST M) ==> u' x = u x) /\
        (!y. y IN group_carrier(FST N) ==> v' y = v y)
        ==> tensor_module_map r (M,N) (M',N') u' v' =
            tensor_module_map r (M,N) (M',N') u v`,
  let lemma = prove
   (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (P:D group#(A->D->D))
      b b'.
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> b' x y = b x y)
        ==> tensor_lift r (M,N) P b' = tensor_lift r (M,N) P b`,
    REWRITE_TAC[FORALL_PAIR_THM; tensor_lift; FST] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[]) in
  REWRITE_TAC[FORALL_PAIR_THM; tensor_module_map] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC lemma THEN ASM_SIMP_TAC[FST]);;

let GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) (G:D group) t t'.
        module r M /\ module r N /\
        group_homomorphism (FST(tensor_module r (M,N)),G) t /\
        group_homomorphism (FST(tensor_module r (M,N)),G) t' /\
        (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
               ==> t(module_tensor r (M,N) x y) =
                   t'(module_tensor r (M,N) x y))
        ==> !z. z IN group_carrier(FST(tensor_module r (M,N))) ==> t z = t' z`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  MAP_EVERY X_GEN_TAC
   [`G1:B group`; `e1:A->B->B`; `H1:C group`; `f1:A->C->C`;
    `G:D group`; `t:((B#C->A)->bool)->D`; `t':((B#C->A)->bool)->D`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H1:C group`;
                 `f1:A->C->C`] MODULE_TENSOR_BILINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TIN") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "TSL")
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `(G1:B group,e1:A->B->B)`;
                 `(H1:C group,f1:A->C->C)`] MODULE_TENSOR_MODULE) THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `pt = {module_tensor r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C))
                        x y | x,y | x IN group_carrier G1 /\
                                    y IN group_carrier H1}` THEN
  MP_TAC(ISPECL
   [`FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `G:D group`; `pt:((B#C->A)->bool)->bool`;
    `t:((B#C->A)->bool)->D`; `t':((B#C->A)->bool)->D`]
   GROUP_HOMOMORPHISMS_EQ_ON_GENERATORS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:(B#C->A)->bool` THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN EXPAND_TAC "pt" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:((B#C->A)->bool)->bool) SUBSET t
    ==> (!x. x IN t ==> (P:((B#C->A)->bool)->bool) x)
        ==> (!x. x IN s ==> P x)`) THEN
  MP_TAC(ISPECL [`r:A ring`; `G1:B group`; `e1:A->B->B`; `H1:C group`;
                 `f1:A->C->C`] MODULE_SPAN_MODULE_TENSOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `SND(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `pt:((B#C->A)->bool)->bool`;
    `group_carrier(subgroup_generated
      (FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C))))
      pt)`]
   MODULE_SPAN_MINIMAL)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBGROUP_GENERATED_SUBSET_CARRIER] THEN
  REWRITE_TAC[SUBMODULE_GEN; SUBGROUP_SUBGROUP_GENERATED] THEN
  MP_TAC(ISPECL
   [`FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `pt:((B#C->A)->bool)->bool`] SUBGROUP_SUBGROUP_GENERATED) THEN
  REWRITE_TAC[subgroup_of] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
   (LABEL_TAC "SGI") (CONJUNCTS_THEN2 (LABEL_TAC "SGV") (LABEL_TAC "SGM"))))
  THEN
  X_GEN_TAC `a:A` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `SND(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`]
   MODULE_SMUL_ID)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `SND(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`]
   MODULE_SMUL_INV)) THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`r:A ring`;
    `FST(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`;
    `SND(tensor_module r ((G1:B group,e1:A->B->B),(H1:C group,f1:A->C->C)))`]
   MODULE_SMUL_MUL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "XMU") THEN DISCH_THEN(LABEL_TAC "XIN") THEN
  DISCH_THEN(LABEL_TAC "XID") THEN
  MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT_STRONG THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:(B#C->A)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    EXPAND_TAC "pt" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:C`
     (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
       SUBST1_TAC))) THEN
    USE_THEN "TSL" (MP_TAC o SPECL [`a:A`; `x:B`; `y:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUBGROUP_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [USE_THEN "TIN" MATCH_MP_TAC THEN ASM_SMT_TAC[MODULE_SMUL];
      EXPAND_TAC "pt" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[MODULE_SMUL]];
    USE_THEN "XID" (fun th -> ASM_SIMP_TAC[th]);
    X_GEN_TAC `z:(B#C->A)->bool` THEN STRIP_TAC THEN
    USE_THEN "XIN" (fun th -> ASM_SIMP_TAC[th]);
    MAP_EVERY X_GEN_TAC [`z:(B#C->A)->bool`; `w:(B#C->A)->bool`] THEN
    STRIP_TAC THEN USE_THEN "XMU" (fun th -> ASM_SIMP_TAC[th])]);;

let TENSOR_MODULE_SEMILINEAR_MAP = prove
 (`!(r:A ring) (r':K ring) h (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (M':D group#(K->D->D)) (N':E group#(K->E->E)) u v.
        ring_homomorphism(r,r') h /\
        module r M /\ module r N /\ module r' M' /\ module r' N' /\
        module_homomorphism r (M,(FST M',\a. SND M' (h a))) u /\
        module_homomorphism r (N,(FST N',\a. SND N' (h a))) v
        ==> ?t. module_homomorphism r
                 (tensor_module r (M,N),
                  (FST(tensor_module r' (M',N')),
                   \a. SND(tensor_module r' (M',N')) (h a))) t /\
                (!x y. x IN group_carrier(FST M) /\ y IN group_carrier(FST N)
                       ==> t(module_tensor r (M,N) x y) =
                           module_tensor r' (M',N') (u x) (v y)) /\
                (!t'. group_homomorphism
                       (FST(tensor_module r (M,N)),
                        FST(tensor_module r' (M',N'))) t' /\
                      (!x y. x IN group_carrier(FST M) /\
                             y IN group_carrier(FST N)
                             ==> t'(module_tensor r (M,N) x y) =
                                 module_tensor r' (M',N') (u x) (v y))
                      ==> !z. z IN group_carrier(FST(tensor_module r (M,N)))
                              ==> t' z = t z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (h:A->K) a IN ring_carrier r'`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module r (FST(tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E))),
              \a. SND(tensor_module r' (M',N')) ((h:A->K) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `r':K ring` THEN
    ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r':K ring`; `M':D group#(K->D->D)`;
                 `N':E group#(K->E->E)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TIN") (CONJUNCTS_THEN2
   (LABEL_TAC "TAL") (CONJUNCTS_THEN2 (LABEL_TAC "TAR") (CONJUNCTS_THEN2
   (LABEL_TAC "TSL") (LABEL_TAC "TSR"))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  ABBREV_TAC
   `tl = tensor_lift r (M:B group#(A->B->B),N:C group#(A->C->C))
          (FST(tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E))),
           \a. SND(tensor_module r' (M',N')) ((h:A->K) a))
          (\x y. module_tensor r' (M',N') ((u:B->D) x) ((v:C->E) y))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `M:B group#(A->B->B)`; `N:C group#(A->C->C)`;
    `(FST(tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E))),
      \a. SND(tensor_module r' (M',N')) ((h:A->K) a))`;
    `\x y. module_tensor r' (M':D group#(K->D->D),N':E group#(K->E->E))
                         ((u:B->D) x) ((v:C->E) y)`]
   TENSOR_LIFT_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[MODULE_BILINEAR_GEN] THEN BETA_TAC THEN
    ASM_SIMP_TAC[];
    BETA_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[FST]
       (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)))
     ASSUME_TAC)] THEN
  EXISTS_TAC `tl:((B#C->A)->bool)->((D#E->K)->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t':((B#C->A)->bool)->((D#E->K)->bool)` THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ THEN
  EXISTS_TAC
   `FST(tensor_module r' (M':D group#(K->D->D),N':E group#(K->E->E)))` THEN
  ASM_SIMP_TAC[]);;

let BASE_CHANGE_SEMILINEAR_MAP = prove
 (`!(r:A ring) (r':K ring) (s:C ring) (s':L ring) h h' p q
    (M:B group#(A->B->B)) (M':D group#(K->D->D)) f.
        ring_homomorphism(r,r') p /\ ring_homomorphism(r,s) h /\
        ring_homomorphism(r',s') h' /\ ring_homomorphism(s,s') q /\
        (!a. a IN ring_carrier r ==> q(h a) = h'(p a)) /\
        module r M /\ module r' M' /\
        module_homomorphism r (M,(FST M',\a. SND M' (p a))) f
        ==> ?t. module_homomorphism s
                 (base_change_module (r,s) h M,
                  (FST(base_change_module (r',s') h' M'),
                   \c. SND(base_change_module (r',s') h' M') (q c))) t /\
                (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                       ==> t(module_tensor r (algebra_module (r,s) h,M) c x) =
                           module_tensor r' (algebra_module (r',s') h',M')
                                         (q c) (f x)) /\
                (!t'. group_homomorphism
                       (FST(base_change_module (r,s) h M),
                        FST(base_change_module (r',s') h' M')) t' /\
                      (!c x. c IN ring_carrier s /\ x IN group_carrier(FST M)
                             ==> t'(module_tensor r
                                     (algebra_module (r,s) h,M) c x) =
                                 module_tensor r'
                                  (algebra_module (r',s') h',M') (q c) (f x))
                      ==> !z. z IN group_carrier
                                     (FST(base_change_module (r,s) h M))
                              ==> t' z = t z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':K ring`; `p:A->K`;
    `algebra_module (r:A ring,s:C ring) h`; `M:B group#(A->B->B)`;
    `algebra_module (r':K ring,s':L ring) h'`; `M':D group#(K->D->D)`;
    `q:C->L`; `f:B->D`] TENSOR_MODULE_SEMILINEAR_MAP) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN ANTS_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; ALGEBRA_MODULE] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP]
    THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->C) a IN ring_carrier s` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th = `ring_homomorphism(r:A ring,s:C ring) h`))
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(s:C ring,s':L ring) q`)];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:((C#B->A)->bool)->((L#D->K)->bool)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "TV" o REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP])
     (LABEL_TAC "TU" o REWRITE_RULE[ALGEBRA_MODULE; RING_ADDITIVE_GROUP]))))
  THEN
  EXISTS_TAC `t:((C#B->A)->bool)->((L#D->K)->bool)` THEN
  ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND; BASE_CHANGE_MODULE] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[FST]
    (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)]) THEN
  X_GEN_TAC `c:C` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r:A ring,s:C ring) h`; `M:B group#(A->B->B)`;
    `FST(tensor_module r' (algebra_module (r':K ring,s':L ring) h',
                          M':D group#(K->D->D)))`;
    `(t:((C#B->A)->bool)->((L#D->K)->bool)) o
     SND(base_change_module (r:A ring,s:C ring) h (M:B group#(A->B->B))) c`;
    `SND(base_change_module (r':K ring,s':L ring) h' (M':D group#(K->D->D)))
      ((q:C->L) c) o (t:((C#B->A)->bool)->((L#D->K)->bool))`]
   GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN
  SUBGOAL_THEN `(q:C->L) c IN ring_carrier s'` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th = `ring_homomorphism(s:C ring,s':L ring) q`))
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `FST(tensor_module r (algebra_module (r:A ring,s:C ring) h,
                                     M:B group#(A->B->B)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
        `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `c:C`]
        BASE_CHANGE_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
      REWRITE_TAC[];
      FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[FST]
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)])];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `FST(tensor_module r' (algebra_module (r':K ring,s':L ring) h',
                                      M':D group#(K->D->D)))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[FST]
        (MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN th)]);
      MP_TAC(ISPECL [`r':K ring`; `s':L ring`; `h':K->L`;
        `FST(M':D group#(K->D->D))`; `SND(M':D group#(K->D->D))`;
        `(q:C->L) c`] BASE_CHANGE_MODULE_ACTION) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(MP_TAC o MATCH_MP
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o CONJUNCT1) THEN
      REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`c1:C`; `x:B`] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `c:C`]
      BASE_CHANGE_MODULE_ACTION) THEN
    MP_TAC(ISPECL [`r':K ring`; `s':L ring`; `h':K->L`;
      `FST(M':D group#(K->D->D))`; `SND(M':D group#(K->D->D))`;
      `(q:C->L) c`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "TV" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
    SUBGOAL_THEN `(f:B->D) x IN group_carrier(FST(M':D group#(K->D->D)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; FST]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:C->L) c1 IN ring_carrier s'` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
        check (fun th -> concl th = `ring_homomorphism(s:C ring,s':L ring) q`))
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(s:C ring,s':L ring) q`)]]);;

let BASE_CHANGE_RING_MODULE = prove
 (`!(r:A ring) (s:C ring) h.
        ring_homomorphism(r,s) h
        ==> ?t. module_isomorphism s
                 (base_change_module (r,s) h (ring_module r),ring_module s) t /\
                !c a. c IN ring_carrier s /\ a IN ring_carrier r
                      ==> t(module_tensor r
                              (algebra_module (r,s) h,ring_module r) c a) =
                          ring_mul s c (h a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->C)(ring_1 r) = ring_1 s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_1]; ALL_TAC] THEN
  ABBREV_TAC
   `t = tensor_lift r (algebra_module (r,s) (h:A->C),ring_module r)
                    (ring_additive_group s,\a. ring_mul s (h a))
                    (\c x. ring_mul s c (h x))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `ring_additive_group r:A group`;
    `ring_mul r:A->A->A`; `ring_additive_group s:C group`;
    `ring_mul s:C->C->C`; `h:A->C`] BASE_CHANGE_LIFT) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [REWRITE_TAC[ring_module; module_homomorphism; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    STRIP_TAC] THEN
  EXISTS_TAC `t:((C#A->A)->bool)->C` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (ring_module r)`;
    `ring_module(s:C ring)`; `t:((C#A->A)->bool)->C`;
    `\c. module_tensor r (algebra_module (r,s) (h:A->C),ring_module r)
                       c (ring_1 r)`]
   MODULE_ISOMORPHISM_FROM_INVERSE) THEN
  ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_RING_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `ring_module(r:A ring)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_RING_MODULE];
                  ALL_TAC] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TIN") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "TL")
     (LABEL_TAC "TR"))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    USE_THEN "TIN" (fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `ring_module(r:A ring)`;
    `FST(tensor_module r (algebra_module (r,s) (h:A->C),ring_module r))`;
    `(\c. module_tensor r (algebra_module (r,s) (h:A->C),ring_module r)
                        c (ring_1 r)) o (t:((C#A->A)->bool)->C)`;
    `\z:(C#A->A)->bool. z`]
   GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_RING_MODULE;
               GROUP_HOMOMORPHISM_ID] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[o_THM]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `ring_additive_group(s:C ring)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[BASE_CHANGE_MODULE; RING_MODULE_FST_SND];
      MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                     `ring_module(r:A ring)`]
                    MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_RING_MODULE]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 r:A` o CONJUNCT1) THEN
      REWRITE_TAC[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP; RING_1] THEN
      DISCH_THEN(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[ALGEBRA_MODULE]];
    ALL_TAC] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `a:A`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[o_THM] THEN
  TRANS_TAC EQ_TRANS
   `module_tensor r (algebra_module (r,s) (h:A->C),ring_module r) c
                    (ring_mul r a (ring_1 r))` THEN
  CONJ_TAC THENL [ALL_TAC; AP_TERM_TAC THEN ASM_SIMP_TAC[RING_MUL_RID]] THEN
  SUBGOAL_THEN `ring_mul s c ((h:A->C) a) = ring_mul s (h a) c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  USE_THEN "TL" (fun th -> ASM_SIMP_TAC[th; RING_1]) THEN
  USE_THEN "TR" (fun th -> ASM_SIMP_TAC[th; RING_1]));;

let BASE_CHANGE_TENSOR_MODULE = prove
 (`!(r:A ring) (s:C ring) h (M:B group#(A->B->B)) (N:D group#(A->D->D)).
        ring_homomorphism(r,s) h /\ module r M /\ module r N
        ==> ?t. module_isomorphism s
                 (base_change_module (r,s) h (tensor_module r (M,N)),
                  tensor_module s (base_change_module (r,s) h M,
                                   base_change_module (r,s) h N)) t /\
                !c m n. c IN ring_carrier s /\ m IN group_carrier(FST M) /\
                        n IN group_carrier(FST N)
                        ==> t(module_tensor r
                               (algebra_module (r,s) h,tensor_module r (M,N)) c
                               (module_tensor r (M,N) m n)) =
                            module_tensor s
                             (base_change_module (r,s) h M,
                              base_change_module (r,s) h N)
                             (module_tensor r (algebra_module (r,s) h,M) c m)
                             (module_tensor r (algebra_module (r,s) h,N)
                               (ring_1 s) n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `module s (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))) /\
    module s (base_change_module (r,s) (h:A->C) (N:D group#(A->D->D))) /\
    module r (algebra_module (r,s) (h:A->C))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE; MODULE_ALGEBRA_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(LABEL_TAC "XIN" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `N:D group#(A->D->D)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(LABEL_TAC "NIN" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`;
                 `N:D group#(A->D->D)`] MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "MNIN" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `tensor_module r (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))`;
    `(FST(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))),
      \a. SND(base_change_module (r,s) h M) (h a))`;
    `N:D group#(A->D->D)`; `N:D group#(A->D->D)`]
   TENSOR_MODULE_SOURCE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BASE_CHANGE_MODULE] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BASE_CHANGE_MODULE_RESTRICT THEN
    ASM_REWRITE_TAC[BASE_CHANGE_MODULE];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SE1")
     (CONJUNCTS_THEN2 (LABEL_TAC "SE2") (K ALL_TAC)))] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`;
    `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `N:D group#(A->D->D)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `fc:((((C#B->A)->bool)#((C#D->A)->bool)->C)->bool)->
       (((C#B->A)->bool)#D->A)->bool`
   (X_CHOOSE_THEN
    `gc:((((C#B->A)->bool)#D->A)->bool)->
        (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "FI") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "FV") (K ALL_TAC)))))))) THEN
  MP_TAC(ISPECL [`r:A ring`; `algebra_module (r,s) (h:A->C)`;
                 `M:B group#(A->B->B)`; `N:D group#(A->D->D)`]
                MODULE_ISOMORPHISM_TENSOR_ASSOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "HI") (LABEL_TAC "HV"))) THEN
  USE_THEN "HI" (MP_TAC o REWRITE_RULE[MODULE_ISOMORPHISM_GEN]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "HG")) THEN
  SUBGOAL_THEN
   `module_isomorphism s
     (left_tensor_module (r,s) (h:A->C)
       (base_change_module (r,s) h (M:B group#(A->B->B)),
        N:D group#(A->D->D)),
      base_change_module (r,s) h (tensor_module r (M,N)))
     (h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool)`
  (LABEL_TAC "LI") THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN] THEN
    REWRITE_TAC[LEFT_TENSOR_MODULE] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[BASE_CHANGE_MODULE] THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    X_GEN_TAC `t:C` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
      `N:D group#(A->D->D)`; `t:C`] LEFT_TENSOR_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LH") (LABEL_TAC "LV")) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`;
      `FST(tensor_module r (M:B group#(A->B->B),N:D group#(A->D->D)))`;
      `SND(tensor_module r (M:B group#(A->B->B),N:D group#(A->D->D)))`;
      `t:C`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_TENSOR_MODULE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "BH") (LABEL_TAC "BV")) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `s:C ring`; `h:A->C`; `FST(M:B group#(A->B->B))`;
      `SND(M:B group#(A->B->B))`; `t:C`] BASE_CHANGE_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "MH") (LABEL_TAC "MV")) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))`;
      `N:D group#(A->D->D)`;
      `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                            tensor_module r (M:B group#(A->B->B),
                                             N:D group#(A->D->D))))`;
      `(h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool) o
       SND(left_tensor_module (r,s) (h:A->C)
            (base_change_module (r,s) h (M:B group#(A->B->B)),
             N:D group#(A->D->D))) (t:C)`;
      `SND(base_change_module (r,s) (h:A->C)
            (tensor_module r (M:B group#(A->B->B),N:D group#(A->D->D))))
          (t:C) o
       (h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool)`]
     GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(tensor_module r (tensor_module r (algebra_module (r,s) (h:A->C),
                                              M:B group#(A->B->B)),
                             N:D group#(A->D->D)))` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      USE_THEN "LH" (MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[];
      MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                             tensor_module r (M:B group#(A->B->B),
                                              N:D group#(A->D->D))))` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
      USE_THEN "BH" (MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:(C#B->A)->bool`; `n:D`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(p:(C#B->A)->bool) IN
      group_carrier(FST(base_change_module (r,s) (h:A->C)
                         (M:B group#(A->B->B))))`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[BASE_CHANGE_MODULE]; ALL_TAC] THEN
    USE_THEN "LV" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `tensor_module r (algebra_module (r,s) (h:A->C),M:B group#(A->B->B))`;
      `N:D group#(A->D->D)`] MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
    ASM_REWRITE_TAC[MODULE_TENSOR_MODULE] THEN
    DISCH_THEN(MP_TAC o SPEC `n:D` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism
       (FST(tensor_module r (algebra_module (r,s) (h:A->C),
                             M:B group#(A->B->B))),
        FST(tensor_module r (algebra_module (r,s) h,
                             tensor_module r (M,N:D group#(A->D->D)))))
       ((h0:((((C#B->A)->bool)#D->A)->bool)->
            (C#((B#D->A)->bool)->A)->bool) o
        (\q. module_tensor r (tensor_module r (algebra_module (r,s) h,M),N)
                           q (n:D)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC
       `FST(tensor_module r (tensor_module r (algebra_module (r,s) (h:A->C),
                                              M:B group#(A->B->B)),
                             N:D group#(A->D->D)))` THEN
      ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `M:B group#(A->B->B)`;
      `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                            tensor_module r (M:B group#(A->B->B),
                                             N:D group#(A->D->D))))`;
      `((h0:((((C#B->A)->bool)#D->A)->bool)->
            (C#((B#D->A)->bool)->A)->bool) o
        (\q. module_tensor r
              (tensor_module r (algebra_module (r,s) (h:A->C),
                                M:B group#(A->B->B)),N:D group#(A->D->D))
              q (n:D))) o
       SND(base_change_module (r,s) h M) (t:C)`;
      `SND(base_change_module (r,s) (h:A->C)
            (tensor_module r (M:B group#(A->B->B),N:D group#(A->D->D))))
          (t:C) o
       ((h0:((((C#B->A)->bool)#D->A)->bool)->
            (C#((B#D->A)->bool)->A)->bool) o
        (\q. module_tensor r (tensor_module r (algebra_module (r,s) h,M),N)
                           q (n:D)))`]
     GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
    REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                               M:B group#(A->B->B)))` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "MH" (MP_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
        REWRITE_TAC[];
        MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC
         `FST(tensor_module r (algebra_module (r,s) (h:A->C),
                               tensor_module r (M:B group#(A->B->B),
                                                N:D group#(A->D->D))))` THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "BH" (MP_TAC o
          MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`c:C`; `m:B`] THEN
      REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_MUL];
      DISCH_THEN(MP_TAC o SPEC `p:(C#B->A)->bool`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism s
     (tensor_module s (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)),
                       base_change_module (r,s) h (N:D group#(A->D->D))),
      base_change_module (r,s) h (tensor_module r (M,N)))
     ((h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool) o
      (fc:((((C#B->A)->bool)#((C#D->A)->bool)->C)->bool)->
          (((C#B->A)->bool)#D->A)->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `left_tensor_module (r,s) (h:A->C)
       (base_change_module (r,s) h (M:B group#(A->B->B)),
        N:D group#(A->D->D))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:C ring`;
    `tensor_module s (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)),
                      base_change_module (r,s) h (N:D group#(A->D->D)))`;
    `base_change_module (r,s) (h:A->C)
      (tensor_module r (M:B group#(A->B->B),N:D group#(A->D->D)))`;
    `(h0:((((C#B->A)->bool)#D->A)->bool)->(C#((B#D->A)->bool)->A)->bool) o
     (fc:((((C#B->A)->bool)#((C#D->A)->bool)->C)->bool)->
         (((C#B->A)->bool)#D->A)->bool)`]
   MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_TENSOR_MODULE; MODULE_BASE_CHANGE_MODULE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `t0:((C#((B#D->A)->bool)->A)->bool)->
       (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "TS")
     (K ALL_TAC)))) THEN
  EXISTS_TAC
   `t0:((C#((B#D->A)->bool)->A)->bool)->
       (((C#B->A)->bool)#((C#D->A)->bool)->C)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:C`; `m:B`; `n:D`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:C ring`; `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `base_change_module (r,s) (h:A->C) (N:D group#(A->D->D))`]
   MODULE_TENSOR_BILINEAR_GEN) THEN
  ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  DISCH_THEN(LABEL_TAC "SIN" o CONJUNCT1) THEN
  USE_THEN "TS" (MP_TAC o SPEC
   `module_tensor s
     (base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)),
      base_change_module (r,s) h (N:D group#(A->D->D)))
     (module_tensor r (algebra_module (r,s) h,M) (c:C) (m:B))
     (module_tensor r (algebra_module (r,s) h,N) (ring_1 s) (n:D))`) THEN
  ANTS_TAC THENL [USE_THEN "SIN" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1];
                  ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "FV" (fun th -> ASM_SIMP_TAC[th; RING_1; BASE_CHANGE_MODULE]) THEN
  ASM_SIMP_TAC[MODULE_1_SMUL_GEN; BASE_CHANGE_MODULE] THEN
  USE_THEN "HV" (fun th -> ASM_SIMP_TAC[th; ALGEBRA_MODULE;
                                        RING_ADDITIVE_GROUP]));;

let BASE_CHANGE_TRANSITIVE = prove
 (`!(r:A ring) (s:C ring) (u:E ring) h k (M:B group#(A->B->B)).
        ring_homomorphism(r,s) h /\ ring_homomorphism(s,u) k /\ module r M
        ==> ?t. module_isomorphism u
                 (base_change_module (s,u) k (base_change_module (r,s) h M),
                  base_change_module (r,u) (k o h) M) t /\
                !c d m. c IN ring_carrier u /\ d IN ring_carrier s /\
                        m IN group_carrier(FST M)
                        ==> t(module_tensor s
                               (algebra_module (s,u) k,
                                base_change_module (r,s) h M) c
                               (module_tensor r (algebra_module (r,s) h,M)
                                 d m)) =
                            module_tensor r (algebra_module (r,u) (k o h),M)
                             (ring_mul u c (k d)) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(FST(algebra_module (s,u) (k:C->E)),
     \a. SND(algebra_module (s,u) k) ((h:A->C) a)) =
    algebra_module (r:A ring,u) (k o h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module; o_THM; FST; SND]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `s:C ring`; `h:A->C`; `algebra_module (s,u) (k:C->E)`;
    `M:B group#(A->B->B)`] TENSOR_MODULE_BASE_CHANGE_CANCEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool`
   (X_CHOOSE_THEN `g:((E#B->A)->bool)->(E#((C#B->A)->bool)->C)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "FI") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "FV") (K ALL_TAC)))))))) THEN
  USE_THEN "FI"
   (MP_TAC o REWRITE_RULE[MODULE_ISOMORPHISM_GEN; LEFT_TENSOR_MODULE]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "FG")) THEN
  EXISTS_TAC `f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`c:E`; `d:C`; `m:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(k:C->E) d IN ring_carrier u` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "FV" (fun th ->
      ASM_SIMP_TAC[th; ALGEBRA_MODULE; RING_ADDITIVE_GROUP]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_MUL_SYM]] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
  X_GEN_TAC `t:E` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`s:C ring`; `u:E ring`; `k:C->E`;
    `FST(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`;
    `SND(base_change_module (r,s) (h:A->C) (M:B group#(A->B->B)))`; `t:E`]
   BASE_CHANGE_MODULE_ACTION) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A1H") (LABEL_TAC "A1V")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `u:E ring`; `(k:C->E) o (h:A->C)`;
    `FST(M:B group#(A->B->B))`; `SND(M:B group#(A->B->B))`; `t:E`]
   BASE_CHANGE_MODULE_ACTION) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A2H") (LABEL_TAC "A2V")) THEN
  SUBGOAL_THEN
   `!q. q IN ring_carrier u
        ==> group_homomorphism
             (FST(tensor_module r (algebra_module (r,s) (h:A->C),
                                   M:B group#(A->B->B))),
              FST(tensor_module r (algebra_module (r,u) ((k:C->E) o h),M)))
             (\y. (f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool)
                  (module_tensor s
                    (algebra_module (s,u) k,base_change_module (r,s) h M)
                    q y))`
  (LABEL_TAC "GQ") THENL
   [X_GEN_TAC `q:E` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] GROUP_HOMOMORPHISM_COMPOSE) THEN
    EXISTS_TAC
     `FST(tensor_module s (algebra_module (s,u) (k:C->E),
                           base_change_module (r,s) (h:A->C)
                            (M:B group#(A->B->B))))` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    MP_TAC(ISPECL
     [`s:C ring`; `algebra_module (s,u) (k:C->E)`;
      `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`]
     MODULE_HOMOMORPHISM_MODULE_TENSOR) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_BASE_CHANGE_MODULE];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `q:E` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[BASE_CHANGE_MODULE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:C ring`; `algebra_module (s,u) (k:C->E)`;
    `base_change_module (r,s) (h:A->C) (M:B group#(A->B->B))`;
    `FST(tensor_module r (algebra_module (r:A ring,u:E ring)
                          ((k:C->E) o (h:A->C)),M:B group#(A->B->B)))`;
    `(f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool) o
     SND(base_change_module (s,u) (k:C->E)
          (base_change_module (r,s) (h:A->C) M)) (t:E)`;
    `SND(base_change_module (r,u) ((k:C->E) o (h:A->C)) M) (t:E) o
     (f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool)`]
   GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; MODULE_BASE_CHANGE_MODULE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `FST(tensor_module s (algebra_module (s,u) (k:C->E),
                           base_change_module (r,s) (h:A->C)
                            (M:B group#(A->B->B))))` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    USE_THEN "A1H" (MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `FST(tensor_module r (algebra_module (r:A ring,u:E ring)
                           ((k:C->E) o (h:A->C)),M:B group#(A->B->B)))` THEN
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM] THEN
    USE_THEN "A2H" (MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:E`; `y:(C#B->A)->bool`] THEN
  REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
  USE_THEN "A1V" (fun th -> ASM_SIMP_TAC[th]) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `algebra_module (r,s) (h:A->C)`; `M:B group#(A->B->B)`;
    `FST(tensor_module r (algebra_module (r:A ring,u:E ring)
                          ((k:C->E) o (h:A->C)),M:B group#(A->B->B)))`;
    `\y. (f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool)
         (module_tensor s
           (algebra_module (s,u) (k:C->E),
            base_change_module (r,s) (h:A->C) M)
           (ring_mul u (t:E) p) y)`;
    `\y. SND(base_change_module (r,u) ((k:C->E) o (h:A->C)) M) (t:E)
          ((f:((E#((C#B->A)->bool)->C)->bool)->(E#B->A)->bool)
           (module_tensor s
             (algebra_module (s,u) k,base_change_module (r,s) h M) p y))`]
   GROUP_HOMOMORPHISM_TENSOR_MODULE_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE; RING_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[o_DEF] GROUP_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC
       `FST(tensor_module r (algebra_module (r:A ring,u:E ring)
                             ((k:C->E) o (h:A->C)),M:B group#(A->B->B)))` THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "A2H" (MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`d:C`; `m:B`] THEN
    REWRITE_TAC[ALGEBRA_MODULE; RING_ADDITIVE_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(k:C->E) d IN ring_carrier u` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    USE_THEN "FV" (fun th ->
      ASM_SIMP_TAC[th; ALGEBRA_MODULE; RING_ADDITIVE_GROUP; RING_MUL]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[RING_MUL_AC];
    DISCH_THEN(MP_TAC o SPEC `y:(C#B->A)->bool`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[BASE_CHANGE_MODULE]; REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Supplements: general lemmas.                                              *)
(* ------------------------------------------------------------------------- *)

let BASE_CHANGE_MODULE_SPAN_UNIT = prove
 (`!(r:A ring) (s:C ring) h G (e:A->B->B).
        ring_homomorphism(r,s) h /\ module r (G,e)
        ==> module_span s (base_change_module (r,s) h (G,e))
             (IMAGE (module_tensor r (algebra_module (r,s) h,(G,e)) (ring_1 s))
                    (group_carrier G)) =
            group_carrier(FST(base_change_module (r,s) h (G,e)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
    MODULE_BASE_CHANGE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PAIR] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> module_tensor r
             (algebra_module (r:A ring,s:C ring) (h:A->C),(G:B group,e:A->B->B))
             (ring_1 s) z IN
            group_carrier(FST(base_change_module (r,s) h (G,e)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`]
      MODULE_HOMOMORPHISM_BASE_CHANGE_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    REWRITE_TAC[FST];
    ALL_TAC] THEN
  ABBREV_TAC
   `sp = module_span s
          (base_change_module (r:A ring,s:C ring) (h:A->C)
                              (G:B group,e:A->B->B))
          (IMAGE (module_tensor r (algebra_module (r,s) h,(G,e)) (ring_1 s))
                 (group_carrier G))` THEN
  SUBGOAL_THEN
   `submodule s (FST(base_change_module (r:A ring,s:C ring) (h:A->C)
                                        (G:B group,e:A->B->B)),
                 SND(base_change_module (r,s) h (G,e))) sp`
  ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN REWRITE_TAC[PAIR] THEN
    MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_SIMP_TAC[MODULE_BASE_CHANGE_MODULE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBSET); ALL_TAC] THEN
  REWRITE_TAC[BASE_CHANGE_MODULE] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `FST(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `SND(algebra_module (r:A ring,s:C ring) (h:A->C))`;
    `G:B group`; `e:A->B->B`] MODULE_SPAN_MODULE_TENSOR) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `FST(tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                          (G:B group,e:A->B->B)))`;
    `SND(tensor_module r (algebra_module (r:A ring,s:C ring) (h:A->C),
                          (G:B group,e:A->B->B)))`;
    `{module_tensor r (algebra_module (r:A ring,s:C ring) (h:A->C),
                       (G:B group,e:A->B->B)) x y | x,y |
      x IN group_carrier(FST(algebra_module (r,s) h)) /\
      y IN group_carrier G}`;
    `sp:((C#B->A)->bool)->bool`] MODULE_SPAN_MINIMAL) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBMODULE_GEN] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [submodule]) THEN
    REWRITE_TAC[BASE_CHANGE_MODULE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `w:(C#B->A)->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `(G:B group,e:A->B->B)`;
                   `a:A`; `w:(C#B->A)->bool`] BASE_CHANGE_MODULE_RESTRICT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[BASE_CHANGE_MODULE] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
      ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; ALGEBRA_MODULE;
              RING_ADDITIVE_GROUP] THEN
  X_GEN_TAC `w:(C#B->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (X_CHOOSE_THEN `c:C`
   (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:C ring`; `h:A->C`; `G:B group`; `e:A->B->B`;
                 `c:C`] BASE_CHANGE_MODULE_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`ring_1 s:C`; `y:B`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "sp" THEN MATCH_MP_TAC MODULE_SPAN_INC_CARRIER THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]);;

let MODULE_TENSOR_GENERATOR_BIJ = prove
 (`!(r:A ring) (G:B group) (e:A->B->B) (H:C group) (f:A->C->C) x y.
        module r (G,e) /\ module r (H,f) /\
        x IN group_carrier G /\ y IN group_carrier H /\
        BIJ (\a. e a x) (ring_carrier r) (group_carrier G) /\
        BIJ (\a. f a y) (ring_carrier r) (group_carrier H)
        ==> module_tensor r ((G,e),(H,f)) x y IN
            group_carrier(FST(tensor_module r ((G,e),(H,f)))) /\
            BIJ (\a. SND(tensor_module r ((G,e),(H,f))) a
                      (module_tensor r ((G,e),(H,f)) x y))
                (ring_carrier r)
                (group_carrier(FST(tensor_module r ((G,e),(H,f)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `H:C group`;
                 `f:A->C->C`] MODULE_TENSOR_BILINEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tin") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (LABEL_TAC "rsm"))))) THEN
  CONJ_TAC THENL
   [USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `x:B`]
    MODULE_ISOMORPHISM_RING_MODULE_BIJ) THEN
  MP_TAC(ISPECL [`r:A ring`; `H:C group`; `f:A->C->C`; `y:C`]
    MODULE_ISOMORPHISM_RING_MODULE_BIJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "uy") THEN DISCH_THEN(LABEL_TAC "ux") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `ring_module(r:A ring)`; `ring_module(r:A ring)`;
    `(G:B group,e:A->B->B)`; `(H:C group,f:A->C->C)`;
    `\a:A. (e:A->B->B) a x`; `\a:A. (f:A->C->C) a y`]
   MODULE_ISOMORPHISM_TENSOR_MODULE_MAP) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN DISCH_THEN(LABEL_TAC "T") THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_additive_group(r:A ring)`;
                 `ring_mul(r:A ring)`]
    MODULE_ISOMORPHISM_TENSOR_RING_MODULE) THEN
  REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  DISCH_THEN(LABEL_TAC "J" o CONJUNCT2) THEN
  USE_THEN "J" (fun thj -> USE_THEN "T" (fun tht ->
    MP_TAC(MATCH_MP MODULE_ISOMORPHISM_COMPOSE (CONJ thj tht)))) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM;
              RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "im") (LABEL_TAC "inj")))) THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (tensor_module_map r (ring_module r,ring_module r)
              ((G,e),(H,f)) (\a:A. (e:A->B->B) a x) (\a:A. (f:A->C->C) a y) o
             module_tensor r (ring_module r,ring_module r) (ring_1 r)) a =
            SND(tensor_module r ((G,e),(H,f))) a
             (module_tensor r ((G,e),(H,f)) x y)`
  (LABEL_TAC "pt") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; ring_module] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
      `ring_additive_group(r:A ring)`; `ring_mul(r:A ring)`;
      `G:B group`; `e:A->B->B`; `H:C group`; `f:A->C->C`;
      `\a:A. (e:A->B->B) a x`; `\a:A. (f:A->C->C) a y`] TENSOR_MODULE_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
      CONJ_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`ring_1(r:A ring)`; `a:A`] o CONJUNCT2)] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; RING_1] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_1_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "rsm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BIJ; INJ; SURJ] THEN
  USE_THEN "pt" MP_TAC THEN USE_THEN "inj" MP_TAC THEN
  USE_THEN "im" (MP_TAC o REWRITE_RULE[IN_IMAGE] o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  SMT_TAC[]);;
