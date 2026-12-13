(* ========================================================================= *)
(* Deformation conditions, the base layer. A property Q of lifts over        *)
(* Artinian local l-algebras, a predicate on the algebra (a,h,p) and the     *)
(* lift rho, defines the subfunctor D_Q of D (deformations_cond); the        *)
(* closure axioms are invariance under strict equivalence                    *)
(* (lift_condition_strict), stability under pushforward                      *)
(* (lift_condition_pushforward), detection along a jointly injective pair of *)
(* morphisms (lift_condition_joint, covering fibre products and injective    *)
(* morphisms) and validity over every copy of the residue field              *)
(* (lift_condition_residue_field): Gouvea's Park City lectures, Lecture 6,   *)
(* Definitions 6.1 and 6.2, pp. 302-303, and Mazur's chapter in              *)
(* Cornell-Silverman-Stevens, Section 23, pp. 289-290. D_Q satisfies (H1)    *)
(* when Q does (DEFORMATIONS_COND_FIBRE_PRODUCT_ONTO), and conditions        *)
(* combine by conjunction.                                                   *)
(*                                                                           *)
(* The kernel of a lift (lift_kernel) gives the conditions used in the core: *)
(* for a family kers of subsets of G closed under finite intersections and   *)
(* upward closed among subgroups (kernel_filter), the classes of lifts whose *)
(* kernels lie in kers form the functor D_F = kernel_deformations of         *)
(* schlessinger.ml and mazur.ml. All subgroups give D                        *)
(* (KERNEL_DEFORMATIONS_SUBGROUPS); the open subgroups of a topological      *)
(* group give the continuous deformations                                    *)
(* (OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL); the subgroups containing an  *)
(* inertia group give unramified deformations; intersections of families     *)
(* give conjunctions. The relative theory over the hull of D_F is in         *)
(* defcondition.ml.                                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 40 theorems of this file are kept.  *)

needs "FLT/deformation.ml";;

(* ------------------------------------------------------------------------- *)
(* The subfunctor D_Q and its first properties. D_Q(a) is a subset of D(a)   *)
(* (DEFORMATIONS_COND_SUBSET). Under invariance by strict equivalence, the   *)
(* class of a lift is in D_Q(a) exactly when the lift has property Q         *)
(* (IN_DEFORMATIONS_COND). The map D(f) takes D_Q(a) into D_Q(b) under the   *)
(* pushforward axiom, so D_Q is a subfunctor of D (DEFORMATIONS_MAP_COND;    *)
(* Gouvea, Problem 6.1, p. 303), and the joint axiom holds for classes       *)
(* (DEFORMATIONS_COND_JOINT).                                                *)
(* ------------------------------------------------------------------------- *)

let deformations_cond = new_definition
 `deformations_cond (G:H group) n (k:K ring) rb (a:A ring,h:L->A,p:A->K)
                    (Q:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) =
        {deformation_class G n k rb a p rho |
         rho | deformation_lift G n k rb a p rho /\ Q (a,h,p) rho}`;;

let lift_condition_strict = new_definition
 `lift_condition_strict (G:H group) n (k:K ring) rb (l:L ring,pl:L->K)
     (Q:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) <=>
        !a h p rho rho'.
          artinian_local_algebra (l,k,pl) (a,h,p) /\
          deformation_lift G n k rb a p rho /\
          deformation_lift G n k rb a p rho' /\
          strictly_equivalent_lifts G n a p rho rho' /\ Q (a,h,p) rho
          ==> Q (a,h,p) rho'`;;

let lift_condition_pushforward = new_definition
 `lift_condition_pushforward (G:H group) n (k:K ring) rb (l:L ring,pl:L->K)
     (Q:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
     (Q':B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool) <=>
        !a h p b h' p' f rho.
          artinian_local_algebra (l,k,pl) (a,h,p) /\
          artinian_local_algebra (l,k,pl) (b,h',p') /\
          ring_homomorphism(a,b) f /\
          (!x. x IN ring_carrier l ==> f(h x) = h' x) /\
          deformation_lift G n k rb a p rho /\ Q (a,h,p) rho
          ==> Q' (b,h',p') (pushforward_lift n a b f rho)`;;

let lift_condition_joint = new_definition
 `lift_condition_joint (G:H group) n (k:K ring) rb (l:L ring,pl:L->K)
     (Q:D ring#(L->D)#(D->K)->(H->(num->D)->num->D)->bool)
     (Q1:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
     (Q2:B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool) <=>
        !d hd pd a ha pa b hb pb f g rho.
          artinian_local_algebra (l,k,pl) (d,hd,pd) /\
          artinian_local_algebra (l,k,pl) (a,ha,pa) /\
          artinian_local_algebra (l,k,pl) (b,hb,pb) /\
          ring_homomorphism(d,a) f /\ ring_homomorphism(d,b) g /\
          (!x. x IN ring_carrier l ==> f(hd x) = ha x /\ g(hd x) = hb x) /\
          (!x y. x IN ring_carrier d /\ y IN ring_carrier d /\
                 f x = f y /\ g x = g y ==> x = y) /\
          deformation_lift G n k rb d pd rho /\
          Q1 (a,ha,pa) (pushforward_lift n d a f rho) /\
          Q2 (b,hb,pb) (pushforward_lift n d b g rho)
          ==> Q (d,hd,pd) rho`;;

let lift_condition_residue_field = new_definition
 `lift_condition_residue_field (G:H group) n (k:K ring) rb (l:L ring,pl:L->K)
     (Q:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) <=>
        !a h p rho.
          artinian_local_algebra (l,k,pl) (a,h,p) /\
          (!x y. x IN ring_carrier a /\ y IN ring_carrier a /\ p x = p y
                 ==> x = y) /\
          deformation_lift G n k rb a p rho
          ==> Q (a,h,p) rho`;;

let DEFORMATIONS_COND_SUBSET = prove
 (`!(G:H group) n (k:K ring) rb (a:A ring) (h:L->A) p Q.
        deformations_cond G n k rb (a,h,p) Q SUBSET deformations G n k rb a p`,
  REWRITE_TAC[deformations_cond; deformations; SUBSET; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let IN_DEFORMATIONS_COND = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) (a:A ring) h p Q rho.
        lift_condition_strict G n k rb (l,pl) Q /\
        artinian_local_algebra (l,k,pl) (a,h,p) /\
        deformation_lift G n k rb a p rho
        ==> (deformation_class G n k rb a p rho IN
             deformations_cond G n k rb (a,h,p) Q <=>
             Q (a,h,p) rho)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[deformations_cond; IN_ELIM_THM] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `rho':H->(num->A)->num->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o
      GEN_REWRITE_RULE I [lift_condition_strict]) THEN
    EXISTS_TAC `rho':H->(num->A)->num->A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                   `a:A ring`; `p:A->K`; `rho':H->(num->A)->num->A`;
                   `rho:H->(num->A)->num->A`] DEFORMATION_CLASS_EQ) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN EXISTS_TAC `rho:H->(num->A)->num->A` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Kernels of lifts. The kernel of a lift, lift_kernel, is the subgroup of G *)
(* acting trivially on a^n (LIFT_KERNEL_SUBGROUP). It is the same for        *)
(* strictly equivalent lifts (LIFT_KERNEL_STRICTLY_EQUIVALENT) and can only  *)
(* grow under pushforward (LIFT_KERNEL_PUSHFORWARD), also when followed by   *)
(* conjugation by a module automorphism (LIFT_KERNEL_CONJUGATE_PUSHFORWARD); *)
(* along a jointly injective pair d -> a, d -> b the intersection of the     *)
(* kernels of the two pushforwards is inside the kernel (LIFT_KERNEL_JOINT), *)
(* and over a copy of k the kernel contains that of rb                       *)
(* (LIFT_KERNEL_RESIDUE_FIELD). A lift whose kernel contains the kernel of   *)
(* an epimorphism pr factors through pr, and the kernel of the factor is the *)
(* image of the kernel (DEFORMATION_LIFT_FACTOR_KERNEL).                     *)
(*                                                                           *)
(* The kernel of the tangent lift of a crossed homomorphism c consists of    *)
(* the elements g of the kernel of rb with c(g) = 0                          *)
(* (LIFT_KERNEL_TANGENT_LIFT).                                               *)
(* ------------------------------------------------------------------------- *)

let lift_kernel = new_definition
 `lift_kernel (G:H group) n (a:A ring) (rho:H->(num->A)->num->A) =
        {g | g IN group_carrier G /\
             !x. x IN group_carrier(FST(free_module a {i:num | i < n}))
                 ==> rho g x = x}`;;

let LIFT_KERNEL_SUBGROUP = prove
 (`!(G:H group) n (a:A ring) rho.
        group_module a G (free_module a {i:num | i < n}) rho
        ==> lift_kernel G n a rho subgroup_of G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[lift_kernel; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_INV] THEN
  X_GEN_TAC `g:H` THEN STRIP_TAC THEN X_GEN_TAC `x:num->A` THEN
  DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `(rho:H->(num->A)->num->A) (group_inv G g) (rho g x)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) th o lhand o snd)) o
    check (fun th -> length(fst(strip_forall(concl th))) = 3 &&
                     is_imp(snd(strip_forall(concl th))) &&
                     is_eq(rand(snd(strip_forall(concl th)))))) THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_LINV] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let LIFT_KERNEL_STRICTLY_EQUIVALENT = prove
 (`!(G:H group) n (a:A ring) (p:A->K) rho rho'.
        group_module a G (free_module a {i:num | i < n}) rho /\
        group_module a G (free_module a {i | i < n}) rho' /\
        strictly_equivalent_lifts G n a p rho rho'
        ==> lift_kernel G n a rho' = lift_kernel G n a rho`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[strictly_equivalent_lifts; lift_kernel; EXTENSION;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION)
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION)
     (X_CHOOSE_THEN `f:(num->A)->num->A` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < n}`;
                 `free_module (a:A ring) {i:num | i < n}`;
                 `f:(num->A)->num->A`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':(num->A)->num->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> aconv (concl th)
      `module_isomorphism (a:A ring)
         (free_module a {i:num | i < n},free_module a {i | i < n})
         (f:(num->A)->num->A)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> aconv (concl th)
      `module_isomorphism (a:A ring)
         (free_module a {i:num | i < n},free_module a {i | i < n})
         (f':(num->A)->num->A)`)) THEN
  X_GEN_TAC `g:H` THEN ASM_CASES_TAC `(g:H) IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(f:(num->A)->num->A)((rho:H->(num->A)->num->A) g x) = f x`
    MP_TAC THENL
     [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN(MP_TAC o AP_TERM `f':(num->A)->num->A`) THEN
      ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `(x:num->A) = (f:(num->A)->num->A)((f':(num->A)->num->A) x)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(f':(num->A)->num->A) x IN
      group_carrier(FST(free_module (a:A ring) {i:num | i < n}))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
      (ASSUME `(g:H) IN group_carrier G`)
      (ASSUME `(f':(num->A)->num->A) x IN
               group_carrier(FST(free_module (a:A ring) {i:num | i < n}))`)))])
      o check (fun th -> length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> t = `f:(num->A)->num->A`)) (concl th))) THEN
    ASM_SIMP_TAC[]]);;

let LIFT_KERNEL_PUSHFORWARD = prove
 (`!(G:H group) n (a:A ring) (b:B ring) f rho.
        ring_homomorphism(a,b) f /\
        (!g. g IN group_carrier G
             ==> module_homomorphism a
                   (free_module a {i:num | i < n},free_module a {i | i < n})
                   (rho g))
        ==> lift_kernel G n a rho SUBSET
            lift_kernel G n b (pushforward_lift n a b f rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[lift_kernel; SUBSET; IN_ELIM_THM; pushforward_lift] THEN
  X_GEN_TAC `g:H` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `pushforward_map n (a:A ring) (b:B ring) f
      ((rho:H->(num->A)->num->A) g) =
    pushforward_map n a b f (\v. v)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PUSHFORWARD_MAP_EQ THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`;
                 `\v:num->A. v`] PUSHFORWARD_MAP) THEN
  ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_ID] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`b:B ring`; `{i:num | i < n}`;
                 `free_module (b:B ring) {i:num | i < n}`;
                 `pushforward_map n (a:A ring) (b:B ring) f (\v. v)`;
                 `\v:num->B. v`] MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_ID; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`n:num`; `a:A ring`; `b:B ring`; `f:A->B`]
    RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[]);;

let LIFT_KERNEL_JOINT = prove
 (`!(G:H group) n (d:D ring) (a:A ring) (b:B ring) f g rho.
        ring_homomorphism(d,a) f /\ ring_homomorphism(d,b) g /\
        (!x y. x IN ring_carrier d /\ y IN ring_carrier d /\
               f x = f y /\ g x = g y ==> x = y) /\
        (!h. h IN group_carrier G
             ==> module_homomorphism d
                   (free_module d {i:num | i < n},free_module d {i | i < n})
                   (rho h))
        ==> lift_kernel G n a (pushforward_lift n d a f rho) INTER
            lift_kernel G n b (pushforward_lift n d b g rho) SUBSET
            lift_kernel G n d rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[lift_kernel; SUBSET; IN_INTER; IN_ELIM_THM; pushforward_lift] THEN
  X_GEN_TAC `x:H` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num->D` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(rho:H->(num->D)->num->D) x v IN
    group_carrier(FST(free_module (d:D ring) {i:num | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN group_carrier(FST(free_module (d:D ring) {i:num | i < n}))
        ==> residue_vector n (f:D->A) w IN
            group_carrier(FST(free_module (a:A ring) {i | i < n})) /\
            residue_vector n (g:D->B) w IN
            group_carrier(FST(free_module (b:B ring) {i | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`n:num`; `d:D ring`; `a:A ring`; `f:D->A`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM);
      MP_TAC(ISPECL [`n:num`; `d:D ring`; `b:B ring`; `g:D->B`]
        RESIDUE_VECTOR_RING_HOMOMORPHISM)] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `d:D ring`; `a:A ring`; `f:D->A`;
                 `(rho:H->(num->D)->num->D) x`] PUSHFORWARD_MAP) THEN
  MP_TAC(ISPECL [`n:num`; `d:D ring`; `b:B ring`; `g:D->B`;
                 `(rho:H->(num->D)->num->D) x`] PUSHFORWARD_MAP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `v:num->D` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `v:num->D` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "residue_vector")) (concl th)))) THEN
  UNDISCH_TAC
   `(rho:H->(num->D)->num->D) x v IN
    group_carrier(FST(free_module (d:D ring) {i:num | i < n}))` THEN
  UNDISCH_TAC
   `(v:num->D) IN
    group_carrier(FST(free_module (d:D ring) {i:num | i < n}))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; residue_vector;
              EXTENSIONAL; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i:num < n` THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> t = `g:D->B`)) (concl th))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term (fun t -> t = `f:D->A`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term (fun t -> t = `g:D->B`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let LIFT_KERNEL_RESIDUE_FIELD = prove
 (`!(G:H group) n (k:K ring) rb (a:A ring) p rho.
        ring_homomorphism(a,k) p /\
        (!x y. x IN ring_carrier a /\ y IN ring_carrier a /\ p x = p y
               ==> x = y) /\
        deformation_lift G n k rb a p rho
        ==> lift_kernel G n k rb SUBSET lift_kernel G n a rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[deformation_lift; group_module] THEN
  STRIP_TAC THEN
  REWRITE_TAC[lift_kernel; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:H` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(rho:H->(num->A)->num->A) x v IN
    group_carrier(FST(free_module (a:A ring) {i:num | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_vector n (p:A->K) v IN
    group_carrier(FST(free_module (k:K ring) {i:num | i < n}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `a:A ring`; `k:K ring`; `p:A->K`]
      RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `residue_vector n (p:A->K) ((rho:H->(num->A)->num->A) x v) =
    residue_vector n p v`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(rho:H->(num->A)->num->A) x v IN
    group_carrier(FST(free_module (a:A ring) {i:num | i < n}))` THEN
  UNDISCH_TAC
   `(v:num->A) IN
    group_carrier(FST(free_module (a:A ring) {i:num | i < n}))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; residue_vector;
              EXTENSIONAL; FUN_EQ_THM; RESTRICTION; o_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `i:num < n` THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> t = `p:A->K`)) (concl th))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[]; ASM_SMT_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && is_eq(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Kernel conditions. For a family kers of subsets of G closed under finite  *)
(* intersections and upward closed among subgroups (kernel_filter), the      *)
(* property that the kernel of a lift lies in kers (kernel_condition)        *)
(* satisfies the closure axioms, the residue field axiom when ker rb is in   *)
(* kers (KERNEL_CONDITION_STRICT, KERNEL_CONDITION_PUSHFORWARD,              *)
(* KERNEL_CONDITION_JOINT, KERNEL_CONDITION_RESIDUE_FIELD). For the open     *)
(* subgroups of a topological group this is the condition of continuity      *)
(* (OPEN_IN_DISCRETE_GROUP_MODULE_FREE_KERNEL: continuous lifts have open    *)
(* kernels); for all subgroups (KERNEL_FILTER_SUBGROUPS) it is no            *)
(* condition, D_Q = D (DEFORMATIONS_COND_SUBGROUP_KERNELS).                  *)
(*                                                                           *)
(* Two families can be intersected (KERNEL_FILTER_INTER), and the subgroups  *)
(* containing a fixed set h form a family (KERNEL_FILTER_SUPERGROUPS); for   *)
(* an inertia subgroup h this is the condition "unramified at v".            *)
(* ------------------------------------------------------------------------- *)

let kernel_filter = new_definition
 `kernel_filter (G:H group) (kers:(H->bool)->bool) <=>
        (!s t. s IN kers /\ t IN kers ==> s INTER t IN kers) /\
        (!s t. s IN kers /\ s SUBSET t /\ t subgroup_of G ==> t IN kers)`;;

let kernel_condition = new_definition
 `kernel_condition (G:H group) n (kers:(H->bool)->bool)
                   (a:A ring,h:L->A,p:A->K) (rho:H->(num->A)->num->A) <=>
        lift_kernel G n a rho IN kers`;;

let KERNEL_CONDITION_STRICT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) kers.
        lift_condition_strict G n k rb (l,pl)
          (kernel_condition G n kers:
             A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_strict; kernel_condition] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `a:A ring`; `p:A->K`;
                 `rho:H->(num->A)->num->A`; `rho':H->(num->A)->num->A`]
    LIFT_KERNEL_STRICTLY_EQUIVALENT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[deformation_lift]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let KERNEL_CONDITION_PUSHFORWARD = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) kers.
        group_module k G (free_module k {i:num | i < n}) rb /\
        kernel_filter G kers
        ==> lift_condition_pushforward G n k rb (l,pl)
              (kernel_condition G n kers:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
              (kernel_condition G n kers:
                 B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool)`,
  REWRITE_TAC[lift_condition_pushforward; kernel_condition;
              kernel_filter] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "subgroup_of")) (concl th))) THEN
  EXISTS_TAC `lift_kernel (G:H group) n (a:A ring)
                (rho:H->(num->A)->num->A)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `a:A ring`; `h:L->A`;
                 `p:A->K`; `b:B ring`; `h':L->B`; `p':B->K`; `f:A->B`]
    ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISM_RESIDUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL ([`l:L ring`; `k:K ring`; `pl:L->K`] @ t)
                 ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
               ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [[`a:A ring`; `h:L->A`; `p:A->K`]; [`b:B ring`; `h':L->B`; `p':B->K`]] THEN
  SUBGOAL_THEN
   `deformation_lift (G:H group) n (k:K ring) rb (b:B ring) (p':B->K)
      (pushforward_lift n (a:A ring) b f (rho:H->(num->A)->num->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DEFORMATION_LIFT_PUSHFORWARD THEN
    EXISTS_TAC `p:A->K` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_KERNEL_PUSHFORWARD THEN
    ASM_SMT_TAC[deformation_lift; group_module];
    MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN
    ASM_SMT_TAC[deformation_lift]]);;

let KERNEL_CONDITION_JOINT = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) kers.
        kernel_filter G kers
        ==> lift_condition_joint G n k rb (l,pl)
              (kernel_condition G n kers:
                 D ring#(L->D)#(D->K)->(H->(num->D)->num->D)->bool)
              (kernel_condition G n kers:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)
              (kernel_condition G n kers:
                 B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool)`,
  REWRITE_TAC[lift_condition_joint; kernel_condition; kernel_filter] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "subgroup_of")) (concl th))) THEN
  EXISTS_TAC
   `lift_kernel (G:H group) n (a:A ring)
      (pushforward_lift n (d:D ring) a f (rho:H->(num->D)->num->D)) INTER
    lift_kernel G n (b:B ring) (pushforward_lift n d b g rho)` THEN
  ASM_SIMP_TAC[] THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL ([`l:L ring`; `k:K ring`; `pl:L->K`] @ t)
                 ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
               ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [[`d:D ring`; `hd:L->D`; `pd:D->K`]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_KERNEL_JOINT THEN
    ASM_SMT_TAC[deformation_lift; group_module];
    MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN
    ASM_SMT_TAC[deformation_lift]]);;

let KERNEL_CONDITION_RESIDUE_FIELD = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K) kers.
        kernel_filter G kers /\ lift_kernel G n k rb IN kers
        ==> lift_condition_residue_field G n k rb (l,pl)
              (kernel_condition G n kers:
                 A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool)`,
  REWRITE_TAC[lift_condition_residue_field; kernel_condition;
              kernel_filter] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    length(fst(strip_forall(concl th))) = 2 &&
    can (find_term (fun t -> is_const t &&
      fst(dest_const t) = "subgroup_of")) (concl th))) THEN
  EXISTS_TAC `lift_kernel (G:H group) n (k:K ring) rb` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ARTINIAN_LOCAL_ALGEBRA_HOMOMORPHISMS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_KERNEL_RESIDUE_FIELD THEN EXISTS_TAC `p:A->K` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN
    ASM_SMT_TAC[deformation_lift]]);;

(* ------------------------------------------------------------------------- *)
(* Conjunctions of conditions. The conjunction of two conditions satisfies   *)
(* each axiom that both satisfy (LIFT_CONDITION_STRICT_CONJ,                 *)
(* LIFT_CONDITION_PUSHFORWARD_CONJ, LIFT_CONDITION_JOINT_CONJ,               *)
(* LIFT_CONDITION_RESIDUE_FIELD_CONJ), so conditions such as continuity, a   *)
(* fixed determinant and local conditions combine into one deformation       *)
(* condition (compare Gouvea, Lemma 6.7, p. 310, for global deformation      *)
(* problems). With a fourth conjunct, as for twtower's three-conjunct        *)
(* conditions C(S,U), the same holds (LIFT_CONDITION_PUSHFORWARD_CONJ4,      *)
(* LIFT_CONDITION_STRICT_CONJ4, LIFT_CONDITION_JOINT_CONJ4,                  *)
(* LIFT_CONDITION_RESIDUE_FIELD_CONJ4).                                      *)
(* ------------------------------------------------------------------------- *)

let LIFT_CONDITION_STRICT_CONJ = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K)
    (Q1:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) Q2.
        lift_condition_strict G n k rb (l,pl) Q1 /\
        lift_condition_strict G n k rb (l,pl) Q2
        ==> lift_condition_strict G n k rb (l,pl)
              (\x rho. Q1 x rho /\ Q2 x rho)`,
  REWRITE_TAC[lift_condition_strict] THEN MESON_TAC[]);;

let LIFT_CONDITION_PUSHFORWARD_CONJ = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K)
    (Q1:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) Q2
    (Q1':B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool) Q2'.
        lift_condition_pushforward G n k rb (l,pl) Q1 Q1' /\
        lift_condition_pushforward G n k rb (l,pl) Q2 Q2'
        ==> lift_condition_pushforward G n k rb (l,pl)
              (\x rho. Q1 x rho /\ Q2 x rho) (\x rho. Q1' x rho /\ Q2' x rho)`,
  REWRITE_TAC[lift_condition_pushforward] THEN MESON_TAC[]);;

let LIFT_CONDITION_JOINT_CONJ = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K)
    (Q1:D ring#(L->D)#(D->K)->(H->(num->D)->num->D)->bool) Q2
    (Q1':A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) Q2'
    (Q1'':B ring#(L->B)#(B->K)->(H->(num->B)->num->B)->bool) Q2''.
        lift_condition_joint G n k rb (l,pl) Q1 Q1' Q1'' /\
        lift_condition_joint G n k rb (l,pl) Q2 Q2' Q2''
        ==> lift_condition_joint G n k rb (l,pl)
              (\x rho. Q1 x rho /\ Q2 x rho) (\x rho. Q1' x rho /\ Q2' x rho)
              (\x rho. Q1'' x rho /\ Q2'' x rho)`,
  REWRITE_TAC[lift_condition_joint] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`a:A ring`; `ha:L->A`; `pa:A->K`; `b:B ring`; `hb:L->B`; `pb:B->K`;
    `f:D->A`; `g:D->B`] THEN
  ASM_REWRITE_TAC[]);;

let LIFT_CONDITION_RESIDUE_FIELD_CONJ = prove
 (`!(G:H group) n (k:K ring) rb l (pl:L->K)
    (Q1:A ring#(L->A)#(A->K)->(H->(num->A)->num->A)->bool) Q2.
        lift_condition_residue_field G n k rb (l,pl) Q1 /\
        lift_condition_residue_field G n k rb (l,pl) Q2
        ==> lift_condition_residue_field G n k rb (l,pl)
              (\x rho. Q1 x rho /\ Q2 x rho)`,
  REWRITE_TAC[lift_condition_residue_field] THEN SMT_TAC[]);;
