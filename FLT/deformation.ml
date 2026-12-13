(* ========================================================================= *)
(* Deformations of a residual representation (deformation theory             *)
(* foundations). G is an abstract group, and rho-bar is a G-module structure *)
(* rb on the standard module free_module k {i | i < n} over the residue      *)
(* field k. A lift of rho-bar to an object (a,h,p) of C_Lambda               *)
(* (artinlocal.ml) is a G-module structure rho on free_module a {i | i < n}  *)
(* whose reduction by p, coordinate by coordinate (residue_vector), is       *)
(* rho-bar (deformation_lift). Two lifts are strictly equivalent when an     *)
(* a-linear automorphism that reduces to the identity carries one to the     *)
(* other (strictly_equivalent_lifts), and D(a) is the set of classes         *)
(* (deformations), functorial in a (DEFORMATIONS_PUSHFORWARD). The type of   *)
(* D(a) is fixed by that of a. The main results are the tangent space        *)
(* theorem D(k[eps]) = H^1(G,ad rho-bar) (DEFORMATIONS_DUAL_NUMBERS), the    *)
(* obstruction class of a small extension (OBSTRUCTION_COCYCLE,              *)
(* OBSTRUCTION_COCYCLE_CHANGE, OBSTRUCTION_CLASS), the action of H^1(G,ad    *)
(* rho-bar) on the lifts along a small extension, which is free and          *)
(* transitive on classes when the G-endomorphisms of the lifts are scalars   *)
(* (DEFORMATION_LIFTS_TWIST_CLASSES, DEFORMATION_LIFTS_TORSOR), and          *)
(* Schlessinger's conditions (H1)-(H4) for D                                 *)
(* (DEFORMATION_LIFTS_FIBRE_PRODUCT,                                         *)
(* DEFORMATION_LIFTS_DUAL_NUMBERS_FIBRE_PRODUCT,                             *)
(* DEFORMATIONS_DUAL_NUMBERS_FINITE,                                         *)
(* DEFORMATION_LIFTS_FIBRE_PRODUCT_SCALAR_UNIQUE), also in set-level form    *)
(* for the map D(f) on deformation sets (deformations_map,                   *)
(* DEFORMATIONS_FIBRE_PRODUCT_ONTO, DEFORMATIONS_FIBRE_PRODUCT_INJECTIVE,    *)
(* DEFORMATIONS_DUAL_NUMBERS_FIBRE_PRODUCT). Sources: Schlessinger,          *)
(* "Functors of Artin rings", Trans. AMS 130 (1968), for C_Lambda, small     *)
(* extensions and (H1)-(H4); Mazur's chapter in Cornell-Silverman-Stevens    *)
(* (ch. VIII); Gouvea, "Deformations of Galois representations", in          *)
(* Conrad-Rubin (eds.), Arithmetic Algebraic Geometry, IAS/Park City 9       *)
(* (2001), pp. 233-406; Darmon-Diamond-Taylor section 2; the Stacks project, *)
(* chapter "Formal Deformation Theory"; and Conrad's 2009-10 Stanford        *)
(* seminar.                                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 111 theorems of this file are kept. *)

needs "FLT/artinlocal.ml";;
needs "Library/group_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Lifts and strict equivalence, as in Gouvea's Definitions 2.1 and 2.2 (p.  *)
(* 256) in the module form of his Problem 2.10. Strict equivalence is an     *)
(* equivalence relation on lifts (STRICTLY_EQUIVALENT_LIFTS_REFL,            *)
(* STRICTLY_EQUIVALENT_LIFTS_SYM, STRICTLY_EQUIVALENT_LIFTS_TRANS), so the   *)
(* members of deformations G n k rb a p, the classes deformation_class G n k *)
(* rb a p rho of lifts rho, are disjoint, and two lifts have the same class  *)
(* iff they are strictly equivalent (DEFORMATION_CLASS_EQ); a member of a    *)
(* class determines it (DEFORMATIONS_MEMBER_CLASS). Both notions depend only *)
(* on how G acts on vectors (DEFORMATION_LIFT_EQ,                            *)
(* STRICTLY_EQUIVALENT_LIFTS_AGREE).                                         *)
(* ------------------------------------------------------------------------- *)

let residue_vector = new_definition
 `residue_vector n (p:A->K) (v:num->A) = RESTRICTION {i | i < n} (p o v)`;;

let deformation_lift = new_definition
 `deformation_lift (G:H group) n (k:K ring) (rb:H->(num->K)->num->K)
                   (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) <=>
        group_module a G (free_module a {i | i < n}) rho /\
        !g v. g IN group_carrier G /\
              v IN group_carrier(FST(free_module a {i | i < n}))
              ==> residue_vector n p (rho g v) =
                  rb g (residue_vector n p v)`;;

let strictly_equivalent_lifts = new_definition
 `strictly_equivalent_lifts (G:H group) n (a:A ring) (p:A->K)
                            (rho:H->(num->A)->num->A) rho' <=>
        ?f. module_isomorphism a (free_module a {i | i < n},
                                  free_module a {i | i < n}) f /\
            (!v. v IN group_carrier(FST(free_module a {i | i < n}))
                 ==> residue_vector n p (f v) = residue_vector n p v) /\
            (!g v. g IN group_carrier G /\
                   v IN group_carrier(FST(free_module a {i | i < n}))
                   ==> f(rho g v) = rho' g (f v))`;;

let deformation_class = new_definition
 `deformation_class (G:H group) n (k:K ring) rb (a:A ring) (p:A->K)
                    (rho:H->(num->A)->num->A) =
        {rho' | deformation_lift G n k rb a p rho' /\
                strictly_equivalent_lifts G n a p rho rho'}`;;

let deformations = new_definition
 `deformations (G:H group) n (k:K ring) rb (a:A ring) (p:A->K) =
        {deformation_class G n k rb a p rho |
         rho | deformation_lift G n k rb a p rho}`;;

let STRICTLY_EQUIVALENT_LIFTS_REFL = prove
 (`!G n (k:K ring) rb (a:A ring) (p:A->K) (rho:H->(num->A)->num->A).
        deformation_lift G n k rb a p rho
        ==> strictly_equivalent_lifts G n a p rho rho`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[strictly_equivalent_lifts] THEN
  EXISTS_TAC `\v:num->A. v` THEN REWRITE_TAC[MODULE_ISOMORPHISM_ID]);;

let STRICTLY_EQUIVALENT_LIFTS_SYM = prove
 (`!G n (k:K ring) rb (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho'.
        deformation_lift G n k rb a p rho /\
        strictly_equivalent_lifts G n a p rho rho'
        ==> strictly_equivalent_lifts G n a p rho' rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[strictly_equivalent_lifts] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `f:(num->A)->num->A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`a:A ring`; `free_module (a:A ring) {i:num | i < n}`;
                 `free_module (a:A ring) {i:num | i < n}`;
                 `f:(num->A)->num->A`]
    MODULE_ISOMORPHISM_INVERSE_EXISTS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':(num->A)->num->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f':(num->A)->num->A` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    CONJUNCT1 o REWRITE_RULE[deformation_lift]) THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (a:A ring) {i:num | i < n}))
        ==> (f':(num->A)->num->A) v IN
            group_carrier(FST(free_module a {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; module_isomorphism;
                  PAIR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:num->A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f':(num->A)->num->A) v` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "residue_vector"
                               with Failure _ -> false)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`g:H`; `v:num->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:H`; `(f':(num->A)->num->A) v`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `rho':H->(num->A)->num->A`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[]]);;

let STRICTLY_EQUIVALENT_LIFTS_TRANS = prove
 (`!G n (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho' rho''.
        strictly_equivalent_lifts G n a p rho rho' /\
        strictly_equivalent_lifts G n a p rho' rho''
        ==> strictly_equivalent_lifts G n a p rho rho''`,
  REPEAT GEN_TAC THEN REWRITE_TAC[strictly_equivalent_lifts] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `f:(num->A)->num->A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `f':(num->A)->num->A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(f':(num->A)->num->A) o (f:(num->A)->num->A)` THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (a:A ring) {i:num | i < n}))
        ==> (f:(num->A)->num->A) v IN
            group_carrier(FST(free_module a {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; module_isomorphism;
                  PAIR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC MODULE_ISOMORPHISM_COMPOSE THEN
  EXISTS_TAC `free_module (a:A ring) {i:num | i < n}` THEN
  ASM_REWRITE_TAC[]);;

let DEFORMATION_LIFT_EQ = prove
 (`!G n (k:K ring) rb (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho'.
        deformation_lift G n k rb a p rho /\
        (!g v. g IN group_carrier G /\
               v IN group_carrier(FST(free_module a {i | i < n}))
               ==> rho' g v = rho g v)
        ==> deformation_lift G n k rb a p rho'`,
  REWRITE_TAC[deformation_lift; group_module; group_action] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ID; GROUP_MUL] THEN
  X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
  EXISTS_TAC `(rho:H->(num->A)->num->A) g` THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE]);;

let STRICTLY_EQUIVALENT_LIFTS_AGREE = prove
 (`!G n (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho'.
        (!g v. g IN group_carrier G /\
               v IN group_carrier(FST(free_module a {i | i < n}))
               ==> rho g v = rho' g v)
        ==> strictly_equivalent_lifts G n a p rho rho'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[strictly_equivalent_lifts] THEN
  EXISTS_TAC `\v:num->A. v` THEN ASM_SIMP_TAC[MODULE_ISOMORPHISM_ID]);;

let DEFORMATION_CLASS_EQ = prove
 (`!G n (k:K ring) rb (a:A ring) (p:A->K) (rho:H->(num->A)->num->A) rho'.
        deformation_lift G n k rb a p rho /\
        deformation_lift G n k rb a p rho'
        ==> (deformation_class G n k rb a p rho =
             deformation_class G n k rb a p rho' <=>
             strictly_equivalent_lifts G n a p rho rho')`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[deformation_class; EXTENSION; IN_ELIM_THM] THEN
  ASM_MESON_TAC[STRICTLY_EQUIVALENT_LIFTS_REFL; STRICTLY_EQUIVALENT_LIFTS_SYM;
                STRICTLY_EQUIVALENT_LIFTS_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Change of coefficients. For a ring homomorphism f from a to b,            *)
(* residue_vector n f applies f coordinate by coordinate, an a-linear map    *)
(* from free_module a {i | i < n} to free_module b {i | i < n} preserving    *)
(* the standard basis (RESIDUE_VECTOR_RING_HOMOMORPHISM). An a-linear        *)
(* endomorphism u extends to the b-linear endomorphism pushforward_map n a b *)
(* f u with the images of the basis under u, compatibly with f               *)
(* (PUSHFORWARD_MAP, PUSHFORWARD_MAP_EQ). Doing this to each rho(g) gives    *)
(* the pushforward pushforward_lift n a b f rho of a lift: when pb o f = pa  *)
(* it is again a lift (DEFORMATION_LIFT_PUSHFORWARD), it respects strict     *)
(* equivalence (STRICTLY_EQUIVALENT_LIFTS_PUSHFORWARD), and it is functorial *)
(* (PUSHFORWARD_LIFT_ID, PUSHFORWARD_LIFT_COMPOSE). So a morphism of         *)
(* C_Lambda induces a map of deformations, class by class                    *)
(* (DEFORMATIONS_PUSHFORWARD), which is Gouvea's Lemma 2.2.                  *)
(* ------------------------------------------------------------------------- *)

let pushforward_map = new_definition
 `pushforward_map n (a:A ring) (b:B ring) (f:A->B) (u:(num->A)->num->A) =
        \w. group_sum (FST(free_module b {i | i < n})) {i | i < n}
              (\j. SND(free_module b {i | i < n}) (w j)
                     (residue_vector n f
                        (u(free_module_basis a {i | i < n} j))))`;;

let pushforward_lift = new_definition
 `pushforward_lift n (a:A ring) (b:B ring) (f:A->B)
                   (rho:H->(num->A)->num->A) =
        \g. pushforward_map n a b f (rho g)`;;

let RESIDUE_VECTOR_RING_HOMOMORPHISM = prove
 (`!n (a:A ring) (b:B ring) f.
        ring_homomorphism(a,b) f
        ==> module_homomorphism a
              (free_module a {i | i < n},
               (FST(free_module b {i | i < n}),
                \c. SND(free_module b {i | i < n}) (f c)))
              (residue_vector n f) /\
            !j. j < n
                ==> residue_vector n f (free_module_basis a {i | i < n} j) =
                    free_module_basis b {i | i < n} j`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN
     `residue_vector n (f:A->B) = \x. RESTRICTION {i:num | i < n} (\i. f(x i))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; residue_vector; o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_REDUCE THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    REWRITE_TAC[residue_vector; free_module_basis; FUN_EQ_THM; RESTRICTION;
                o_THM; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let PUSHFORWARD_MAP_EQ = prove
 (`!n (a:A ring) (b:B ring) f u u'.
        (!j. j < n
             ==> u(free_module_basis a {i | i < n} j) =
                 u'(free_module_basis a {i | i < n} j))
        ==> pushforward_map n a b f u = pushforward_map n a b f u'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[pushforward_map] THEN
  ABS_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let PUSHFORWARD_MAP = prove
 (`!n (a:A ring) (b:B ring) f u.
        ring_homomorphism(a,b) f /\
        module_homomorphism a
          (free_module a {i | i < n},free_module a {i | i < n}) u
        ==> module_homomorphism b
              (free_module b {i | i < n},free_module b {i | i < n})
              (pushforward_map n a b f u) /\
            (!j. j < n
                 ==> pushforward_map n a b f u
                       (free_module_basis b {i | i < n} j) =
                     residue_vector n f
                       (u(free_module_basis a {i | i < n} j))) /\
            (!v. v IN group_carrier(FST(free_module a {i | i < n}))
                 ==> pushforward_map n a b f u (residue_vector n f v) =
                     residue_vector n f (u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o
    MATCH_MP RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> residue_vector n (f:A->B)
              ((u:(num->A)->num->A)
                 (free_module_basis a {i:num | i < n} j)) IN
            group_carrier(FST(free_module b {i | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FST] o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> can (find_term ((=) `residue_vector n (f:A->B)`))
                           (concl th))) THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
      check (fun th -> can (find_term ((=) `u:(num->A)->num->A`))
                           (concl th))) THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR]
   (ISPECL [`b:B ring`; `{i:num | i < n}`; `FST(free_module (b:B ring)
                                                  {i:num | i < n})`;
            `SND(free_module (b:B ring) {i:num | i < n})`;
            `\j. residue_vector n (f:A->B)
                   ((u:(num->A)->num->A)
                      (free_module_basis a {i:num | i < n} j))`]
    MODULE_HOMOMORPHISM_FREE_MODULE)) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; IN_ELIM_THM; GSYM pushforward_map;
               ETA_AX] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[pushforward_map] THEN
    MP_TAC(REWRITE_RULE[PAIR]
     (ISPECL [`b:B ring`; `{i:num | i < n}`;
              `FST(free_module (b:B ring) {i:num | i < n})`;
              `SND(free_module (b:B ring) {i:num | i < n})`;
              `\j. residue_vector n (f:A->B)
                     ((u:(num->A)->num->A)
                        (free_module_basis a {i:num | i < n} j))`;
              `j:num`] GROUP_SUM_FREE_MODULE_BASIS)) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; IN_ELIM_THM];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `{i:num | i < n}`;
    `(FST(free_module (b:B ring) {i:num | i < n}),
      \c. SND(free_module (b:B ring) {i:num | i < n}) ((f:A->B) c))`;
    `\v. pushforward_map n (a:A ring) (b:B ring) (f:A->B)
           (u:(num->A)->num->A) (residue_vector n f v)`;
    `\v. residue_vector n (f:A->B) ((u:(num->A)->num->A) v)`]
   MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `FST(free_module (b:B ring) {i:num | i < n})`;
                   `SND(free_module (b:B ring) {i:num | i < n})`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC
     `(FST(free_module (b:B ring) {i:num | i < n}),
       \c. SND(free_module (b:B ring) {i:num | i < n}) ((f:A->B) c))` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `FST(free_module (b:B ring) {i:num | i < n})`;
                   `SND(free_module (b:B ring) {i:num | i < n})`;
                   `FST(free_module (b:B ring) {i:num | i < n})`;
                   `SND(free_module (b:B ring) {i:num | i < n})`;
                   `pushforward_map n (a:A ring) (b:B ring) (f:A->B)
                      (u:(num->A)->num->A)`]
      MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `free_module (a:A ring) {i:num | i < n}` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

let RESIDUE_VECTOR_RESIDUE_VECTOR = prove
 (`!n (p:B->K) (f:A->B) (q:A->K) v.
        (!i. i < n ==> p(f(v i)) = q(v i))
        ==> residue_vector n p (residue_vector n f v) = residue_vector n q v`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[residue_vector; FUN_EQ_THM; RESTRICTION; o_THM; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

let DEFORMATION_LIFT_PUSHFORWARD = prove
 (`!G n (k:K ring) rb (a:A ring) pa (b:B ring) pb f
    (rho:H->(num->A)->num->A).
        ring_homomorphism(a,k) pa /\ ring_homomorphism(b,k) pb /\
        ring_homomorphism(a,b) f /\
        (!x. x IN ring_carrier a ==> pb(f x) = pa x) /\
        group_module k G (free_module k {i | i < n}) rb /\
        deformation_lift G n k rb a pa rho
        ==> deformation_lift G n k rb b pb (pushforward_lift n a b f rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [deformation_lift]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o check
   (fun th -> can (find_term ((=) `rho:H->(num->A)->num->A`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module] o check (fun th ->
      can (find_term ((=) `rho:H->(num->A)->num->A`)) (concl th))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module] o check (fun th ->
      can (find_term ((=) `rb:H->(num->K)->num->K`)) (concl th))) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o
     MATCH_MP RESIDUE_VECTOR_RING_HOMOMORPHISM o
     check (fun th -> concl th = t)))
   [`ring_homomorphism(a:A ring,b:B ring) f`;
    `ring_homomorphism(a:A ring,k:K ring) pa`;
    `ring_homomorphism(b:B ring,k:K ring) pb`] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> module_homomorphism b
              (free_module (b:B ring) {i:num | i < n},
               free_module b {i | i < n})
              (pushforward_map n a b f ((rho:H->(num->A)->num->A) g)) /\
            (!j. j < n
                 ==> pushforward_map n a b (f:A->B) (rho g)
                       (free_module_basis b {i | i < n} j) =
                     residue_vector n f
                       (rho g (free_module_basis a {i | i < n} j))) /\
            (!v. v IN group_carrier(FST(free_module a {i | i < n}))
                 ==> pushforward_map n a b f (rho g) (residue_vector n f v) =
                     residue_vector n f (rho g v))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[PUSHFORWARD_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> free_module_basis (a:A ring) {i:num | i < n} j IN
            group_carrier(FST(free_module a {i | i < n})) /\
            free_module_basis (b:B ring) {i | i < n} j IN
            group_carrier(FST(free_module b {i | i < n}))`
  ASSUME_TAC THENL
   [SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[deformation_lift; group_module; group_action; pushforward_lift;
              MODULE_FREE_MODULE] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_EQ THEN
    EXISTS_TAC `free_module (b:B ring) {i:num | i < n}` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; GROUP_ID; MODULE_HOMOMORPHISM_ID;
                 IN_ELIM_THM; ETA_AX];
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN X_GEN_TAC `h:H` THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_EQ THEN
    EXISTS_TAC `free_module (b:B ring) {i:num | i < n}` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; GROUP_MUL; IN_ELIM_THM; ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
    EXISTS_TAC `free_module (b:B ring) {i:num | i < n}` THEN
    ASM_SIMP_TAC[ETA_AX];
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`;
                   `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE_EQ THEN
    EXISTS_TAC
     `(FST(free_module (k:K ring) {i:num | i < n}),
       \c. SND(free_module (k:K ring) {i:num | i < n}) ((pb:B->K) c))` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC `free_module (b:B ring) {i:num | i < n}` THEN
      ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE_ALT THEN
      EXISTS_TAC
       `(FST(free_module (k:K ring) {i:num | i < n}),
         \c. SND(free_module (k:K ring) {i:num | i < n}) ((pb:B->K) c))` THEN
      ASM_REWRITE_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`b:B ring`; `k:K ring`; `pb:B->K`;
                     `FST(free_module (k:K ring) {i:num | i < n})`;
                     `SND(free_module (k:K ring) {i:num | i < n})`;
                     `FST(free_module (k:K ring) {i:num | i < n})`;
                     `SND(free_module (k:K ring) {i:num | i < n})`;
                     `(rb:H->(num->K)->num->K) g`]
        MODULE_HOMOMORPHISM_RESTRICT_SCALARS) THEN
      ASM_SIMP_TAC[PAIR];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL
       [`n:num`; `pb:B->K`; `f:A->B`; `pa:A->K`;
        `(rho:H->(num->A)->num->A) g
           (free_module_basis a {i:num | i < n} i)`]
       RESIDUE_VECTOR_RESIDUE_VECTOR) THEN
      ANTS_TAC THENL
       [SUBGOAL_THEN
         `(rho:H->(num->A)->num->A) g
            (free_module_basis a {i:num | i < n} i) IN
          group_carrier(FST(free_module a {i | i < n}))`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Vectors over the dual numbers. A vector of free_module k[eps] {i | i < n} *)
(* is a pair of vectors of free_module k {i | i < n}: dual_vector n v w has  *)
(* coordinates (v i,w i) (DUAL_VECTOR_IN_FREE_MODULE), every vector is the   *)
(* dual_vector of its two parts (DUAL_VECTOR_PARTS, DUAL_VECTOR_COMPONENTS,  *)
(* FORALL_DUAL_VECTOR), the parts are unique (DUAL_VECTOR_EQ) and the        *)
(* residue is the first part (RESIDUE_VECTOR_DUAL_VECTOR). Zero is (0,0),    *)
(* and addition and scalars act by (v,w) + (v',w') = (v + v',w + w') and by  *)
(* (a,b)(v,w) = (a v,a w + b v) (DUAL_VECTOR_OPERATIONS). The lift (1 + eps  *)
(* c(g)) rb(g) attached to a cochain c with values in End(V) is tangent_lift *)
(* n k rb c (TANGENT_LIFT_DUAL_VECTOR), and c will be a crossed              *)
(* homomorphism, which vanishes at 1 (CROSSED_HOMOMORPHISM_ID).              *)
(* ------------------------------------------------------------------------- *)

let dual_vector = new_definition
 `dual_vector n (v:num->K) (w:num->K) =
        RESTRICTION {i | i < n} (\i. v i,w i)`;;

let tangent_lift = new_definition
 `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K)
               (c:H->(num->K)->num->K) =
        \g z. dual_vector n (rb g (RESTRICTION {i | i < n} (FST o z)))
                (group_mul (FST(free_module k {i | i < n}))
                   (rb g (RESTRICTION {i | i < n} (SND o z)))
                   (c g (rb g (RESTRICTION {i | i < n} (FST o z)))))`;;

let DUAL_VECTOR_IN_FREE_MODULE = prove
 (`!(k:K ring) n v w.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        w IN group_carrier(FST(free_module k {i | i < n}))
        ==> dual_vector n v w IN
            group_carrier(FST(free_module (dual_numbers_ring k) {i | i < n}))`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; dual_vector;
              DUAL_NUMBERS_RING] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. (v:num->K) i,(w:num->K) i`]
      RESTRICTION_IN_EXTENSIONAL) THEN REWRITE_TAC[IN];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; IN_CROSS];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]]);;

let DUAL_VECTOR_PARTS = prove
 (`!(k:K ring) n z.
        z IN group_carrier(FST(free_module (dual_numbers_ring k) {i | i < n}))
        ==> RESTRICTION {i | i < n} (FST o z) IN
              group_carrier(FST(free_module k {i | i < n})) /\
            RESTRICTION {i | i < n} (SND o z) IN
              group_carrier(FST(free_module k {i | i < n})) /\
            dual_vector n (RESTRICTION {i | i < n} (FST o z))
                          (RESTRICTION {i | i < n} (SND o z)) = z`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; dual_vector;
              DUAL_NUMBERS_RING; IN_CROSS_FST_SND] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`{i:num | i < n}`; `FST o (z:num->K#K)`]
      RESTRICTION_IN_EXTENSIONAL) THEN REWRITE_TAC[IN];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; o_THM];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    MP_TAC(ISPECL [`{i:num | i < n}`; `SND o (z:num->K#K)`]
      RESTRICTION_IN_EXTENSIONAL) THEN REWRITE_TAC[IN];
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; o_THM];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR] THEN
    SUBGOAL_THEN `(z:num->K#K) IN EXTENSIONAL {i:num | i < n}` MP_TAC THENL
     [ASM_REWRITE_TAC[IN];
      REWRITE_TAC[IN_EXTENSIONAL; IN_ELIM_THM] THEN ASM_MESON_TAC[]]]);;

let DUAL_VECTOR_COMPONENTS = prove
 (`!(k:K ring) n v w.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        w IN group_carrier(FST(free_module k {i | i < n}))
        ==> RESTRICTION {i | i < n} (FST o dual_vector n v w) = v /\
            RESTRICTION {i | i < n} (SND o dual_vector n v w) = w`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; dual_vector; EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let DUAL_VECTOR_OPERATIONS = prove
 (`(!(k:K ring) n v w v' w'.
        group_mul (FST(free_module (dual_numbers_ring k) {i | i < n}))
          (dual_vector n v w) (dual_vector n v' w') =
        dual_vector n (group_mul (FST(free_module k {i | i < n})) v v')
                      (group_mul (FST(free_module k {i | i < n})) w w')) /\
   (!(k:K ring) n.
        group_id (FST(free_module (dual_numbers_ring k) {i | i < n})) =
        dual_vector n (group_id (FST(free_module k {i | i < n})))
                      (group_id (FST(free_module k {i | i < n})))) /\
   (!(k:K ring) n v w a b.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        b IN ring_carrier k
        ==> SND(free_module (dual_numbers_ring k) {i | i < n}) (a,b)
               (dual_vector n v w) =
            dual_vector n (SND(free_module k {i | i < n}) a v)
              (group_mul (FST(free_module k {i | i < n}))
                 (SND(free_module k {i | i < n}) a w)
                 (SND(free_module k {i | i < n}) b v)))`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; dual_vector; DUAL_NUMBERS_RING] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ; DUAL_NUMBERS_RING] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[IN_ELIM_THM]);;

let FORALL_DUAL_VECTOR = prove
 (`!(k:K ring) n P.
        (!z. z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                               {i | i < n}))
             ==> P z) <=>
        (!v w. v IN group_carrier(FST(free_module k {i | i < n})) /\
               w IN group_carrier(FST(free_module k {i | i < n}))
               ==> P(dual_vector n v w))`,
  MESON_TAC[DUAL_VECTOR_PARTS; DUAL_VECTOR_IN_FREE_MODULE]);;

let DUAL_VECTOR_EQ = prove
 (`!(k:K ring) n v w v' w'.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        w IN group_carrier(FST(free_module k {i | i < n})) /\
        v' IN group_carrier(FST(free_module k {i | i < n})) /\
        w' IN group_carrier(FST(free_module k {i | i < n}))
        ==> (dual_vector n v w = dual_vector n v' w' <=> v = v' /\ w = w')`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `v:num->K`; `w:num->K`]
    DUAL_VECTOR_COMPONENTS) THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `v':num->K`; `w':num->K`]
    DUAL_VECTOR_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let RESIDUE_VECTOR_DUAL_VECTOR = prove
 (`!(k:K ring) n v w.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        w IN group_carrier(FST(free_module k {i | i < n}))
        ==> residue_vector n FST (dual_vector n v w) = v`,
  REWRITE_TAC[residue_vector] THEN MESON_TAC[DUAL_VECTOR_COMPONENTS]);;

let TANGENT_LIFT_DUAL_VECTOR = prove
 (`!n (k:K ring) (rb:H->(num->K)->num->K) c g v w.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        w IN group_carrier(FST(free_module k {i | i < n}))
        ==> tangent_lift n k rb c g (dual_vector n v w) =
            dual_vector n (rb g v)
              (group_mul (FST(free_module k {i | i < n})) (rb g w)
                         (c g (rb g v)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `v:num->K`; `w:num->K`]
    DUAL_VECTOR_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[tangent_lift]);;

(* ------------------------------------------------------------------------- *)
(* Linear maps over the dual numbers. A k[eps]-linear endomorphism of        *)
(* free_module k[eps] {i | i < n} is A + eps B for k-linear maps A and B,    *)
(* acting by (v,w) |-> (A v,A w + B v) (dual_map n k A B,                    *)
(* DUAL_MAP_DUAL_VECTOR, DUAL_MAP_EQ, MODULE_HOMOMORPHISM_DUAL_MAP,          *)
(* MODULE_ENDOMORPHISM_DUAL_NUMBERS). For instance tangent_lift n k rb c g   *)
(* is rb(g) + eps c(g) rb(g) (TANGENT_LIFT_DUAL_MAP). The maps g |-> rb(g) + *)
(* eps B(g) form a lift exactly when B(1) = 0 and B(gh) = rb(g) B(h) + B(g)  *)
(* rb(h) (DUAL_MAP_LIFT).                                                    *)
(*                                                                           *)
(* FREE_MODULE_NORM_TAC is MODULE_NORM_TAC after giving the bound variables  *)
(* of set abstractions such as {i | i < n} a common name. The ordered        *)
(* rewriting in MODULE_NORM_TAC compares alpha-equivalent copies of such a   *)
(* set by their bound variables, and so can fail to identify two sums that   *)
(* differ only in the order of their terms.                                  *)
(* ------------------------------------------------------------------------- *)

let SETSPEC_CANON_CONV =
  let conv tm =
    match tm with
      Comb(Const("GSPEC",_),(Abs(v,_) as a))
        when fst(dest_var v) <> "x%" ->
        AP_TERM (rator tm) (ALPHA_CONV (mk_var("x%",type_of v)) a)
    | _ -> failwith "SETSPEC_CANON_CONV" in
  DEPTH_CONV conv;;

let FREE_MODULE_NORM_TAC ths =
  CONV_TAC SETSPEC_CANON_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE SETSPEC_CANON_CONV) THEN
  MODULE_NORM_TAC (map (CONV_RULE SETSPEC_CANON_CONV) ths);;

let dual_map = new_definition
 `dual_map n (k:K ring) (A:(num->K)->num->K) (B:(num->K)->num->K) z =
        dual_vector n (A(RESTRICTION {i | i < n} (FST o z)))
          (group_mul (FST(free_module k {i | i < n}))
             (A(RESTRICTION {i | i < n} (SND o z)))
             (B(RESTRICTION {i | i < n} (FST o z))))`;;

let DUAL_MAP_DUAL_VECTOR = prove
 (`!n (k:K ring) A B v w.
        v IN group_carrier(FST(free_module k {i | i < n})) /\
        w IN group_carrier(FST(free_module k {i | i < n}))
        ==> dual_map n k A B (dual_vector n v w) =
            dual_vector n (A v)
              (group_mul (FST(free_module k {i | i < n})) (A w) (B v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `v:num->K`; `w:num->K`]
    DUAL_VECTOR_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[dual_map]);;

let DUAL_MAP_EQ = prove
 (`!n (k:K ring) A B A' B' z.
        (!v. v IN group_carrier(FST(free_module k {i | i < n}))
             ==> A' v = A v /\ B' v = B v) /\
        z IN group_carrier(FST(free_module (dual_numbers_ring k) {i | i < n}))
        ==> dual_map n k A' B' z = dual_map n k A B z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`; `z:num->K#K`] DUAL_VECTOR_PARTS) THEN
  ASM_SIMP_TAC[dual_map]);;

let TANGENT_LIFT_DUAL_MAP = prove
 (`!n (k:K ring) (rb:H->(num->K)->num->K) c.
        tangent_lift n k rb c = \g. dual_map n k (rb g) (c g o rb g)`,
  REWRITE_TAC[FUN_EQ_THM; tangent_lift; dual_map; o_THM]);;

let MODULE_HOMOMORPHISM_DUAL_MAP = prove
 (`!n (k:K ring) A B.
        module_homomorphism k
          (free_module k {i | i < n},free_module k {i | i < n}) A /\
        module_homomorphism k
          (free_module k {i | i < n},free_module k {i | i < n}) B
        ==> module_homomorphism (dual_numbers_ring k)
              (free_module (dual_numbers_ring k) {i | i < n},
               free_module (dual_numbers_ring k) {i | i < n})
              (dual_map n k A B)`,
  REPEAT GEN_TAC THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`] MODULE_FREE_MODULE) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_DUAL_VECTOR;
              DUAL_NUMBERS_RING; FORALL_PAIR_THM; IN_CROSS] THEN
  REPEAT STRIP_TAC THEN
  FREE_MODULE_NORM_TAC[DUAL_MAP_DUAL_VECTOR; DUAL_VECTOR_OPERATIONS;
                       DUAL_VECTOR_IN_FREE_MODULE]);;

let MODULE_ENDOMORPHISM_DUAL_NUMBERS = prove
 (`!n (k:K ring) f.
        module_homomorphism (dual_numbers_ring k)
          (free_module (dual_numbers_ring k) {i | i < n},
           free_module (dual_numbers_ring k) {i | i < n}) f <=>
        ?A B. module_homomorphism k
                (free_module k {i | i < n},free_module k {i | i < n}) A /\
              module_homomorphism k
                (free_module k {i | i < n},free_module k {i | i < n}) B /\
              !z. z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                                     {i | i < n}))
                  ==> f z = dual_map n k A B z`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "hom");
    STRIP_TAC THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_EQ_ALT THEN
    EXISTS_TAC `dual_map n (k:K ring) A B` THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_DUAL_MAP]] THEN
  ASSUME_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`] MODULE_FREE_MODULE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER) THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`] DUAL_VECTOR_EQ) THEN DISCH_TAC THEN
  ABBREV_TAC
   `F1 = \v. RESTRICTION {i:num | i < n}
               (FST o (f:(num->K#K)->num->K#K)
                        (dual_vector n v
                           (group_id(FST(free_module (k:K ring)
                                                     {i | i < n})))))` THEN
  ABBREV_TAC
   `F2 = \v. RESTRICTION {i:num | i < n}
               (SND o (f:(num->K#K)->num->K#K)
                        (dual_vector n v
                           (group_id(FST(free_module (k:K ring)
                                                     {i | i < n})))))` THEN
  MAP_EVERY EXISTS_TAC [`F1:(num->K)->num->K`; `F2:(num->K)->num->K`] THEN
  SUBGOAL_THEN
   `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
        ==> (F1:(num->K)->num->K) v IN
              group_carrier(FST(free_module k {i | i < n})) /\
            (F2:(num->K)->num->K) v IN
              group_carrier(FST(free_module k {i | i < n})) /\
            (f:(num->K#K)->num->K#K)
              (dual_vector n v (group_id(FST(free_module k {i | i < n})))) =
            dual_vector n (F1 v) (F2 v)`
  (LABEL_TAC "K") THENL
   [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `n:num`;
      `(f:(num->K#K)->num->K#K)
         (dual_vector n v
            (group_id(FST(free_module (k:K ring) {i:num | i < n}))))`]
      DUAL_VECTOR_PARTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID];
      MAP_EVERY EXPAND_TAC ["F1"; "F2"] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n})) /\
          y IN group_carrier(FST(free_module k {i | i < n}))
          ==> (F1:(num->K)->num->K)
                (group_mul (FST(free_module k {i | i < n})) x y) =
              group_mul (FST(free_module k {i | i < n})) (F1 x) (F1 y) /\
              (F2:(num->K)->num->K)
                (group_mul (FST(free_module k {i | i < n})) x y) =
              group_mul (FST(free_module k {i | i < n})) (F2 x) (F2 y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL
     [`dual_vector n (x:num->K)
         (group_id(FST(free_module (k:K ring) {i:num | i < n})))`;
      `dual_vector n (y:num->K)
         (group_id(FST(free_module (k:K ring) {i:num | i < n})))`] o
     CONJUNCT2 o REWRITE_RULE[GROUP_HOMOMORPHISM] o
     MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    DEEP_ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID;
                      DUAL_VECTOR_OPERATIONS; GROUP_MUL_LID; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier k /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (F1:(num->K)->num->K) (SND(free_module k {i | i < n}) a x) =
              SND(free_module k {i | i < n}) a (F1 x) /\
              (F2:(num->K)->num->K) (SND(free_module k {i | i < n}) a x) =
              SND(free_module k {i | i < n}) a (F2 x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL
     [`(a:K,ring_0 k:K)`;
      `dual_vector n (x:num->K)
         (group_id(FST(free_module (k:K ring) {i:num | i < n})))`] o
     CONJUNCT2 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
    FREE_MODULE_NORM_TAC[DUAL_VECTOR_IN_FREE_MODULE; DUAL_VECTOR_OPERATIONS;
                         DUAL_NUMBERS_RING; IN_CROSS; RING_0; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v w. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < n})) /\
          w IN group_carrier(FST(free_module k {i | i < n}))
          ==> (f:(num->K#K)->num->K#K) (dual_vector n v w) =
              dual_vector n ((F1:(num->K)->num->K) v)
                (group_mul (FST(free_module k {i | i < n})) (F1 w)
                   ((F2:(num->K)->num->K) v))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (MP_TAC o SPECL
     [`(ring_0 k:K,ring_1 k:K)`;
      `dual_vector n (w:num->K)
         (group_id(FST(free_module (k:K ring) {i:num | i < n})))`] o
     CONJUNCT2 o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN]) THEN
    USE_THEN "hom" (MP_TAC o SPECL
     [`dual_vector n (v:num->K)
         (group_id(FST(free_module (k:K ring) {i:num | i < n})))`;
      `dual_vector n (group_id(FST(free_module (k:K ring) {i:num | i < n})))
         (w:num->K)`] o
     CONJUNCT2 o REWRITE_RULE[GROUP_HOMOMORPHISM] o
     MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    FREE_MODULE_NORM_TAC[DUAL_VECTOR_IN_FREE_MODULE; DUAL_VECTOR_OPERATIONS;
                         DUAL_NUMBERS_RING; IN_CROSS; RING_0; RING_1;
                         GROUP_ID];
    ALL_TAC] THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE; FORALL_DUAL_VECTOR] THEN
  ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR]);;

let DUAL_MAP_LIFT = prove
 (`!G n (k:K ring) (rb:H->(num->K)->num->K) (B:H->(num->K)->num->K).
        group_module k G (free_module k {i | i < n}) rb /\
        (!g. g IN group_carrier G
             ==> module_homomorphism k
                   (free_module k {i | i < n},free_module k {i | i < n})
                   (B g))
        ==> (deformation_lift G n k rb (dual_numbers_ring k) FST
               (\g. dual_map n k (rb g) (B g)) <=>
             (!v. v IN group_carrier(FST(free_module k {i | i < n}))
                  ==> B (group_id G) v =
                      group_id(FST(free_module k {i | i < n}))) /\
             (!g h v. g IN group_carrier G /\ h IN group_carrier G /\
                      v IN group_carrier(FST(free_module k {i | i < n}))
                      ==> B (group_mul G g h) v =
                          group_mul (FST(free_module k {i | i < n}))
                            (rb g (B h v)) (B g (rb h v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (B:H->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`] DUAL_VECTOR_EQ) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`] RESIDUE_VECTOR_DUAL_VECTOR) THEN
  DISCH_TAC THEN
  REWRITE_TAC[deformation_lift; group_module; group_action;
              MODULE_FREE_MODULE] THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_DUAL_MAP] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_DUAL_VECTOR] THEN
  DEEP_ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR; DUAL_VECTOR_IN_FREE_MODULE;
                    GROUP_MUL; GROUP_ID; GROUP_RID_EQ; GSYM GROUP_MUL_ASSOC;
                    GROUP_MUL_LCANCEL] THEN
  REWRITE_TAC[MESON[GROUP_ID]
   `(!w:num->K. w IN group_carrier(FST(free_module (k:K ring)
                                                   {i:num | i < n})) ==> P) <=>
    P`]);;

(* ------------------------------------------------------------------------- *)
(* The tangent space theorem D(k[eps]) = H^1(G,ad rb), as in Mazur's chapter *)
(* in Cornell-Silverman-Stevens (section 21, Proposition 1), Gouvea's        *)
(* lectures (Lecture 4, p. 283, Problems 4.6 and 4.7) and with the lifts (1  *)
(* + eps xi(g)) rho(g) of Darmon-Diamond-Taylor section 2.4. Here ad rb is   *)
(* hom_module k (V,V) for V = free_module k {i | i < n}, with the action     *)
(* hom_module_action G V rb rb. For a crossed homomorphism c, tangent_lift n *)
(* k rb c is a lift (TANGENT_LIFT_DEFORMATION_LIFT), and every lift to       *)
(* k[eps] agrees with one of these on vectors                                *)
(* (DEFORMATION_LIFT_DUAL_NUMBERS). The lifts for c and c' are strictly      *)
(* equivalent iff c(g) + X = g.X + c'(g) for some X in ad rb and all g, the  *)
(* equivalence being 1 + eps X (STRICTLY_EQUIVALENT_TANGENT_LIFTS). So c |-> *)
(* the class of tangent_lift n k rb c maps the crossed homomorphisms onto    *)
(* D(k[eps]), with the cosets of the principal ones as its fibres            *)
(* (DEFORMATIONS_DUAL_NUMBERS_CROSSED), and through GROUP_COHOMOLOGY_1 there *)
(* is a bijection from group_cohomology G (ad rb) 1 to D(k[eps])             *)
(* (DEFORMATIONS_DUAL_NUMBERS).                                              *)
(* ------------------------------------------------------------------------- *)

let TANGENT_LIFT_DEFORMATION_LIFT = prove
 (`!G n (k:K ring) (rb:H->(num->K)->num->K) c.
        group_module k G (free_module k {i | i < n}) rb /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> deformation_lift G n k rb (dual_numbers_ring k) FST
              (tangent_lift n k rb c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (rb:H->(num->K)->num->K) (group_inv G g) (rb g y) = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(rand(concl th))))) =
        "crossed_homomorphisms" with Failure _ -> false)) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (c:H->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[TANGENT_LIFT_DUAL_MAP] THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `\g:H. (c:H->(num->K)->num->K) g o
                        (rb:H->(num->K)->num->K) g`] DUAL_MAP_LIFT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                         `free_module (k:K ring) {i:num | i < n}`;
                         `free_module (k:K ring) {i:num | i < n}`]
                   MODULE_HOMOMORPHISM_COMPOSE];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `G:H group`;
      `hom_module (k:K ring) (free_module k {i:num | i < n},
                              free_module k {i | i < n})`;
      `hom_module_action (G:H group) (free_module (k:K ring) {i:num | i < n})
                         (rb:H->(num->K)->num->K) rb`;
      `c:H->(num->K)->num->K`] CROSSED_HOMOMORPHISM_ID) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOM_MODULE; HOM_MODULE_ID; RESTRICTION];
    REPEAT STRIP_TAC THEN
    FREE_MODULE_NORM_TAC[hom_module_action; RESTRICTION]]);;

let DEFORMATION_LIFT_DUAL_NUMBERS = prove
 (`!G n (k:K ring) (rb:H->(num->K)->num->K) rho.
        group_module k G (free_module k {i | i < n}) rb
        ==> (deformation_lift G n k rb (dual_numbers_ring k) FST rho <=>
             ?c. c IN crossed_homomorphisms G
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action G (free_module k {i | i < n})
                                           rb rb) /\
                 !g z. g IN group_carrier G /\
                       z IN group_carrier(FST(free_module
                                (dual_numbers_ring k) {i | i < n}))
                       ==> rho g z = tangent_lift n k rb c g z)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC;
    STRIP_TAC THEN MATCH_MP_TAC DEFORMATION_LIFT_EQ THEN
    EXISTS_TAC `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K) c` THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`] RESIDUE_VECTOR_DUAL_VECTOR) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (rb:H->(num->K)->num->K) (group_inv G g) (rb g y) = y /\
              rb g (rb (group_inv G g) y) = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. (!g. g IN group_carrier G
             ==> module_homomorphism k
                   (free_module (k:K ring) {i:num | i < n},
                    free_module k {i | i < n})
                   ((B:H->(num->K)->num->K) g)) /\
        (!g z. g IN group_carrier G /\
               z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                                  {i | i < n}))
               ==> (rho:H->(num->K#K)->num->K#K) g z =
                   dual_map n k (rb g) (B g) z)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [deformation_lift]) THEN
    REWRITE_TAC[group_module; MODULE_ENDOMORPHISM_DUAL_NUMBERS] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
      CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`A:H->(num->K)->num->K`; `B:H->(num->K)->num->K`] THEN
    DISCH_TAC THEN EXISTS_TAC `B:H->(num->K)->num->K` THEN
    SUBGOAL_THEN
     `!g x. g IN group_carrier G /\
            x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
            ==> (A:H->(num->K)->num->K) g x IN
                group_carrier(FST(free_module k {i | i < n})) /\
                (B:H->(num->K)->num->K) g x IN
                group_carrier(FST(free_module k {i | i < n}))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DUAL_MAP_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
     [`g:H`; `dual_vector n (v:num->K)
                (group_id(FST(free_module (k:K ring) {i:num | i < n})))`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [deformation_lift]) THEN
    DEEP_ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID;
                      DUAL_MAP_DUAL_VECTOR; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (B:H->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `deformation_lift G n k rb (dual_numbers_ring k) FST
      (\g. dual_map n k ((rb:H->(num->K)->num->K) g)
                        ((B:H->(num->K)->num->K) g))`
  MP_TAC THENL
   [MATCH_MP_TAC DEFORMATION_LIFT_EQ THEN
    EXISTS_TAC `rho:H->(num->K#K)->num->K#K` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `rb:H->(num->K)->num->K`;
                 `B:H->(num->K)->num->K`] DUAL_MAP_LIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
      (\g. RESTRICTION
             (group_carrier(FST(free_module (k:K ring) {i:num | i < n})))
             (\x. (B:H->(num->K)->num->K) g
                    ((rb:H->(num->K)->num->K) (group_inv G g) x)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TANGENT_LIFT_DUAL_MAP] THEN
    MATCH_MP_TAC DUAL_MAP_EQ THEN
    ASM_SIMP_TAC[o_THM; RESTRICTION]] THEN
  ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                  RESTRICTION_IN_EXTENSIONAL] THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_MUL; MODULE_HOMOMORPHISM_RESTRICTION_GEN;
               MODULE_FREE_MODULE; RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                         `free_module (k:K ring) {i:num | i < n}`;
                         `free_module (k:K ring) {i:num | i < n}`]
                   MODULE_HOMOMORPHISM_COMPOSE_ALT) THEN
    ASM_SIMP_TAC[GROUP_INV; ETA_AX];
    MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:num->K` THEN
    DISCH_TAC THEN
    FREE_MODULE_NORM_TAC[hom_module_action; RESTRICTION; GROUP_INV;
                         GROUP_INV_MUL]]);;

let STRICTLY_EQUIVALENT_TANGENT_LIFTS = prove
 (`!G n (k:K ring) (rb:H->(num->K)->num->K) c c'.
        group_module k G (free_module k {i | i < n}) rb /\
        c IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb) /\
        c' IN crossed_homomorphisms G
               (hom_module k (free_module k {i | i < n},
                              free_module k {i | i < n}))
               (hom_module_action G (free_module k {i | i < n}) rb rb)
        ==> (strictly_equivalent_lifts G n (dual_numbers_ring k) FST
               (tangent_lift n k rb c) (tangent_lift n k rb c') <=>
             ?X. X IN group_carrier(FST(hom_module k
                        (free_module k {i | i < n},
                         free_module k {i | i < n}))) /\
                 !g. g IN group_carrier G
                     ==> group_mul (FST(hom_module k
                                    (free_module k {i | i < n},
                                     free_module k {i | i < n}))) (c g) X =
                         group_mul (FST(hom_module k
                                    (free_module k {i | i < n},
                                     free_module k {i | i < n})))
                           (hom_module_action G (free_module k {i | i < n})
                              rb rb g X)
                           (c' g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_module]) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`] DUAL_VECTOR_EQ) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `n:num`] RESIDUE_VECTOR_DUAL_VECTOR) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier G /\
          y IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (rb:H->(num->K)->num->K) (group_inv G g) (rb g y) = y /\
              rb g (rb (group_inv G g) y) = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_RINV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try lhand(concl th) = `c':H->(num->K)->num->K`
    with Failure _ -> false)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try lhand(concl th) = `c:H->(num->K)->num->K`
    with Failure _ -> false)) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (c:H->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < n})) /\
              (c':H->(num->K)->num->K) g x IN
              group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[strictly_equivalent_lifts] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(num->K#K)->num->K#K` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[MODULE_ENDOMORPHISM_DUAL_NUMBERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:(num->K)->num->K`
     (X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (A:(num->K)->num->K) x IN
              group_carrier(FST(free_module k {i | i < n})) /\
              (X:(num->K)->num->K) x IN
              group_carrier(FST(free_module k {i | i < n}))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v. v IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> (A:(num->K)->num->K) v = v`
    ASSUME_TAC THENL
     [X_GEN_TAC `v:num->K` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `dual_vector n (v:num->K)
          (group_id(FST(free_module (k:K ring) {i:num | i < n})))` o
        check (fun th -> is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "residue_vector"
                                   with Failure _ -> false)) (concl th) &&
          can (find_term ((=) `f:(num->K#K)->num->K#K`)) (concl th))) THEN
      DEEP_ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID;
                        DUAL_MAP_DUAL_VECTOR; GROUP_MUL];
      ALL_TAC] THEN
    EXISTS_TAC
     `RESTRICTION (group_carrier(FST(free_module (k:K ring) {i:num | i < n})))
                  (X:(num->K)->num->K)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL; MODULE_FREE_MODULE;
                 MODULE_HOMOMORPHISM_RESTRICTION_GEN] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:num->K` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[hom_module_action; RESTRICTION; GROUP_INV] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`g:H`;
      `dual_vector n ((rb:H->(num->K)->num->K) (group_inv G g) x)
         (group_id(FST(free_module (k:K ring) {i:num | i < n})))`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `c':H->(num->K)->num->K`)) (concl th) &&
        can (find_term ((=) `f:(num->K#K)->num->K#K`)) (concl th))) THEN
    DEEP_ASM_SIMP_TAC[DUAL_VECTOR_IN_FREE_MODULE; GROUP_ID; GROUP_INV;
                      DUAL_MAP_DUAL_VECTOR; GROUP_MUL; GROUP_MUL_LID;
                      TANGENT_LIFT_DUAL_VECTOR];
    DISCH_THEN(X_CHOOSE_THEN `X:(num->K)->num->K` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try lhand(concl th) = `X:(num->K)->num->K` with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
        ==> (X:(num->K)->num->K) x IN
            group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g x. g IN group_carrier G /\
          x IN group_carrier(FST(free_module (k:K ring) {i:num | i < n}))
          ==> group_mul (FST(free_module k {i | i < n}))
                ((c:H->(num->K)->num->K) g x) ((X:(num->K)->num->K) x) =
              group_mul (FST(free_module k {i | i < n}))
                ((rb:H->(num->K)->num->K) g (X (rb (group_inv G g) x)))
                ((c':H->(num->K)->num->K) g x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `X:(num->K)->num->K`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `x:num->K`) THEN
    ASM_SIMP_TAC[RESTRICTION; hom_module_action; GROUP_INV];
    ALL_TAC] THEN
  ABBREV_TAC
   `X' = group_inv (FST(hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n})))
                   (X:(num->K)->num->K)` THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module (k:K ring) {i:num | i < n},free_module k {i | i < n})
      (X':(num->K)->num->K) /\
    !x. x IN group_carrier(FST(free_module k {i | i < n}))
        ==> X' x IN group_carrier(FST(free_module k {i | i < n})) /\
            group_mul (FST(free_module k {i | i < n}))
              (X' x) ((X:(num->K)->num->K) x) =
            group_id(FST(free_module k {i | i < n})) /\
            group_mul (FST(free_module k {i | i < n})) (X x) (X' x) =
            group_id(FST(free_module k {i | i < n}))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun th ->
      MP_TAC(ISPECL
       [`FST(hom_module (k:K ring) (free_module k {i:num | i < n},
                                    free_module k {i | i < n}))`;
        `X:(num->K)->num->K`] th))
     [GROUP_MUL_LINV; GROUP_MUL_RINV; GROUP_INV] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; HOM_MODULE_ID; RESTRICTION_EXTENSION] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[strictly_equivalent_lifts] THEN
  EXISTS_TAC `dual_map n (k:K ring) (\x:num->K. x) X` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`dual_numbers_ring (k:K ring)`;
      `free_module (dual_numbers_ring (k:K ring)) {i:num | i < n}`;
      `free_module (dual_numbers_ring (k:K ring)) {i:num | i < n}`;
      `dual_map n (k:K ring) (\x:num->K. x) X`;
      `dual_map n (k:K ring) (\x:num->K. x) X'`]
      MODULE_ISOMORPHISM_FROM_INVERSE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_HOMOMORPHISM_DUAL_MAP;
                 MODULE_HOMOMORPHISM_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    REWRITE_TAC[FORALL_DUAL_VECTOR] THEN
    DEEP_ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR; DUAL_VECTOR_IN_FREE_MODULE;
                      GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_RID];
    REWRITE_TAC[FORALL_DUAL_VECTOR] THEN
    DEEP_ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR; GROUP_MUL];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_DUAL_VECTOR] THEN
    DEEP_ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR; DUAL_VECTOR_IN_FREE_MODULE;
                      GROUP_MUL; TANGENT_LIFT_DUAL_VECTOR;
                      GSYM GROUP_MUL_ASSOC]]);;

let DEFORMATIONS_DUAL_NUMBERS_CROSSED = prove
 (`!G n (k:K ring) (rb:H->(num->K)->num->K).
        group_module k G (free_module k {i | i < n}) rb
        ==> (!c. c IN crossed_homomorphisms G
                        (hom_module k (free_module k {i | i < n},
                                       free_module k {i | i < n}))
                        (hom_module_action G (free_module k {i | i < n})
                                           rb rb)
                 ==> deformation_class G n k rb (dual_numbers_ring k) FST
                       (tangent_lift n k rb c) IN
                     deformations G n k rb (dual_numbers_ring k) FST) /\
            (!d. d IN deformations G n k rb (dual_numbers_ring k) FST
                 ==> ?c. c IN crossed_homomorphisms G
                                (hom_module k (free_module k {i | i < n},
                                               free_module k {i | i < n}))
                                (hom_module_action G
                                   (free_module k {i | i < n}) rb rb) /\
                         d = deformation_class G n k rb (dual_numbers_ring k)
                               FST (tangent_lift n k rb c)) /\
            (!c c'. c IN crossed_homomorphisms G
                           (hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                           (hom_module_action G (free_module k {i | i < n})
                                              rb rb) /\
                    c' IN crossed_homomorphisms G
                            (hom_module k (free_module k {i | i < n},
                                           free_module k {i | i < n}))
                            (hom_module_action G (free_module k {i | i < n})
                                               rb rb)
                    ==> (deformation_class G n k rb (dual_numbers_ring k) FST
                           (tangent_lift n k rb c) =
                         deformation_class G n k rb (dual_numbers_ring k) FST
                           (tangent_lift n k rb c') <=>
                         group_div
                          (FST(product_module (group_carrier G)
                                (\g. hom_module k (free_module k {i | i < n},
                                                   free_module k {i | i < n}))))
                          c c' IN
                         principal_crossed_homomorphisms G
                           (hom_module k (free_module k {i | i < n},
                                          free_module k {i | i < n}))
                           (hom_module_action G (free_module k {i | i < n})
                                              rb rb)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[deformations; IN_ELIM_THM] THEN
    EXISTS_TAC `tangent_lift n (k:K ring) (rb:H->(num->K)->num->K) c` THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT];
    REWRITE_TAC[deformations; IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `rho:H->(num->K#K)->num->K#K`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`; `rho:H->(num->K#K)->num->K#K`]
      DEFORMATION_LIFT_DUAL_NUMBERS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:H->(num->K)->num->K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) DEFORMATION_CLASS_EQ o snd) THEN
    ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC STRICTLY_EQUIVALENT_LIFTS_AGREE THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) DEFORMATION_CLASS_EQ o lhand o snd) THEN
  ASM_SIMP_TAC[TANGENT_LIFT_DEFORMATION_LIFT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[STRICTLY_EQUIVALENT_TANGENT_LIFTS] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOM_MODULE o W CONJ) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[FST] (MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP th))
    THEN STRIP_ASSUME_TAC(MATCH_MP GROUP_MODULE_ACTION th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[crossed_homomorphisms; IN_ELIM_THM]) THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE; group_div;
              product_module; PRODUCT_GROUP; FST; RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN REWRITE_TAC[GSYM group_div] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> r /\ p)`) THEN
  DISCH_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The obstruction to extending a lift along a small extension, following    *)
(* Gouvea's Park City lectures (Lecture 4, pp. 285-286 and Problem 4.13) and *)
(* Conrad's 2009-10 Stanford seminar (Lecture 6, section 2, facts (1), (2)   *)
(* and (4)). Let f: b -> a be a small extension (Schlessinger Definition     *)
(* 1.2) whose kernel I is generated by t (SMALL_EXTENSION_GENERATOR). Then c *)
(* t |-> pb(c) identifies I with k; on vectors this is ideal_coordinates n b *)
(* pb t, written Q (IDEAL_COORDINATE_LINEAR, IDEAL_COORDINATES,              *)
(* IDEAL_COORDINATES_LINEAR, IDEAL_COORDINATES_INV), and residue_lift n b    *)
(* pb, written L, is a coordinatewise section of the residue map             *)
(* (RESIDUE_LIFT).                                                           *)
(*                                                                           *)
(* A set-theoretic lift of a lift rho to a is a family sl of b-linear        *)
(* endomorphisms of b^n lifting the rho(g) (set_theoretic_lift); it need not *)
(* be multiplicative. Its defect lift_defect G n b sl g h = sl(gh) - sl(g)   *)
(* sl(h) is b-linear with values in I^n (LIFT_DEFECT). Such a map kills      *)
(* m_b^n (SMALL_EXTENSION_KILLS_MAXIMAL), so it depends only on residues and *)
(* y |-> Q(D(L y)) is a k-linear endomorphism of V = k^n                     *)
(* (SMALL_EXTENSION_IDEAL_HOMOMORPHISM, LIFT_DEFECT_COORDINATES).            *)
(* obstruction_cocycle G n k rb b pb t sl sends (g,h) to x |->               *)
(* Q(D(g,h)(L(rb((gh)^-1) x))), which is Gouvea's d(g1,g2) under M_n(I) = ad *)
(* rho-bar (x) I = ad rho-bar. It is a 2-cocycle with values in ad rho-bar = *)
(* hom_module k (V,V) (OBSTRUCTION_COCYCLE, via LIFT_DEFECT_COCYCLE and      *)
(* GROUP_COCYCLES_2). Replacing sl by another set-theoretic lift sl'         *)
(* multiplies it by the coboundary of lift_change_cochain, the cochain g |-> *)
(* Q((sl(g) - sl'(g)) o L o rb(g^-1)) (OBSTRUCTION_COCYCLE_CHANGE, via       *)
(* LIFT_DEFECT_CHANGE), so its class is independent of the choice. The       *)
(* cocycle is trivial iff sl is multiplicative (OBSTRUCTION_COCYCLE_EQ_ID),  *)
(* and a multiplicative set-theoretic lift is a lift of rho along f          *)
(* (SET_THEORETIC_LIFT_MULTIPLICATIVE). If rho extends to a lift rho' along  *)
(* f, the cocycle of any sl is a coboundary                                  *)
(* (OBSTRUCTION_COCYCLE_COBOUNDARY). For the converse direction,             *)
(* IDEAL_COORDINATES_INJ says that Q is injective on I^n, and                *)
(* SMALL_EXTENSION_CORRECTION that for a k-linear map q of V the correction  *)
(* w |-> t L(q(R w)) is b-linear with values in I^n and coordinates q(R w),  *)
(* where R is the residue map.                                               *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_VECTOR_EQ = prove
 (`!n (f:A->B) x y.
        residue_vector n f x = residue_vector n f y <=>
        !i. i < n ==> f(x i) = f(y i)`,
  REWRITE_TAC[residue_vector; RESTRICTION_EXTENSION; IN_ELIM_THM; o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Schlessinger's conditions for D (Schlessinger 1968, Theorem 2.11, pp.     *)
(* 212-213; Gouvea's Park City lectures, Lecture 3, pp. 270-275, Theorem 3.3 *)
(* and Lemmas 3.4-3.9; the Stacks project, Tags 06HW and 06HY for (H1) and   *)
(* (H2), and 06J6 for (H4)). Let fa: a -> c and fb: b -> c be ring           *)
(* homomorphisms compatible with the residue maps. The fibre product r =     *)
(* fibre_product_ring (a,b) (fa,fb) has the residue map pa o FST, and a      *)
(* vector over r is a pair of vectors over a and b with the same image over  *)
(* c (FIBRE_PRODUCT_FREE_MODULE). fibre_product_map n ua ub glues linear     *)
(* maps ua over a and ub over b that agree over c into an r-linear map       *)
(* (FIBRE_PRODUCT_MAP), and FIBRE_PRODUCT_LIFT glues lifts in the same way.  *)
(* The pushforward of a lift of rho' along f is rho' again                   *)
(* (PUSHFORWARD_LIFT_ALONG).                                                 *)
(*                                                                           *)
(* Along a small extension f: b -> a, linear maps lift                       *)
(* (FREE_MODULE_LIFT_HOMOMORPHISM); an endomorphism e reducing to the        *)
(* identity is an isomorphism, because e - id is I-valued and so has square  *)
(* zero (SMALL_EXTENSION_UNIPOTENT_ISOMORPHISM); hence isomorphisms lift to  *)
(* isomorphisms (SMALL_EXTENSION_LIFT_ISOMORPHISM, via                       *)
(* MODULE_ISOMORPHISM_FROM_COMPOSITES; Gouvea's Problem 3.24). A lift can be *)
(* transported along a strict equivalence (DEFORMATION_LIFT_CONJUGATE).      *)
(* Condition (H1), in the form of Gouvea's Lemma 3.4: if fb is a small       *)
(* extension and lifts rhoa over a and rhob over b have strictly equivalent  *)
(* images over c, then some lift over r has pushforwards in the classes of   *)
(* rhoa and rhob (DEFORMATION_LIFTS_FIBRE_PRODUCT). The proof lifts the      *)
(* strict equivalence over c to b, transports rhob along it and glues.       *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_LIFT_ALONG = prove
 (`!(G:H group) n (a:A ring) (rho':H->(num->A)->num->A) (b:B ring) f rho.
        ring_homomorphism(b,a) f /\
        group_module a G (free_module a {i:num | i < n}) rho' /\
        deformation_lift G n a rho' b f rho
        ==> !g v. g IN group_carrier G /\
                  v IN group_carrier(FST(free_module a {i | i < n}))
                  ==> pushforward_lift n b a f rho g v = rho' g v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [deformation_lift]) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[pushforward_lift] THEN
  MP_TAC(ISPECL [`n:num`; `b:B ring`; `a:A ring`; `f:B->A`;
                 `(rho:H->(num->B)->num->B) g`] PUSHFORWARD_MAP) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[group_module]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `b:B ring`; `a:A ring`; `f:B->A`]
    RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `{i:num | i < n}`;
                 `free_module (a:A ring) {i:num | i < n}`;
                 `pushforward_map n (b:B ring) (a:A ring) f
                    ((rho:H->(num->B)->num->B) g)`;
                 `(rho':H->(num->A)->num->A) g`]
    MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
  ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[group_module]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Conditions (H2) and (H3). The dual numbers k[eps] -> k form a small       *)
(* extension (DUAL_NUMBERS_SMALL_EXTENSION), and over k itself every lift is *)
(* rho-bar (DEFORMATION_LIFTS_RESIDUE_FIELD), so (H1) and the injectivity    *)
(* over c = k give (H2): for a ring a with residue map pa, lifts over a and  *)
(* over k[eps] come from a lift over a x_k k[eps], unique up to strict       *)
(* equivalence once its classes over a and over k[eps] are fixed             *)
(* (DEFORMATION_LIFTS_DUAL_NUMBERS_FIBRE_PRODUCT; Schlessinger's Theorem     *)
(* 2.11, Gouvea's Lemma 3.6, Stacks Tag 06HY). (H3): if H^1(G,ad rho-bar) is *)
(* isomorphic to k^d as a k-module, then the tangent space D(k[eps]) is in   *)
(* bijection with k^d (DEFORMATIONS_DUAL_NUMBERS_FINITE, from                *)
(* DEFORMATIONS_DUAL_NUMBERS and BIJ_COMPOSE_INVERSE).                       *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_VECTOR_I = prove
 (`!n (k:K ring) w.
        w IN group_carrier(FST(free_module k {i:num | i < n}))
        ==> residue_vector n I w = w`,
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; residue_vector] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; o_THM; I_THM; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM; IN]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The deformation functor on deformation sets. For a ring homomorphism f: a *)
(* -> b compatible with the residue maps, deformations_map G n k rb a b pb f *)
(* sends a class d of lifts over a to the union of the classes of the        *)
(* pushforwards of its members, which is the class of the pushforward of any *)
(* member (DEFORMATIONS_MAP_CLASS, from                                      *)
(* STRICTLY_EQUIVALENT_LIFTS_PUSHFORWARD); this is D(f). In this form        *)
(* Schlessinger's conditions are statements about the map D(a x_c b) -> D(a) *)
(* x_D(c) D(b) (Schlessinger, Theorem 2.11; Stacks, Tags 06HY and 06J6): it  *)
(* is onto when b -> c is a small extension                                  *)
(* (DEFORMATIONS_FIBRE_PRODUCT_ONTO, from (H1)), injective when b -> c is    *)
(* onto and every G-endomorphism of every lift over c is a scalar            *)
(* (DEFORMATIONS_FIBRE_PRODUCT_INJECTIVE, from the lift form of (H4)), and   *)
(* bijective onto D(a) x D(k[eps]) when c = k and b = k[eps]                 *)
(* (DEFORMATIONS_DUAL_NUMBERS_FIBRE_PRODUCT, (H2)).                          *)
(* ------------------------------------------------------------------------- *)

let deformations_map = new_definition
 `deformations_map G n (k:K ring) rb (a:A ring) (b:B ring) (pb:B->K) (f:A->B)
                   (d:(H->(num->A)->num->A)->bool) =
        {rho' | ?rho. rho IN d /\
                      rho' IN deformation_class G n k rb b pb
                                (pushforward_lift n a b f rho)}`;;
