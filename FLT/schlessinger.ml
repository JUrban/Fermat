(* ========================================================================= *)
(* Schlessinger's theorem for the deformation functor D of deformation.ml:   *)
(* the hull of D as a                                                        *)
(* pro-couple over a power series ring, after Schlessinger, "Functors of     *)
(* Artin rings", Trans. AMS 130 (1968), section 2 (couples, pro-couples and  *)
(* the morphism h_R -> F that a pro-couple induces, p. 210; smooth           *)
(* morphisms, Definition 2.2; hulls, Definition 2.7; Theorem 2.11 and its    *)
(* proof, pp. 212-214), and the Stacks project, chapter "Formal Deformation  *)
(* Theory" (Tags 06GC, 06IW). The base is a residue map pl: l -> k as in     *)
(* artinlocal.ml. S = powser_ring l s is the power series ring over l in a   *)
(* finite set s of variables; it is local with the residue map               *)
(* powser_residue pl (the constant coefficient, then pl). A morphism from S  *)
(* to an object (a,h,p) of C_Lambda (powser_morphism) is a ring homomorphism *)
(* that is h on the constants and is compatible with the residue maps; it is *)
(* the evaluation powser_extend of completelocal.ml at elements of the       *)
(* maximal ideal of a, as a is complete for that ideal. A hull of D is       *)
(* described without forming the inverse limit R = lim S/J q: a              *)
(* deformation_procouple is a decreasing chain of ideals J q of S with       *)
(* Artinian quotients and compatible classes xi q in D(S/J q), a morphism R  *)
(* -> a is a morphism u: S -> a that kills some J q, and its image in D(a)   *)
(* is D(u_q)(xi q) for the map u_q: S/J q -> a induced by u.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 101 theorems of this file are kept. *)

needs "FLT/deformation.ml";;
needs "Algebra/completelocal.ml";;
needs "FLT/defcondbase.ml";;

(* ------------------------------------------------------------------------- *)
(* The power series ring and its morphisms to objects. powser_residue pl f = *)
(* pl(f monomial_1) is a residue map of S = powser_ring l s                  *)
(* (RESIDUE_MAP_POWSER_RESIDUE; f is a unit iff its constant coefficient is, *)
(* RING_UNIT_POWSER_RING). powser_morphism (l,pl) s (a,h,p) u says that u: S *)
(* -> a is a ring homomorphism with u(poly_const l c) = h c and p o u =      *)
(* powser_residue pl, a morphism of complete local l-algebras with residue   *)
(* field k (Stacks 06GC). For an object a and elements x v of its maximal    *)
(* ideal, powser_extend (l,a) m h x is such a morphism sending the variable  *)
(* v to x v (POWSER_MORPHISM_EXTEND; p o u and powser_residue pl are both    *)
(* evaluations into k, which is complete for {0}, so they agree by           *)
(* POWSER_EXTEND_UNIQUE). Conversely every morphism is the evaluation at the *)
(* images of the variables (POWSER_MORPHISM_UNIQUE), so morphisms that agree *)
(* on the variables agree on S (POWSER_MORPHISM_EQ), and a morphism lifts    *)
(* along any surjective morphism b -> a of C_Lambda, by lifting the images   *)
(* of the variables (POWSER_MORPHISM_LIFT, the step "by the universal        *)
(* property of a power series ring" in the proof of Stacks 06IW).            *)
(*                                                                           *)
(* For s SUBSET t, powser_ring l s is a subring of powser_ring l t with the  *)
(* same operations, so the inclusion is a ring homomorphism                  *)
(* (RING_HOMOMORPHISM_POWSER_RING_INCLUSION) and a morphism from the larger  *)
(* ring is also one from the smaller (POWSER_MORPHISM_MONO).                 *)
(* ------------------------------------------------------------------------- *)

let powser_residue = new_definition
 `powser_residue (pl:L->K) (f:(V->num)->L) = pl(f monomial_1)`;;

let powser_morphism = new_definition
 `powser_morphism (l:L ring,pl:L->K) (s:V->bool) (a:A ring,h:L->A,p:A->K) u <=>
        ring_homomorphism(powser_ring l s,a) u /\
        (!c. c IN ring_carrier l ==> u(poly_const l c) = h c) /\
        (!f. f IN ring_carrier(powser_ring l s)
             ==> p(u f) = powser_residue pl f)`;;

(* ------------------------------------------------------------------------- *)
(* Artinian quotients of S. A quotient a/j of a local l-algebra with residue *)
(* map p, by an ideal j inside the kernel of p, is an object of C_Lambda as  *)
(* soon as it is Artinian (ARTINIAN_LOCAL_ALGEBRA_ARTINIAN_QUOTIENT, which   *)
(* is ARTINIAN_LOCAL_ALGEBRA_QUOTIENT without the hypothesis that a is       *)
(* Artinian). For a Noetherian local ring r with maximal ideal m, r/j is     *)
(* Artinian when m^N SUBSET j SUBSET m (ARTINIAN_QUOTIENT_RING_LOCAL_POW, by *)
(* AKIZUKI_HOPKINS: a prime ideal of the local ring r/j contains the         *)
(* nonunits, which are nilpotent). If l is Noetherian then so is S           *)
(* (NOETHERIAN_POWSER_RING), and the quotients S/j with m_S^N SUBSET j       *)
(* SUBSET m_S are objects (ARTINIAN_LOCAL_ALGEBRA_POWSER_QUOTIENT);          *)
(* Schlessinger's quotients S/J q are of this kind (proof of Theorem 2.11,   *)
(* p. 214: n^q SUBSET J q).                                                  *)
(* ------------------------------------------------------------------------- *)

let ARTINIAN_LOCAL_ALGEBRA_ARTINIAN_QUOTIENT = prove
 (`!l k (pl:L->K) (a:A ring) h p j.
        residue_map (l,k) pl /\ residue_map (a,k) p /\
        ring_homomorphism(l,a) h /\
        (!x. x IN ring_carrier l ==> p(h x) = pl x) /\
        ring_ideal a j /\ j SUBSET ring_kernel (a,k) p /\
        artinian_ring (quotient_ring a j)
        ==> artinian_local_algebra (l,k,pl)
              (quotient_ring a j,ring_coset a j o h,ring_quotient_lift a j p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[artinian_local_algebra] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `p:A->K`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[residue_map; ring_epimorphism] o
    check (fun th -> concl th = `residue_map (a:A ring,k:K ring) p`)) THEN
  MP_TAC(ISPECL [`a:A ring`; `k:K ring`; `j:A->bool`; `p:A->K`]
    RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(j:A->bool) SUBSET ring_kernel (a,k) (p:A->K)` THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `a:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    X_GEN_TAC `x:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:L->A) x IN ring_carrier a` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_SIMP_TAC[]]] THEN
  REWRITE_TAC[RESIDUE_MAP_EQ_FIELD; ring_epimorphism] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_carrier (k:K ring)`)) THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM];
    REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `a:A ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]]);;

let ARTINIAN_QUOTIENT_RING_LOCAL_POW = prove
 (`!r m (j:A->bool) N.
        noetherian_ring r /\ local_ring r /\ maximal_ideal r m /\
        ring_ideal r j /\ j SUBSET m /\ ideal_pow r m N SUBSET j
        ==> artinian_ring (quotient_ring r j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[AKIZUKI_HOPKINS] THEN
  ASM_SIMP_TAC[NOETHERIAN_QUOTIENT_RING] THEN
  SUBGOAL_THEN `m = {x:A | x IN ring_carrier r /\ ~ring_unit r x}`
  SUBST_ALL_TAC THENL [ASM_MESON_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS];
                       ALL_TAC] THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ideal_pow r {x:A | x IN ring_carrier r /\ ~ring_unit r x} 0
                 SUBSET j` THEN
    REWRITE_TAC[IDEAL_POW_0; SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
    REWRITE_TAC[RING_1] THEN DISCH_TAC THEN
    UNDISCH_TAC `(j:A->bool) SUBSET
                 {x:A | x IN ring_carrier r /\ ~ring_unit r x}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 r:A`) THEN
    ASM_REWRITE_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `proper_ideal r (j:A->bool)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[PROPER_IDEAL_UNIT] THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_QUOTIENT_RING o
    CONJ (ASSUME `local_ring (r:A ring)`)) THEN
  X_GEN_TAC `q:(A->bool)->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PROPER_IDEAL_SUBSET_NONUNITS o
      CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:A->bool` THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~ring_unit r (x:A)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~ring_unit (quotient_ring r j) (ring_coset r j (x:A))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring r (j:A->bool)`; `q:(A->bool)->bool`;
                 `ring_coset r j (x:A)`; `N:num`] RING_POW_IN_PRIME_IDEAL) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_ring r (j:A->bool)`;
                 `ring_coset r (j:A->bool)`] RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (ASSUME `(x:A) IN ring_carrier r`))]) THEN
  SUBGOAL_THEN `ring_coset r j (ring_pow r x N) = (j:A->bool)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_POW] THEN
    UNDISCH_TAC `ideal_pow r {x:A | x IN ring_carrier r /\ ~ring_unit r x} N
                 SUBSET j` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[LOCAL_RING_IDEAL_NONUNITS];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_RING_IDEAL_0 o
    MATCH_MP PROPER_IMP_RING_IDEAL o
    CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0]);;

(* ------------------------------------------------------------------------- *)
(* Pro-couples and hulls (Schlessinger, p. 210 and Definition 2.7).          *)
(* deformation_procouple G n k rb (l,pl) s J xi says that the J q form a     *)
(* decreasing chain of ideals of S inside the maximal ideal whose quotients  *)
(* are Artinian, hence objects of C_Lambda                                   *)
(* (ARTINIAN_LOCAL_ALGEBRA_ARTINIAN_QUOTIENT), and that the classes xi q in  *)
(* D(S/J q) are compatible under the maps S/J (q+1) -> S/J q. A morphism     *)
(* from R = lim S/J q to an object a is a powser_morphism u: S -> a that     *)
(* kills some J q, and its image in D(a) is deformations_map ...             *)
(* (ring_quotient_lift S (J q) u) (xi q). procouple_smooth ... (b,hb,pb)     *)
(* (a,ha,pa) f is the smoothness of h_R -> D along f: b -> a (Definition     *)
(* 2.2): a morphism u: R -> a and a class eta over b with the same image in  *)
(* D(a) come from a morphism u': R -> b with f o u' = u on S and image eta.  *)
(* procouple_tangent_bijective says that Hom(R,k[eps]) -> D(k[eps]) is a     *)
(* bijection, morphisms that agree on S being identified. A hull is a        *)
(* pro-couple that is smooth along every surjective morphism of C_Lambda     *)
(* (small extensions suffice, Schlessinger's Remark (2.3) and                *)
(* SMALL_EXTENSION_FACTORIZATION) and bijective on tangent spaces; Theorem   *)
(* 2.11 constructs one from (H1)-(H3). This form avoids the inverse limit    *)
(* ring and Chevalley's lemma, which are needed only to compare a hull with  *)
(* a complete local ring R.                                                  *)
(*                                                                           *)
(* For a family kers of subgroups closed under intersections and under       *)
(* enlargement to subgroups (kernel_filter), kernel_procouple_smooth and     *)
(* kernel_procouple_tangent_bijective are the same notions for the           *)
(* subfunctor D_F = kernel_deformations G n kers: the class eta over b, or   *)
(* over k[eps], ranges over D_F. For all subgroups they are procouple_smooth *)
(* and procouple_tangent_bijective (KERNEL_PROCOUPLE_SMOOTH_SUBGROUPS,       *)
(* KERNEL_PROCOUPLE_TANGENT_BIJECTIVE_SUBGROUPS). The theorems below with    *)
(* names ending in _KERNELS are for D_F, and the D versions are their        *)
(* instances for all subgroups (KERNEL_DEFORMATIONS_SUBGROUPS,               *)
(* KERNEL_FILTER_SUBGROUPS). The pro-couple keeps its classes xi q in D, and *)
(* the _KERNELS theorems assume or give xi q IN D_F(S/J q) as well.          *)
(* ------------------------------------------------------------------------- *)

let deformation_procouple = new_definition
 `deformation_procouple (G:H group) n (k:K ring) rb (l:L ring,pl:L->K)
                        (s:V->bool) (J:num->((V->num)->L)->bool) xi <=>
        (!q. ring_ideal (powser_ring l s) (J q) /\
             J q SUBSET ring_kernel (powser_ring l s,k) (powser_residue pl) /\
             artinian_ring (quotient_ring (powser_ring l s) (J q)) /\
             J(SUC q) SUBSET J q) /\
        (!q. xi q IN deformations G n k rb
                       (quotient_ring (powser_ring l s) (J q))
                       (ring_quotient_lift (powser_ring l s) (J q)
                          (powser_residue pl))) /\
        (!q. deformations_map G n k rb
               (quotient_ring (powser_ring l s) (J(SUC q)))
               (quotient_ring (powser_ring l s) (J q))
               (ring_quotient_lift (powser_ring l s) (J q) (powser_residue pl))
               (ring_quotient_lift (powser_ring l s) (J(SUC q))
                  (ring_coset (powser_ring l s) (J q)))
               (xi(SUC q)) = xi q)`;;

(* ------------------------------------------------------------------------- *)
(* Functoriality of D on classes, and the levels of a pro-couple. D(f') D(f) *)
(* = D(f' o f) on the class of a lift (DEFORMATIONS_MAP_COMPOSE, from        *)
(* PUSHFORWARD_LIFT_COMPOSE), and D(f) depends only on the values of f on    *)
(* the carrier (DEFORMATIONS_MAP_RING_EQ, via PUSHFORWARD_MAP_RING_EQ). For  *)
(* an ideal j and a ring homomorphism u killing j, the map                   *)
(* ring_quotient_lift r j u induced on r/j is compatible with residue maps   *)
(* (RING_QUOTIENT_LIFT_RESIDUE). The quotients S/J q of a pro-couple are     *)
(* objects of C_Lambda (PROCOUPLE_QUOTIENTS), and the image D(u_q)(xi q) of  *)
(* a morphism u: S -> a that kills J q does not depend on q                  *)
(* (PROCOUPLE_DEFORMATIONS_MAP_SUC for one step, by the compatibility of the *)
(* classes xi q, and PROCOUPLE_DEFORMATIONS_MAP_LEVEL for any two levels).   *)
(* This is the map h_R(a) -> D(a) of Schlessinger, p. 210, "each u: R -> A   *)
(* factors through u_n: R/m^n -> A for some n".                              *)
(*                                                                           *)
(* For s SUBSET t and ideals j of powser_ring l s and j' of powser_ring l t  *)
(* with j SUBSET j' inside the maximal ideal, the inclusion induces a map of *)
(* quotients compatible with the residue maps (POWSER_QUOTIENT_INCLUSION).   *)
(* ------------------------------------------------------------------------- *)

let RING_QUOTIENT_LIFT_RESIDUE = prove
 (`!r (a:A ring) (k:K ring) j (u:R->A) p q.
        ring_homomorphism(r,a) u /\ ring_homomorphism(a,k) p /\
        ring_ideal r j /\ j SUBSET ring_kernel (r,a) u /\
        (!x. x IN ring_carrier r ==> p(u x) = q x)
        ==> ring_homomorphism(quotient_ring r j,a) (ring_quotient_lift r j u) /\
            ring_homomorphism(quotient_ring r j,k) (ring_quotient_lift r j q) /\
            (!x. x IN ring_carrier r
                 ==> ring_quotient_lift r j u (ring_coset r j x) = u x /\
                     ring_quotient_lift r j q (ring_coset r j x) = q x) /\
            (!y. y IN ring_carrier(quotient_ring r j)
                 ==> p(ring_quotient_lift r j u y) =
                     ring_quotient_lift r j q y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (q:R->K)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(p:A->K) o (u:R->A)` THEN
    ASM_SIMP_TAC[o_THM] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `a:A ring`; `j:R->bool`; `u:R->A`]
    RING_QUOTIENT_LIFT) THEN
  MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `j:R->bool`; `q:R->K`]
    RING_QUOTIENT_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x:R. x IN j ==> x IN ring_carrier r /\ (u:R->A) x = ring_0 a`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(j:R->bool) SUBSET ring_kernel (r,a) (u:R->A)` THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:R` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(x:R) IN j`)) THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP th (ASSUME
        `(x:R) IN ring_carrier r`))]) THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_0];
    STRIP_TAC] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ; FORALL_IN_GSPEC]);;

(* ------------------------------------------------------------------------- *)
(* The intersection step of Stacks 06SZ for D. Let b SUBSET j SUBSET t and b *)
(* SUBSET c SUBSET t be ideals of r, with r/b Artinian, t inside the kernel  *)
(* of the residue map and m_r t SUBSET b, so that t/b is a k-vector space.   *)
(* If classes eta over r/j and zeta' over r/c have the same image over r/t,  *)
(* then eta lifts to r/(j INTER c) (QUOTIENT_DEFORMATIONS_INTERSECTION). The *)
(* proof follows Stacks 06SZ but needs (H1) only for small extensions: c is  *)
(* first enlarged to c' with j INTER c' = j INTER c and t SUBSET j + c'      *)
(* (RING_IDEAL_ENLARGE_COMPLEMENT); along a chain c' = cc 0 SUBSET ...       *)
(* SUBSET cc N = t of small extensions                                       *)
(* (ARTINIAN_QUOTIENT_SMALL_EXTENSION_CHAIN), r/(j INTER cc m) is the fibre  *)
(* product of r/(j INTER cc (m+1)) and r/cc m over r/cc (m+1)                *)
(* (QUOTIENT_RING_FIBRE_PRODUCT), so descending induction on m lifts eta one *)
(* step at a time by DEFORMATIONS_FIBRE_PRODUCT_ONTO, moving the lift along  *)
(* the isomorphism (DEFORMATIONS_MAP_ISOMORPHISM). The helpers say that      *)
(* pushforward stays in D (DEFORMATIONS_MAP_IN) and composes                 *)
(* (DEFORMATIONS_MAP_COMPOSE_EQ; QUOTIENT_DEFORMATIONS_MAP_TRANS for r/c1 -> *)
(* r/c2 -> r/c3), that r/c -> r/c acts as the identity                       *)
(* (QUOTIENT_DEFORMATIONS_MAP_REFL), and that r/j has the residue map        *)
(* induced by that of r (RESIDUE_MAP_QUOTIENT). With the descending chain    *)
(* condition this gives the smallest ideal through which a class over r/t    *)
(* lifts (QUOTIENT_DEFORMATIONS_LEAST_LIFT_IDEAL), which is the choice of J  *)
(* (q+1) in Schlessinger's construction.                                     *)
(*                                                                           *)
(* The lift can be chosen so that its image over r/c' is that of zeta',      *)
(* which QUOTIENT_DEFORMATIONS_INTERSECTION records; for a kernel filter the *)
(* lift of two classes of D_F is then in D_F, by KERNEL_DEFORMATIONS_JOINT   *)
(* along r/(j INTER c') -> r/j, r/c'                                         *)
(* (QUOTIENT_DEFORMATIONS_INTERSECTION_KERNELS), and the least ideal for     *)
(* lifts in D_F exists in the same way                                       *)
(* (QUOTIENT_DEFORMATIONS_LEAST_LIFT_IDEAL_KERNELS, whose instance for all   *)
(* subgroups is the D version). QUOTIENT_RING_LIFT_COSET_RESIDUE collects    *)
(* the maps between quotient rings used here.                                *)
(* ------------------------------------------------------------------------- *)

let RESIDUE_MAP_QUOTIENT = prove
 (`!r (k:K ring) (p:R->K) j.
        residue_map (r,k) p /\ ring_ideal r j /\ j SUBSET ring_kernel (r,k) p
        ==> residue_map (quotient_ring r j,k) (ring_quotient_lift r j p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `p:R->K`] RESIDUE_MAP_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[residue_map; ring_epimorphism] o
    check (fun th -> concl th = `residue_map (r:R ring,k:K ring) p`)) THEN
  MP_TAC(ISPECL [`r:R ring`; `k:K ring`; `j:R->bool`; `p:R->K`]
    RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(j:R->bool) SUBSET ring_kernel (r,k) (p:R->K)` THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[];
    STRIP_TAC] THEN
  REWRITE_TAC[RESIDUE_MAP_EQ_FIELD; ring_epimorphism] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `ring_carrier (k:K ring)`)) THEN
    MATCH_MP_TAC IMAGE_EQ THEN ASM_SIMP_TAC[o_THM];
    REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:R` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:R ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]]);;

(* ------------------------------------------------------------------------- *)
(* First-order data, the ring (Schlessinger, proof of Theorem 2.11 (1), p.   *)
(* 213, where R2 = S/(m^2 + t_Lambda S) is k[eps] x_k ... x_k k[eps]; Stacks *)
(* 06IW, Step 2, where S/J2 = k[V]). first_order_ring k s is the trivial     *)
(* extension k[V] of k by the free module V = k^(s). Its maximal ideal 0 x V *)
(* has square zero, so k[V] is complete for it (FIRST_ORDER_RING), and the   *)
(* evaluations of POWSER_MORPHISM_EXTEND exist for complete targets          *)
(* (POWSER_MORPHISM_EXTEND_COMPLETE).                                        *)
(*                                                                           *)
(* first_order_morphism sends the variable v to (0,e_v), and it maps S onto  *)
(* k[V] (FIRST_ORDER_MORPHISM). For a: s -> k, first_order_tangent k s a:    *)
(* k[V] -> k[eps], (x,m) |-> (x,sum_v a_v m_v), is a ring map over l         *)
(* (FIRST_ORDER_TANGENT), and every morphism u: S -> k[eps] is               *)
(* first_order_tangent at a_v = SND(u x_v) composed with                     *)
(* first_order_morphism (FIRST_ORDER_TANGENT_FACTOR, by POWSER_MORPHISM_EQ). *)
(* ------------------------------------------------------------------------- *)

let first_order_ring = new_definition
 `first_order_ring (k:K ring) (s:V->bool) =
        trivial_extension_ring k (free_module k s)`;;

let FIRST_ORDER_RING = prove
 (`!l k (pl:L->K) (s:V->bool).
        residue_map (l,k) pl
        ==> ring_carrier(first_order_ring k s) =
              ring_carrier k CROSS group_carrier(FST(free_module k s)) /\
            ring_0(first_order_ring k s) =
              (ring_0 k,group_id(FST(free_module k s))) /\
            ring_1(first_order_ring k s) =
              (ring_1 k,group_id(FST(free_module k s))) /\
            (!x m y p. ring_add(first_order_ring k s) (x,m) (y,p) =
                       (ring_add k x y,group_mul (FST(free_module k s)) m p)) /\
            (!x m y p. ring_mul(first_order_ring k s) (x,m) (y,p) =
                       (ring_mul k x y,
                        group_mul (FST(free_module k s))
                          (SND(free_module k s) x p)
                          (SND(free_module k s) y m))) /\
            ring_homomorphism(first_order_ring k s,k) FST /\
            ring_homomorphism(l,first_order_ring k s)
              (\c. pl c,group_id(FST(free_module k s))) /\
            ring_kernel (first_order_ring k s,k) FST =
              {(ring_0 k,m) | m | m IN group_carrier(FST(free_module k s))} /\
            ideal_pow (first_order_ring k s)
              (ring_kernel (first_order_ring k s,k) FST) 2 =
              {ring_0(first_order_ring k s)} /\
            adically_complete (first_order_ring k s)
              (ring_kernel (first_order_ring k s,k) FST)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[residue_map; ring_epimorphism])
    THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:V->bool)`]
    TRIVIAL_EXTENSION_RING) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; GSYM first_order_ring] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(first_order_ring k s,k:K ring) (FST:K#(V->K)->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[first_order_ring] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST THEN
    REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel (first_order_ring k s,k:K ring) (FST:K#(V->K)->K) =
    {(ring_0 k,m) | m | m IN group_carrier(FST(free_module k (s:V->bool)))}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; FORALL_PAIR_THM;
                    IN_CROSS; PAIR_EQ] THEN
    REPEAT GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `p2:V->K` THEN ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (first_order_ring k s)
      (ring_kernel (first_order_ring k s,k:K ring) (FST:K#(V->K)->K))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_pow (first_order_ring k s)
      (ring_kernel (first_order_ring k s,k:K ring) (FST:K#(V->K)->K)) 2 =
    {ring_0(first_order_ring k (s:V->bool))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[num_CONV `2:num`; IDEAL_POW_SUC] THEN
      ASM_SIMP_TAC[IDEAL_POW_1] THEN MATCH_MP_TAC IDEAL_PROD_MINIMAL THEN
      CONJ_TAC THENL
       [MP_TAC(ISPEC `first_order_ring (k:K ring) (s:V->bool)` RING_IDEAL_0)
        THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
        is_comb(lhs(concl th)) &&
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ring_kernel")) (lhs(concl th))))
      THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `m:V->K` THEN DISCH_TAC THEN
      X_GEN_TAC `m':V->K` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[IN_SING; PAIR_EQ] THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) (s:V->bool))`;
                     `SND(free_module (k:K ring) (s:V->bool))`] MODULE_0_SMUL)
                       THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_0] THEN
      MATCH_MP_TAC GROUP_MUL_LID THEN REWRITE_TAC[GROUP_ID];
      REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adically_complete (first_order_ring k s)
      (ring_kernel (first_order_ring k s,k:K ring) (FST:K#(V->K)->K))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADICALLY_COMPLETE_NILPOTENT THEN EXISTS_TAC `2:num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,first_order_ring k s)
      (\c. (pl:L->K) c,group_id(FST(free_module k (s:V->bool))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\c. (pl:L->K) c,group_id(FST(free_module k (s:V->bool)))) =
      (\x:K. x,group_id(FST(free_module (k:K ring) s))) o pl`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k:K ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[first_order_ring] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_INCLUSION THEN
    REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let first_order_tangent = new_definition
 `first_order_tangent (k:K ring) (s:V->bool) (a:V->K) =
        \x:K#(V->K). FST x,ring_sum k s (\v. ring_mul k (a v) (SND x v))`;;

let FIRST_ORDER_TANGENT = prove
 (`!l k (pl:L->K) (s:V->bool) a.
        residue_map (l,k) pl /\ FINITE s /\
        (!v. v IN s ==> a v IN ring_carrier k)
        ==> ring_homomorphism(first_order_ring k s,dual_numbers_ring k)
              (first_order_tangent k s a) /\
            (!c. c IN ring_carrier l
                 ==> first_order_tangent k s a
                       (pl c,group_id(FST(free_module k s))) =
                     (pl c,ring_0 k)) /\
            (!x. FST(first_order_tangent k s a x) = FST x) /\
            (!v. v IN s
                 ==> first_order_tangent k s a
                       (ring_0 k,free_module_basis k s v) = (ring_0 k,a v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `s:V->bool` o
    MATCH_MP FIRST_ORDER_RING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RESIDUE_MAP_FIELD) THEN
  SUBGOAL_THEN
   `!m. m IN group_carrier(FST(free_module k (s:V->bool)))
        ==> !v. v IN s ==> (m:V->K) v IN ring_carrier k`
  ASSUME_TAC THENL
   [SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[first_order_tangent] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `k:K ring` DUAL_NUMBERS_RING) THEN STRIP_TAC THEN
      REWRITE_TAC[RING_HOMOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      REWRITE_TAC[PAIR_EQ] THEN
      SUBGOAL_THEN
       `!m p. m IN group_carrier(FST(free_module k (s:V->bool))) /\
              p IN group_carrier(FST(free_module k s))
              ==> ring_sum k s (\v. ring_mul k ((a:V->K) v)
                    (group_mul (FST(free_module k s)) m p v)) =
                  ring_add k (ring_sum k s (\v. ring_mul k (a v) (m v)))
                             (ring_sum k s (\v. ring_mul k (a v) (p v)))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM RING_SUM_ADD; RING_MUL] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN
        ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; RING_ADD_LDISTRIB];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_SUM];
        MATCH_MP_TAC RING_SUM_EQ_0 THEN
          REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION] THEN
          ASM_SIMP_TAC[RING_MUL_RZERO];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`x:K`; `m:V->K`; `y:K`; `p:V->K`] THEN STRIP_TAC
          THEN
          SUBGOAL_THEN
           `SND(free_module k (s:V->bool)) (x:K) (p:V->K) IN
            group_carrier(FST(free_module k s)) /\
            SND(free_module k s) (y:K) (m:V->K) IN
              group_carrier(FST(free_module k s))`
          STRIP_ASSUME_TAC THENL
           [MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) (s:V->
             bool))`;
                           `SND(free_module (k:K ring) (s:V->bool))`]
                             MODULE_SMUL) THEN
            REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_TAC THEN
            CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN
        SUBGOAL_THEN
           `ring_sum k s (\v. ring_mul k ((a:V->K) v)
               (SND(free_module k (s:V->bool)) (x:K) (p:V->K) v)) =
            ring_mul k x (ring_sum k s (\v. ring_mul k (a v) (p v))) /\
            ring_sum k s (\v. ring_mul k ((a:V->K) v)
               (SND(free_module k (s:V->bool)) (y:K) (m:V->K) v)) =
            ring_mul k y (ring_sum k s (\v. ring_mul k (a v) (m v)))`
          (fun th -> REWRITE_TAC[th]) THEN
          CONJ_TAC THEN ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN
          ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION] THEN
          REPEAT STRIP_TAC THEN MATCH_MP_TAC(RING_RULE
           `(a:K) IN ring_carrier r /\ b IN ring_carrier r /\ c IN ring_carrier
             r
            ==> ring_mul r a (ring_mul r b c) = ring_mul r b (ring_mul r a c)`)
              THEN
          ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    REPEAT STRIP_TAC THEN REWRITE_TAC[PAIR_EQ; free_module_basis] THEN
    REWRITE_TAC[RESTRICTION] THEN
    SIMP_TAC[COND_RAND; RING_MUL_RID; RING_MUL_RZERO] THEN
    ASM_SIMP_TAC[RING_SUM_DELTA] THEN
    MP_TAC(ISPECL [`k:K ring`;
        `\w:V. if w = v then ring_mul k ((a:V->K) v) (ring_1 k)
               else ring_mul k (a w) (ring_0 k)`;
        `\w:V. if w = v then (a:V->K) v else ring_0 k`; `s:V->bool`]
        RING_SUM_EQ) THEN
      ANTS_TAC THENL
       [X_GEN_TAC `w:V` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUM_DELTA]]]);;

(* ------------------------------------------------------------------------- *)
(* First-order data, the universal lift (Schlessinger, proof of Theorem 2.11 *)
(* (1), p. 213: by (H2) there is xi_2 in F(R2) inducing a bijection between  *)
(* t_R2 = Hom(R2,k[eps]) and t_F; for deformations of rb it can be written   *)
(* down). For crossed homomorphisms c_v, v IN s, first_order_lift n k s rb c *)
(* is the lift over k[V] with FST part rb whose slice at v is the tangent    *)
(* lift of c_v (FIRST_ORDER_LIFT_SLICES); the slice is the image under the   *)
(* ring map k[V] -> k[eps], x |-> (FST x,SND x v) (FIRST_ORDER_RING_SLICE).  *)
(* A vector over k[V] is determined by its FST part and its slices           *)
(* (FIRST_ORDER_VECTOR_EQ, with FIRST_ORDER_RING_CARRIER), so                *)
(* first_order_lift is a deformation lift                                    *)
(* (FIRST_ORDER_LIFT_DEFORMATION_LIFT).                                      *)
(*                                                                           *)
(* tangent_combination n k G s c a is g |-> sum_v a_v c_v(g)                 *)
(* (TANGENT_COMBINATION: each value is k-linear, computed coordinatewise),   *)
(* and the pushforward of first_order_lift along first_order_tangent k s a   *)
(* is the tangent lift of tangent_combination n k G s c a                    *)
(* (FIRST_ORDER_LIFT_PUSHFORWARD, checked on the basis vectors).             *)
(*                                                                           *)
(* An element of the kernel of rb that lies in the kernels of all the        *)
(* tangent lifts of the c_v lies in the kernel of first_order_lift           *)
(* (FIRST_ORDER_LIFT_KERNEL, by FIRST_ORDER_VECTOR_EQ). A family kers as in  *)
(* kernel_filter contains the intersection of a member with finitely many    *)
(* members (KERNEL_FILTER_INTERS).                                           *)
(* ------------------------------------------------------------------------- *)

let first_order_lift = new_definition
 `first_order_lift n (k:K ring) (s:V->bool) (rb:H->(num->K)->num->K)
                   (c:V->H->(num->K)->num->K) =
        \g z. RESTRICTION {i:num | i < n}
               (\i. rb g (RESTRICTION {i | i < n} (FST o z)) i,
                    RESTRICTION s
                     (\v. group_mul (FST(free_module k {i | i < n}))
                            (rb g (RESTRICTION {i | i < n} (\j. SND(z j) v)))
                            (c v g (rb g (RESTRICTION {i | i < n} (FST o z))))
                          i))`;;

let FIRST_ORDER_LIFT_SLICES = prove
 (`!n (k:K ring) (s:V->bool) rb (c:V->H->(num->K)->num->K) g z.
        residue_vector n FST (first_order_lift n k s rb c g z) =
        RESTRICTION {i:num | i < n}
          (rb g (residue_vector n FST (z:num->K#(V->K)))) /\
        !v. v IN s
            ==> residue_vector n (\x:K#(V->K). FST x,SND x v)
                  (first_order_lift n k s rb c g z) =
                tangent_lift n k rb (c v) g
                  (residue_vector n (\x:K#(V->K). FST x,SND x v) z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[residue_vector; first_order_lift; tangent_lift; dual_vector] THEN
  SUBGOAL_THEN
   `!v. RESTRICTION {i:num | i < n}
          (FST o RESTRICTION {i | i < n}
                   ((\x:K#(V->K). FST x,SND x v) o (z:num->K#(V->K)))) =
        RESTRICTION {i | i < n} (FST o z) /\
        RESTRICTION {i:num | i < n}
          (SND o RESTRICTION {i | i < n}
                   ((\x:K#(V->K). FST x,SND x v) o (z:num->K#(V->K)))) =
        RESTRICTION {i | i < n} (\j. SND(z j) v)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION; o_THM; RESTRICTION] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; o_THM; RESTRICTION] THEN
  SIMP_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[]);;

let FIRST_ORDER_RING_CARRIER = prove
 (`!(k:K ring) (s:V->bool).
        ring_carrier(first_order_ring k s) =
        ring_carrier k CROSS group_carrier(FST(free_module k s))`,
  SIMP_TAC[first_order_ring; TRIVIAL_EXTENSION_RING; MODULE_FREE_MODULE]);;

let FIRST_ORDER_VECTOR_EQ = prove
 (`!n (k:K ring) (s:V->bool) w w'.
        w IN group_carrier(FST(free_module (first_order_ring k s)
                                 {i:num | i < n})) /\
        w' IN group_carrier(FST(free_module (first_order_ring k s)
                                  {i | i < n})) /\
        residue_vector n FST w = residue_vector n FST w' /\
        (!v. v IN s
             ==> residue_vector n (\x:K#(V->K). FST x,SND x v) w =
                 residue_vector n (\x:K#(V->K). FST x,SND x v) w')
        ==> w = w'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; FIRST_ORDER_RING_CARRIER;
              residue_vector; RESTRICTION_EXTENSION; o_THM; IN_CROSS_FST_SND;
              EXTENSIONAL] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `(i:num) IN {i:num | i < n}` THENL
   
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
      ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[PAIR_EQ] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:V` THEN
      ASM_CASES_TAC `(v:V) IN s` THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (fun th ->
          is_forall(concl th) &&
          fst(dest_var(fst(dest_forall(concl th)))) = "v")) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
        SIMP_TAC[];
        ASM_SIMP_TAC[]];
    RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN ASM_SIMP_TAC[]]);;

let FIRST_ORDER_RING_SLICE = prove
 (`!(k:K ring) (s:V->bool) v.
        v IN s
        ==> ring_homomorphism(first_order_ring k s,dual_numbers_ring k)
              (\x:K#(V->K). FST x,SND x v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) (s:V->bool)`]
    TRIVIAL_EXTENSION_RING) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; GSYM first_order_ring] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:K ring` DUAL_NUMBERS_RING) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  FORALL_PAIR_THM; IN_CROSS] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; CARRIER_FREE_MODULE;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[PAIR_EQ] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_ADD_SYM]);;

let FIRST_ORDER_LIFT_DEFORMATION_LIFT = prove
 (`!(G:H group) n (k:K ring) (s:V->bool) rb (c:V->H->(num->K)->num->K).
        FINITE s /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        (!v. v IN s
             ==> c v IN crossed_homomorphisms G
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i | i < n}) rb rb))
        ==> deformation_lift G n k rb (first_order_ring k s) FST
              (first_order_lift n k s rb c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> group_module (dual_numbers_ring k) (G:H group)
              (free_module (dual_numbers_ring k) {i:num | i < n})
              (tangent_lift n k (rb:H->(num->K)->num->K)
                 ((c:V->H->(num->K)->num->K) v))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`;
                   `rb:H->(num->K)->num->K`;
                   `(c:V->H->(num->K)->num->K) v`]
      TANGENT_LIFT_DEFORMATION_LIFT) THEN
    ASM_SIMP_TAC[deformation_lift];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> (!g x. g IN group_carrier G /\
                   x IN group_carrier(FST(free_module (dual_numbers_ring k)
                                            {i:num | i < n}))
                   ==> tangent_lift n k (rb:H->(num->K)->num->K)
                         ((c:V->H->(num->K)->num->K) v) g x IN
                       group_carrier(FST(free_module (dual_numbers_ring k)
                                           {i | i < n}))) /\
            (!x. x IN group_carrier(FST(free_module (dual_numbers_ring k)
                                          {i:num | i < n}))
                 ==> tangent_lift n k rb (c v) (group_id G) x = x) /\
            (!g h x. g IN group_carrier G /\ h IN group_carrier G /\
                     x IN group_carrier(FST(free_module (dual_numbers_ring k)
                                              {i:num | i < n}))
                     ==> tangent_lift n k rb (c v) (group_mul G g h) x =
                         tangent_lift n k rb (c v) g
                           (tangent_lift n k rb (c v) h x)) /\
            (!g x y. g IN group_carrier G /\
                     x IN group_carrier(FST(free_module (dual_numbers_ring k)
                                              {i:num | i < n})) /\
                     y IN group_carrier(FST(free_module (dual_numbers_ring k)
                                              {i:num | i < n}))
                     ==> tangent_lift n k rb (c v) g
                           (group_mul (FST(free_module (dual_numbers_ring k)
                                             {i:num | i < n})) x y) =
                         group_mul (FST(free_module (dual_numbers_ring k)
                                          {i:num | i < n}))
                           (tangent_lift n k rb (c v) g x)
                           (tangent_lift n k rb (c v) g y)) /\
            (!g a x. g IN group_carrier G /\
                     a IN ring_carrier(dual_numbers_ring k) /\
                     x IN group_carrier(FST(free_module (dual_numbers_ring k)
                                              {i:num | i < n}))
                     ==> tangent_lift n k rb (c v) g
                           (SND(free_module (dual_numbers_ring k)
                                  {i:num | i < n}) a x) =
                         SND(free_module (dual_numbers_ring k)
                               {i:num | i < n}) a
                           (tangent_lift n k rb (c v) g x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "tangent_lift")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(first_order_ring k s,k:K ring)
                  (FST:K#(V->K)->K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[first_order_ring] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST THEN
    REWRITE_TAC[MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `first_order_ring (k:K ring) (s:V->bool)`; `k:K ring`;
                 `FST:K#(V->K)->K`] RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN;
    GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST; SND] o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> (!x. x IN group_carrier(FST(free_module (first_order_ring k s)
                                          {i:num | i < n}))
                 ==> residue_vector n (\x:K#(V->K). FST x,SND x v) x IN
                     group_carrier(FST(free_module (dual_numbers_ring k)
                                         {i | i < n}))) /\
            (!x y. x IN group_carrier(FST(free_module (first_order_ring k s)
                                            {i:num | i < n})) /\
                   y IN group_carrier(FST(free_module (first_order_ring k s)
                                            {i:num | i < n}))
                   ==> residue_vector n (\x:K#(V->K). FST x,SND x v)
                         (group_mul (FST(free_module (first_order_ring k s)
                                           {i:num | i < n})) x y) =
                       group_mul (FST(free_module (dual_numbers_ring k)
                                        {i | i < n}))
                         (residue_vector n (\x:K#(V->K). FST x,SND x v) x)
                         (residue_vector n (\x:K#(V->K). FST x,SND x v) y)) /\
            (!a x. a IN ring_carrier(first_order_ring k s) /\
                   x IN group_carrier(FST(free_module (first_order_ring k s)
                                            {i:num | i < n}))
                   ==> residue_vector n (\x:K#(V->K). FST x,SND x v)
                         (SND(free_module (first_order_ring k s)
                                {i:num | i < n}) a x) =
                       SND(free_module (dual_numbers_ring k) {i | i < n})
                         (FST a,SND a v)
                         (residue_vector n (\x:K#(V->K). FST x,SND x v) x))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`n:num`; `first_order_ring (k:K ring) (s:V->bool)`;
                   `dual_numbers_ring(k:K ring)`;
                   `\x:K#(V->K). FST x,SND x v`]
      RESIDUE_VECTOR_RING_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[FIRST_ORDER_RING_SLICE] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[MODULE_HOMOMORPHISM_GEN;
      GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; FST; SND] o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v g. v IN s /\ g IN group_carrier G
          ==> module_homomorphism k
                (free_module k {i:num | i < n},free_module k {i | i < n})
                ((c:V->H->(num->K)->num->K) v g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN; MODULE_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier(FST(free_module (first_order_ring k s)
                                  {i:num | i < n}))
        ==> !v. v IN s
                ==> RESTRICTION {i:num | i < n} (\j. SND((z:num->K#(V->K)) j) v)
                    IN group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; FIRST_ORDER_RING_CARRIER;
                IN_CROSS_FST_SND] THEN
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier G /\
          z IN group_carrier(FST(free_module (first_order_ring k s)
                                   {i:num | i < n}))
          ==> first_order_lift n k s (rb:H->(num->K)->num->K)
                (c:V->H->(num->K)->num->K) g z IN
              group_carrier(FST(free_module (first_order_ring k s)
                                  {i | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `residue_vector n FST (z:num->K#(V->K)) IN
      group_carrier(FST(free_module k {i:num | i < n}))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `z0 = residue_vector n FST (z:num->K#(V->K))` THEN
    REWRITE_TAC[first_order_lift] THEN
    ASM_REWRITE_TAC[GSYM residue_vector] THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; FIRST_ORDER_RING_CARRIER;
                IN_CROSS_FST_SND] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `(rb:H->(num->K)->num->K) g z0 IN
          group_carrier(FST(free_module k {i:num | i < n}))`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
        REPEAT CONJ_TAC THENL
         [REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL];
          X_GEN_TAC `v:V` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
          SUBGOAL_THEN
           `group_mul (FST(free_module k {i:num | i < n}))
              ((rb:H->(num->K)->num->K) g
                 (RESTRICTION {i | i < n} (\j. SND((z:num->K#(V->K)) j) v)))
              ((c:V->H->(num->K)->num->K) v g (rb g z0)) IN
            group_carrier(FST(free_module k {i | i < n}))`
          MP_TAC THENL
           [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
             [ASM_SIMP_TAC[];
              MP_TAC(ISPECL [`k:K ring`;
                             `free_module (k:K ring) {i:num | i < n}`;
                             `free_module (k:K ring) {i:num | i < n}`;
                             `(c:V->H->(num->K)->num->K) v g`]
                MODULE_HOMOMORPHISM_IN_CARRIER) THEN
              ASM_SIMP_TAC[]];
            REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
            ASM_SIMP_TAC[]];
          MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:V->bool` THEN
          ASM_REWRITE_TAC[] THEN SET_TAC[]]];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < n}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier G /\
          z IN group_carrier(FST(free_module (first_order_ring k s)
                                   {i:num | i < n}))
          ==> residue_vector n FST
                (first_order_lift n k s (rb:H->(num->K)->num->K)
                   (c:V->H->(num->K)->num->K) g z) =
              rb g (residue_vector n FST z) /\
              !v. v IN s
                  ==> residue_vector n (\x:K#(V->K). FST x,SND x v)
                        (first_order_lift n k s rb c g z) =
                      tangent_lift n k rb (c v) g
                        (residue_vector n (\x:K#(V->K). FST x,SND x v) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FIRST_ORDER_LIFT_SLICES] THEN
    REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    SUBGOAL_THEN
     `(rb:H->(num->K)->num->K) g (residue_vector n FST (z:num->K#(V->K))) IN
      group_carrier(FST(free_module k {i:num | i < n}))`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[deformation_lift; group_module; group_action; MODULE_FREE_MODULE;
              MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FIRST_ORDER_VECTOR_EQ THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `k:K ring`; `s:V->bool`] THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL; GROUP_INV] THEN
  SUBGOAL_THEN
   `FST(a:K#(V->K)) IN ring_carrier k /\
    (!v. v IN s ==> (FST a,SND a v) IN ring_carrier(dual_numbers_ring k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(a:K#(V->K)) IN ring_carrier(first_order_ring k s)` THEN
    REWRITE_TAC[FIRST_ORDER_RING_CARRIER; IN_CROSS_FST_SND; DUAL_NUMBERS_RING;
                IN_CROSS; CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(free_module (first_order_ring k s) {i:num | i < n}) a x IN
    group_carrier(FST(free_module (first_order_ring k (s:V->bool))
                        {i | i < n})) /\
    SND(free_module (first_order_ring k s) {i:num | i < n}) a
      (first_order_lift n k s (rb:H->(num->K)->num->K)
         (c:V->H->(num->K)->num->K) g x) IN
    group_carrier(FST(free_module (first_order_ring k (s:V->bool))
                        {i | i < n}))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`first_order_ring (k:K ring) (s:V->bool)`;
                   `FST(free_module (first_order_ring (k:K ring) (s:V->bool))
                          {i:num | i < n})`;
                   `SND(free_module (first_order_ring (k:K ring) (s:V->bool))
                          {i:num | i < n})`] MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_TAC THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let tangent_combination = new_definition
 `tangent_combination n (k:K ring) (G:H group) (s:V->bool)
                      (c:V->H->(num->K)->num->K) (a:V->K) =
        RESTRICTION (group_carrier G)
         (\g. RESTRICTION (group_carrier(FST(free_module k {i:num | i < n})))
               (\y. group_sum (FST(free_module k {i | i < n})) s
                      (\v. SND(free_module k {i | i < n}) (a v) (c v g y))))`;;

let TANGENT_COMBINATION = prove
 (`!(G:H group) n (k:K ring) (s:V->bool) (c:V->H->(num->K)->num->K) a g.
        FINITE s /\ g IN group_carrier G /\
        (!v. v IN s
             ==> module_homomorphism k
                   (free_module k {i:num | i < n},free_module k {i | i < n})
                   (c v g)) /\
        (!v. v IN s ==> a v IN ring_carrier k)
        ==> module_homomorphism k
              (free_module k {i:num | i < n},free_module k {i | i < n})
              (tangent_combination n k G s c a g) /\
            (!y i. y IN group_carrier(FST(free_module k {i:num | i < n})) /\
                   i < n
                   ==> tangent_combination n k G s c a g y i =
                       ring_sum k s (\v. ring_mul k (a v) (c v g y i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `{i:num | i < n}`] MODULE_FREE_MODULE) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abelian_group(FST(free_module (k:K ring) {i:num | i < n}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring)
       {i:num | i < n})`; `SND(free_module (k:K ring) {i:num | i < n})`]
       MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v y. v IN s /\ y IN group_carrier(FST(free_module k {i:num | i < n}))
          ==> SND(free_module k {i | i < n}) ((a:V->K) v)
                ((c:V->H->(num->K)->num->K) v g y) IN
              group_carrier(FST(free_module k {i:num | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`;
                   `(c:V->H->(num->K)->num->K) v g`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET s
            ==> module_homomorphism k
                  (free_module k {i:num | i < n},free_module k {i | i < n})
                  (\y. group_sum (FST(free_module k {i | i < n})) t
                         (\v. SND(free_module k {i | i < n}) ((a:V->K) v)
                                ((c:V->H->(num->K)->num->K) v g y)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_ZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:V`; `t:V->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`;
                   `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`;
                   `\y. group_mul (FST(free_module k {i:num | i < n}))
                          (SND(free_module k {i | i < n}) ((a:V->K) x)
                             ((c:V->H->(num->K)->num->K) x g y))
                          (group_sum (FST(free_module k {i | i < n})) t
                             (\v. SND(free_module k {i | i < n}) (a v)
                                    (c v g y)))`;
                   `\y. group_sum (FST(free_module k {i:num | i < n}))
                          ((x:V) INSERT t)
                          (\v. SND(free_module k {i | i < n}) ((a:V->K) v)
                                 ((c:V->H->(num->K)->num->K) v g y))`]
      MODULE_HOMOMORPHISM_EQ) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring)
         {i:num | i < n})`; `SND(free_module (k:K ring) {i:num | i < n})`;
         `FST(free_module (k:K ring) {i:num | i < n})`;
         `SND(free_module (k:K ring) {i:num | i < n})`]
         MODULE_HOMOMORPHISM_GROUP_MUL) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] MODULE_HOMOMORPHISM_COMPOSE) THEN
      EXISTS_TAC `free_module (k:K ring) {i:num | i < n}` THEN
      ASM_SIMP_TAC[ETA_AX] THEN
      MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                     `SND(free_module (k:K ring) {i:num | i < n})`;
                     `(a:V->K) x`] MODULE_HOMOMORPHISM_SCALAR) THEN
      ASM_SIMP_TAC[PAIR];
      X_GEN_TAC `y:num->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`FST(free_module (k:K ring) {i:num | i < n})`; `x:V`;
                     `t:V->bool`;
                     `\v. SND(free_module k {i:num | i < n}) ((a:V->K) v)
                            ((c:V->H->(num->K)->num->K) v g y)`]
        ABELIAN_GROUP_SUM_CLAUSES) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`;
                   `FST(free_module (k:K ring) {i:num | i < n})`;
                   `SND(free_module (k:K ring) {i:num | i < n})`;
                   `\y. group_sum (FST(free_module k {i:num | i < n})) s
                          (\v. SND(free_module k {i | i < n}) ((a:V->K) v)
                                 ((c:V->H->(num->K)->num->K) v g y))`;
                   `tangent_combination n (k:K ring) (G:H group) (s:V->bool)
                      (c:V->H->(num->K)->num->K) (a:V->K) g`]
      MODULE_HOMOMORPHISM_EQ) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBSET_REFL; tangent_combination; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`y:num->K`; `i:num`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[tangent_combination; RESTRICTION] THEN
    MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. ring_additive_group(k:K ring)`;
                   `s:V->bool`;
                   `\v. SND(free_module k {i:num | i < n}) ((a:V->K) v)
                          ((c:V->H->(num->K)->num->K) v g y)`;
                   `i:num`] GROUP_SUM_SUM_GROUP_COMPONENT) THEN
    SUBGOAL_THEN
     `sum_group {i:num | i < n} (\i. ring_additive_group(k:K ring)) =
      FST(free_module k {i | i < n})`
    SUBST1_TAC THENL [REWRITE_TAC[FREE_MODULE]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_RING_ADDITIVE_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE; RESTRICTION; IN_ELIM_THM]]);;


let FIRST_ORDER_LIFT_PUSHFORWARD = prove
 (`!l k (pl:L->K) (s:V->bool) (G:H group) n rb
    (c:V->H->(num->K)->num->K) a g z.
        residue_map (l,k) pl /\ FINITE s /\
        group_module k G (free_module k {i:num | i < n}) rb /\
        (!v. v IN s
             ==> c v IN crossed_homomorphisms G
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i | i < n}) rb rb)) /\
        (!v. v IN s ==> a v IN ring_carrier k) /\
        g IN group_carrier G /\
        z IN group_carrier(FST(free_module (dual_numbers_ring k)
                                 {i:num | i < n}))
        ==> pushforward_lift n (first_order_ring k s) (dual_numbers_ring k)
              (first_order_tangent k s a) (first_order_lift n k s rb c) g z =
            tangent_lift n k rb (tangent_combination n k G s c a) g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `s:V->bool`; `a:V->K`]
    FIRST_ORDER_TANGENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `k:K ring`; `pl:L->K`; `s:V->bool`]
    FIRST_ORDER_RING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `s:V->bool`;
                 `rb:H->(num->K)->num->K`; `c:V->H->(num->K)->num->K`]
    FIRST_ORDER_LIFT_DEFORMATION_LIFT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[deformation_lift; group_module] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `module_homomorphism k
      (free_module k {i:num | i < n},free_module k {i | i < n})
      ((rb:H->(num->K)->num->K) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_module] o check (fun th ->
      can (find_term ((=) `rb:H->(num->K)->num->K`)) (concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_module")) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> module_homomorphism k
              (free_module k {i:num | i < n},free_module k {i | i < n})
              ((c:V->H->(num->K)->num->K) v g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "crossed_homomorphisms")) (concl th))) THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[HOM_MODULE_GEN; MODULE_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:H group`; `n:num`; `k:K ring`; `s:V->bool`;
                 `c:V->H->(num->K)->num->K`; `a:V->K`; `g:H`]
    TANGENT_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[pushforward_lift; TANGENT_LIFT_DUAL_MAP] THEN
  MP_TAC(ISPECL [`dual_numbers_ring(k:K ring)`; `{i:num | i < n}`;
                 `free_module (dual_numbers_ring(k:K ring)) {i:num | i < n}`;
                 `pushforward_map n (first_order_ring k s)
                    (dual_numbers_ring k) (first_order_tangent k s a)
                    (first_order_lift n (k:K ring) (s:V->bool) rb
                       (c:V->H->(num->K)->num->K) (g:H))`;
                 `dual_map n (k:K ring) ((rb:H->(num->K)->num->K) g)
                    (tangent_combination n k (G:H group) (s:V->bool)
                       (c:V->H->(num->K)->num->K) a g o rb g)`]
    MODULE_HOMOMORPHISM_FREE_MODULE_EQ) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`n:num`; `first_order_ring (k:K ring) (s:V->bool)`;
                 `dual_numbers_ring(k:K ring)`;
                 `first_order_tangent (k:K ring) (s:V->bool) a`;
                 `first_order_lift n (k:K ring) (s:V->bool) rb
                    (c:V->H->(num->K)->num->K) (g:H)`]
    PUSHFORWARD_MAP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_DUAL_MAP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (k:K ring) {i:num | i < n}` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `free_module_basis (dual_numbers_ring k) {i:num | i < n} j =
    dual_vector n (free_module_basis (k:K ring) {i | i < n} j)
      (group_id(FST(free_module k {i | i < n})))`
  SUBST1_TAC THENL
   [REWRITE_TAC[free_module_basis; dual_vector; FREE_MODULE_OPERATIONS;
                DUAL_NUMBERS_RING; FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_module_basis (k:K ring) {i:num | i < n} j IN
    group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_MODULE_BASIS_IN_FREE_MODULE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DUAL_MAP_DUAL_VECTOR; GROUP_ID; o_THM] THEN
  SUBGOAL_THEN
   `(rb:H->(num->K)->num->K) g
      (free_module_basis (k:K ring) {i:num | i < n} j) IN
    group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tangent_combination n (k:K ring) (G:H group) (s:V->bool)
      (c:V->H->(num->K)->num->K) a g
      ((rb:H->(num->K)->num->K) g (free_module_basis k {i:num | i < n} j)) IN
    group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`;
                   `tangent_combination n (k:K ring) (G:H group) (s:V->bool)
                      (c:V->H->(num->K)->num->K) a g`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID] THEN
  SUBGOAL_THEN
   `RESTRICTION {i:num | i < n}
      (FST o free_module_basis (first_order_ring (k:K ring) (s:V->bool))
               {i | i < n} j) =
    free_module_basis k {i | i < n} j`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[free_module_basis; FUN_EQ_THM; RESTRICTION; o_THM;
                    IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> RESTRICTION {i:num | i < n}
              (\i. SND(free_module_basis (first_order_ring (k:K ring)
                                           (s:V->bool)) {i | i < n} j i) v) =
            group_id(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[free_module_basis; FREE_MODULE_OPERATIONS; FUN_EQ_THM;
                    RESTRICTION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[residue_vector; dual_vector; FUN_EQ_THM; RESTRICTION; o_THM;
              IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[first_order_tangent; PAIR_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[first_order_lift; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  BETA_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(c:V->H->(num->K)->num->K) v g
      ((rb:H->(num->K)->num->K) g
         (free_module_basis (k:K ring) {i:num | i < n} j)) IN
    group_carrier(FST(free_module k {i | i < n}))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                   `free_module (k:K ring) {i:num | i < n}`;
                   `(c:V->H->(num->K)->num->K) v g`]
      MODULE_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[first_order_lift; RESTRICTION; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Schlessinger's theorem with t_D = H^1 (Gouvea's Park City lectures,       *)
(* Lecture 3, Theorem 3.1 and the remark after it, p. 271: with d = dim t_F, *)
(* R is an inverse limit of quotients of Lambda[[X_1,...,X_d]]; t_D =        *)
(* H^1(G,ad rb), Lecture 4, p. 283, and DEFORMATIONS_DUAL_NUMBERS). If       *)
(* H^1(G,M) is isomorphic to r^d for a G-module M, the images of the basis   *)
(* vectors are the classes of crossed homomorphisms c_0,...,c_(d-1): every   *)
(* crossed homomorphism is cohomologous to some sum_i a_i c_i, and distinct  *)
(* coefficient vectors give distinct classes (GROUP_COHOMOLOGY_1_BASIS,      *)
(* through the coset map Z^1 -> Z^1/B^1, which is r-linear).                 *)
(*                                                                           *)
(* For M = ad rb, tangent_combination n k G s c a is that sum in the product *)
(* module of maps from G to ad rb (TANGENT_COMBINATION_PRODUCT), so the c_i  *)
(* give a basis of the tangent space as TANGENT_BASIS_HULL requires          *)
(* (DEFORMATIONS_DUAL_NUMBERS_BASIS). Hence, if dim H^1(G,ad rb) = d, D has  *)
(* a hull over l[[x_0,...,x_(d-1)]] (DEFORMATION_FUNCTOR_HULL).              *)
(* ------------------------------------------------------------------------- *)


let TANGENT_COMBINATION_PRODUCT = prove
 (`!(G:H group) n (k:K ring) rb (s:V->bool) (c:V->H->(num->K)->num->K) a.
        group_module k G (free_module k {i:num | i < n}) rb /\ FINITE s /\
        (!v. v IN s
             ==> c v IN crossed_homomorphisms G
                   (hom_module k (free_module k {i | i < n},
                                  free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i | i < n}) rb rb)) /\
        (!v. v IN s ==> a v IN ring_carrier k)
        ==> tangent_combination n k G s c a =
            group_sum (FST(product_module (group_carrier G)
                            (\g. hom_module k (free_module k {i | i < n},
                                               free_module k {i | i < n}))))
              s (\v. SND(product_module (group_carrier G)
                          (\g. hom_module k (free_module k {i | i < n},
                                             free_module k {i | i < n})))
                       (a v) (c v)) /\
            tangent_combination n k G s c a IN
            crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n}) rb rb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_HOM_MODULE o W CONJ) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:K ring`; `group_carrier(G:H group)`;
                 `\g:H. hom_module (k:K ring) (free_module k {i:num | i < n},
                                               free_module k {i | i < n})`]
    MODULE_PRODUCT_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:K ring`;
                 `FST(product_module (group_carrier(G:H group))
                        (\g:H. hom_module (k:K ring)
                           (free_module k {i:num | i < n},free_module k
                              {i | i < n})))`;
                 `SND(product_module (group_carrier(G:H group))
                        (\g:H. hom_module (k:K ring)
                           (free_module k {i:num | i < n},free_module k
                              {i | i < n})))`;
                 `crossed_homomorphisms (G:H group)
                    (hom_module (k:K ring)
                       (free_module k {i:num | i < n},
                        free_module k {i | i < n}))
                    (hom_module_action G (free_module k {i | i < n})
                       (rb:H->(num->K)->num->K) rb)`]
    SUBMODULE_CLOSED) THEN
  REWRITE_TAC[PAIR] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. v IN s
        ==> SND(product_module (group_carrier(G:H group))
                  (\g. hom_module (k:K ring)
                         (free_module k {i:num | i < n},
                          free_module k {i | i < n})))
              ((a:V->K) v) ((c:V->H->(num->K)->num->K) v) IN
            crossed_homomorphisms G
              (hom_module k (free_module k {i | i < n},
                             free_module k {i | i < n}))
              (hom_module_action G (free_module k {i | i < n})
                 (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(product_module (group_carrier(G:H group))
                     (\g. hom_module (k:K ring)
                            (free_module k {i:num | i < n},
                             free_module k {i | i < n}))))
      (s:V->bool)
      (\v. SND(product_module (group_carrier G)
                (\g. hom_module k (free_module k {i | i < n},
                                   free_module k {i | i < n})))
             ((a:V->K) v) ((c:V->H->(num->K)->num->K) v)) IN
    crossed_homomorphisms G
      (hom_module k (free_module k {i | i < n},free_module k {i | i < n}))
      (hom_module_action G (free_module k {i | i < n})
         (rb:H->(num->K)->num->K) rb)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x. x IN crossed_homomorphisms (G:H group)
                      (hom_module (k:K ring)
                         (free_module k {i:num | i < n},free_module k
                            {i | i < n}))
                      (hom_module_action G (free_module k {i | i < n})
                         (rb:H->(num->K)->num->K) rb)`;
                   `FST(product_module (group_carrier(G:H group))
                          (\g:H. hom_module (k:K ring)
                             (free_module k {i:num | i < n},free_module k
                                {i | i < n})))`; `s:V->bool`;
                   `\v.
                      SND(product_module (group_carrier(G:H group))
                            (\g:H. hom_module (k:K ring)
                               (free_module k {i:num | i < n},free_module k
                                  {i | i < n}))) ((a:V->K) v)
                      ((c:V->H->(num->K)->num->K) v)`] GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) /\ p ==> p /\ q`) THEN CONJ_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `g:H` THEN
  REWRITE_TAC[tangent_combination; RESTRICTION] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `group_sum
                   (FST(product_module (group_carrier(G:H group))
                          (\g:H. hom_module (k:K ring)
                             (free_module k {i:num | i < n},free_module k
                                {i | i < n})))) (s:V->bool)
                   (\v.
                      SND(product_module (group_carrier(G:H group))
                            (\g:H. hom_module (k:K ring)
                               (free_module k {i:num | i < n},free_module k
                                  {i | i < n}))) ((a:V->K) v)
                      ((c:V->H->(num->K)->num->K) v)) IN crossed_homomorphisms
                   (G:H group)
                   (hom_module (k:K ring)
                      (free_module k {i:num | i < n},free_module k {i | i < n}))
                   (hom_module_action G (free_module k {i | i < n})
                      (rb:H->(num->K)->num->K) rb)` THEN
    REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; EXTENSIONAL] THEN
    ASM_SMT_TAC[]] THEN
  MP_TAC(ISPECL [`FST(product_module (group_carrier(G:H group))
                        (\g:H. hom_module (k:K ring)
                           (free_module k {i:num | i < n},free_module k
                              {i | i < n})))`;
                 `FST(hom_module (k:K ring)
                        (free_module k {i:num | i < n},free_module k
                           {i | i < n}))`; `\x:H->(num->K)->num->K. x g`;
                 `s:V->bool`;
                 `\v.
                    SND(product_module (group_carrier(G:H group))
                          (\g:H. hom_module (k:K ring)
                             (free_module k {i:num | i < n},free_module k
                                {i | i < n}))) ((a:V->K) v)
                    ((c:V->H->(num->K)->num->K) v)`
                   ] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:K ring`;
                           `FST(product_module (group_carrier(G:H group))
                                  (\g:H. hom_module (k:K ring)
                                     (free_module k {i:num | i < n},free_module
                                        k {i | i < n})))`;
                           `SND(product_module (group_carrier(G:H group))
                                  (\g:H. hom_module (k:K ring)
                                     (free_module k {i:num | i < n},free_module
                                        k {i | i < n})))`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC(ISPECL [`k:K ring`;
                           `FST(hom_module (k:K ring)
                                  (free_module k {i:num | i < n},free_module k
                                     {i | i < n}))`;
                           `SND(hom_module (k:K ring)
                                  (free_module k {i:num | i < n},free_module k
                                     {i | i < n}))`]
        MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
      MP_TAC(ISPECL [`\i:H.
                        FST(hom_module (k:K ring)
                              (free_module k {i:num | i < n},free_module k
                                 {i | i < n}))`; `group_carrier(G:H group)`;
                     `g:H`]
        GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      ASM_REWRITE_TAC[product_module];
      ASM_SIMP_TAC[FINITE_RESTRICT];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[product_module; RESTRICTION] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v. v IN s ==>
      SND(hom_module (k:K ring)
            (free_module k {i:num | i < n},free_module k {i | i < n}))
      ((a:V->K) v) ((c:V->H->(num->K)->num->K) v g) IN
      group_carrier(FST(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                             {i | i < n})))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`;
                   `FST(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                             {i | i < n}))`;
                   `SND(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                             {i | i < n}))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:V` o check (fun th ->
      is_forall(concl th) &&
      (let t = snd(dest_forall(concl th)) in
       is_imp t && is_comb(rand t) && is_comb(rator(rand t)) &&
       rand(rator(rand t)) = `(c:V->H->(num->K)->num->K) v`))) THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `y:num->K` THEN
  REWRITE_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                 `free_module (k:K ring) {i:num | i < n}`] HOM_MODULE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`FST(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                             {i | i < n}))`;
                   `FST(free_module (k:K ring) {i:num | i < n})`;
                   `\f:(num->K)->num->K. f y`;
                   `s:V->bool`;
                   `\v.
                      SND(hom_module (k:K ring)
                            (free_module k {i:num | i < n},free_module k
                               {i | i < n})) ((a:V->K) v)
                      ((c:V->H->(num->K)->num->K) v g)`
                     ] GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k:K ring`;
                             `FST(hom_module (k:K ring)
                                    (free_module k {i:num | i < n},free_module
                                       k {i | i < n}))`;
                             `SND(hom_module (k:K ring)
                                    (free_module k {i:num | i < n},free_module
                                       k {i | i < n}))`]
          MODULE_IMP_ABELIAN_GROUP) THEN ASM_REWRITE_TAC[PAIR];
        MATCH_MP_TAC(ISPECL [`k:K ring`;
                             `FST(free_module (k:K ring) {i:num | i < n})`;
                             `SND(free_module (k:K ring) {i:num | i < n})`]
          MODULE_IMP_ABELIAN_GROUP) THEN REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
        ASM_REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                        IN_ELIM_THM; RESTRICTION] THEN
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`k:K ring`; `free_module (k:K ring) {i:num | i < n}`;
                       `free_module (k:K ring) {i:num | i < n}`;
                       `x:(num->K)->num->K`]
          MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[FINITE_RESTRICT];
        BETA_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[RESTRICTION];
    MP_TAC(ISPECL [`FST(hom_module (k:K ring)
                          (free_module k {i:num | i < n},free_module k
                             {i | i < n}))`; `s:V->bool`;
                   `\v.
                      SND(hom_module (k:K ring)
                            (free_module k {i:num | i < n},free_module k
                               {i | i < n})) ((a:V->K) v)
                      ((c:V->H->(num->K)->num->K) v g)`] GROUP_SUM) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; EXTENSIONAL] THEN ASM_SMT_TAC[]]);;
