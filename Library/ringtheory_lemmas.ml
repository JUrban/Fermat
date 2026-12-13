(* ========================================================================= *)
(* Lemmas on automorphisms, local rings, rings of fractions, power series    *)
(* and sums over orbits in rings that the proofs of this repository use      *)
(* beside Library/ringtheory.ml.                                             *)
(* ========================================================================= *)

needs "Library/ringtheory.ml";;

let RING_AUTOMORPHISM_NONZERO = prove
 (`!(l:B ring) s x.
        ring_automorphism l s /\ x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> s x IN ring_carrier l /\ ~(s x = ring_0 l)`,
  REWRITE_TAC[ring_automorphism; ring_isomorphism; ring_isomorphisms;
              ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let LOCAL_RING_RETRACTIONS_EQ = prove
 (`!(k:A ring) (s:B ring) h e f.
      field k /\ local_ring s /\ ring_homomorphism(k,s) h /\
      ring_homomorphism(s,k) e /\ ring_homomorphism(s,k) f /\
      (!a. a IN ring_carrier k ==> e(h a) = a) /\
      (!a. a IN ring_carrier k ==> f(h a) = a)
      ==> !x. x IN ring_carrier s ==> f x = e x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LOCAL_RING_IDEAL_NONUNITS] o
    check (fun th -> concl th = `local_ring(s:B ring)`)) THEN
  ABBREV_TAC `nu = {y:B | y IN ring_carrier s /\ ~ring_unit s y}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!gh. ring_homomorphism(s,k) gh
        ==> !y:B. y IN ring_carrier s /\ (gh:B->A) y = ring_0 k ==> y IN nu`
  (LABEL_TAC "nuk") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "nu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `k:A ring`; `gh:B->A`; `y:B`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:B->A) x IN ring_carrier k /\ (f:B->A) x IN ring_carrier k /\
    (h:A->B)(e x) IN ring_carrier s /\ h(f x) IN ring_carrier s`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub s x ((h:A->B)((e:B->A) x)) IN nu /\
    ring_sub s x ((h:A->B)((f:B->A) x)) IN nu`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "nuk" (fun th -> MATCH_MP_TAC(MP (SPEC `e:B->A` th)
        (ASSUME `ring_homomorphism(s:B ring,k:A ring) e`)));
      USE_THEN "nuk" (fun th -> MATCH_MP_TAC(MP (SPEC `f:B->A` th)
        (ASSUME `ring_homomorphism(s:B ring,k:A ring) f`)))] THEN
    ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
     (ASSUME `ring_homomorphism(s:B ring,k:A ring) e`); MATCH_MP
     RING_HOMOMORPHISM_SUB (ASSUME `ring_homomorphism(s:B ring,k:A ring) f`)]
    THEN ASM_SIMP_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit s ((h:A->B)(ring_sub k ((f:B->A) x) (e x)))`
  MP_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_SUB_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
    (ASSUME `ring_homomorphism(k:A ring,s:B ring) h`)] THEN
  MP_TAC(ISPECL [`s:B ring`; `nu:B->bool`;
                 `ring_sub s x ((h:A->B)((e:B->A) x))`;
                 `ring_sub s x ((h:A->B)((f:B->A) x))`] IN_RING_IDEAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub s (ring_sub s x ((h:A->B)((e:B->A) x))) (ring_sub s x (h(f x))) =
    ring_sub s (h(f x)) (h(e x))`
  SUBST1_TAC THENL
   [MP_TAC(ASSUME `(x:B) IN ring_carrier s`) THEN
    MP_TAC(ASSUME `(h:A->B)((e:B->A) x) IN ring_carrier s`) THEN
    MP_TAC(ASSUME `(h:A->B)((f:B->A) x) IN ring_carrier s`) THEN
    SPEC_TAC(`(h:A->B)((e:B->A) x)`, `u:B`) THEN
    SPEC_TAC(`(h:A->B)((f:B->A) x)`, `v:B`) THEN
    SPEC_TAC(`x:B`, `w:B`) THEN RING_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "nu" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]);;

let RING_HOMOMORPHISM_PRODUCT_RING_RESTRICTION = prove
 (`!(w:W ring) (X:V->bool) Y.
        Y SUBSET X
        ==> ring_homomorphism(product_ring X (\x. w),product_ring Y (\x. w))
                             (RESTRICTION Y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM_COMPONENTWISE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN EXISTS_TAC `\f:V->W. f y` THEN
  ASM_SIMP_TAC[RESTRICTION] THEN
  MP_TAC(ISPECL [`\x:V. (w:W ring)`; `X:V->bool`; `y:V`]
    RING_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[]]);;

let POWSER_MUL_VARS = prove
 (`!(r:A ring) (i:V) j.
        poly_mul r (poly_var r i) (poly_var r j) =
        \m. if m = monomial_mul (monomial_var i) (monomial_var j)
            then ring_1 r else ring_0 r`,
  REPEAT GEN_TAC THEN SIMP_TAC[POWSER_VAR_MUL; RING_POWERSERIES_VAR] THEN
  REWRITE_TAC[poly_var] THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `m:V->num` THEN BETA_TAC THEN
  MP_TAC(MONOMIAL_RULE
   `!m1 m2 m:V->num. monomial_mul m1 m2 = m <=>
                     monomial_divides m1 m /\ monomial_div m m1 = m2`) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`monomial_var (i:V)`; `monomial_var (j:V)`; `m:V->num`]) THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [EQ_SYM_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let LOCAL_RING_UNIT_RETRACTION = prove
 (`!(l:L ring) (t:T ring) ht y0 z.
        local_ring t /\ ring_homomorphism(l,t) ht /\
        ring_homomorphism(t,l) y0 /\
        (!c. c IN ring_carrier l ==> y0(ht c) = c) /\
        z IN ring_carrier t /\ ring_unit l (y0 z)
        ==> ring_unit t z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `b:L` STRIP_ASSUME_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_unit] o check (fun th ->
      concl th = `ring_unit l ((y0:T->L) z)`)) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~trivial_ring (t:T ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOCAL_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l = ring_0 (l:L ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~trivial_ring (t:T ring)` THEN
    REWRITE_TAC[TRIVIAL_RING_10] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(l,t) (ht:L->T)`)) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0
      (ASSUME `ring_homomorphism(l,t) (ht:L->T)`)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ht:L->T) b IN ring_carrier t` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`ring_mul t z ((ht:L->T) b)`;
    `ring_sub t (ring_1 t) (ring_mul t z ((ht:L->T) b))`] o
   CONJUNCT2 o REWRITE_RULE[LOCAL_RING_IDEAL_NONUNITS; RING_IDEAL_NONUNITS] o
   check (fun th -> concl th = `local_ring (t:T ring)`)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1; RING_UNIT_MUL_EQ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_HOMOMORPHIC_IMAGE o
      CONJ (ASSUME `ring_homomorphism(t,l) (y0:T->L)`)) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
      MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
      MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(t,l) (y0:T->L)`);
      RING_MUL; RING_1] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; RING_UNIT_0; TRIVIAL_RING_10];
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    MP_TAC(ISPECL [`t:T ring`; `ring_1 t:T`; `ring_mul t z ((ht:L->T) b)`]
      (RING_RULE `!r x y:A. ring_add r y (ring_sub r x y) = x`)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1; RING_UNIT_1]]);;

let IN_FIELD_FRACTIONS = prove
 (`!(K:B ring) b c x.
        field K /\ b SUBSET ring_carrier K /\ c SUBSET ring_carrier K /\
        ~(ring_0 K IN c)
        ==> (x IN {ring_div K u s | u,s | u IN b /\ s IN c} <=>
             x IN ring_carrier K /\ ?s. s IN c /\ ring_mul K s x IN b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier K /\ (s:B) IN ring_carrier K /\
                  ~(s = ring_0 K)`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_DIV] THEN EXISTS_TAC `s:B` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_mul K s (ring_div K u s) = (u:B)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[ring_div] THEN
    MP_TAC(ISPECL [`K:B ring`; `s:B`] FIELD_MUL_RINV) THEN
    MP_TAC(ISPECL [`K:B ring`; `s:B`] RING_INV) THEN
    ASM_SIMP_TAC[] THEN
    SPEC_TAC(`ring_inv K (s:B)`,`e:B`) THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (r:B ring) b c = ring_1 r
      ==> ring_mul r b (ring_mul r a c) = a`)) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_mul K s (x:B)`; `s:B`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[]]]);;

let SUBRING_OF_PRIME_FRACTIONS = prove
 (`!(K:B ring) a m.
        a subring_of K /\ prime_ideal (subring_generated K a) m
        ==> {x | x IN ring_carrier K /\
                 ?s. s IN a /\ ~(s IN m) /\ ring_mul K s x IN a} subring_of K`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `~(ring_1 K IN (m:B->bool))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [prime_ideal]) THEN
    REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s w:B. s IN a /\ ~(s IN m) /\ w IN a /\ ~(w IN m)
            ==> ~(ring_mul K s w IN m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime_ideal] o check (fun th ->
      concl th = `prime_ideal (subring_generated K (a:B->bool)) m`)) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`s:B`; `w:B`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  SIMP_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_0] THEN EXISTS_TAC `ring_1 K:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RZERO; RING_1; IN_SUBRING_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_1] THEN EXISTS_TAC `ring_1 K:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID; RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:B`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_NEG] THEN EXISTS_TAC `s:B` THEN
    ASM_SIMP_TAC[RING_MUL_RNEG; IN_SUBRING_NEG];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_mul K s w:B` THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul K (ring_mul K s w) (ring_add K x y) =
      ring_add K (ring_mul K w (ring_mul K s x))
                 (ring_mul K s (ring_mul K w (y:B)))`
    SUBST1_TAC THENL
     [MAP_EVERY (fun v -> SUBGOAL_THEN
        (mk_comb(mk_comb(`(IN):B->(B->bool)->bool`,v),
                 `ring_carrier (K:B ring)`)) MP_TAC THENL
         [ASM_MESON_TAC[]; ALL_TAC]) [`x:B`; `y:B`; `s:B`; `w:B`] THEN
      CONV_TAC RING_RULE;
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `s:B` STRIP_ASSUME_TAC))
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))) THEN
  ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `ring_mul K s w:B` THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
  SUBGOAL_THEN
   `ring_mul K (ring_mul K s w) (ring_mul K x y) =
    ring_mul K (ring_mul K s x) (ring_mul K w (y:B))`
  SUBST1_TAC THENL
   [MAP_EVERY (fun v -> SUBGOAL_THEN
      (mk_comb(mk_comb(`(IN):B->(B->bool)->bool`,v),
               `ring_carrier (K:B ring)`)) MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC]) [`x:B`; `y:B`; `s:B`; `w:B`] THEN
    CONV_TAC RING_RULE;
    ASM_SIMP_TAC[IN_SUBRING_MUL]]);;

let LOCALIZATION_MAP_I_FRACTIONATE = prove
 (`!(r0:A ring) r s c.
        ring_homomorphism(r0,r) I /\ ring_multsys r0 s /\ ring_multsys r s /\
        c IN ring_carrier r0
        ==> localization_map (r0,r) I s s (ring_fractionate r0 s c) =
            ring_fractionate r s c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_fractionate] THEN BETA_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `r:A ring`; `I:A->A`; `s:A->bool`; `s:A->bool`;
                 `c:A`; `ring_1 r0:A`] LOCALIZATION_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I; SUBSET_REFL] THEN ASM_MESON_TAC[ring_multsys];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r0:A ring`; `r:A ring`; `I:A->A`] RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let POLY_RING_POW_POWSER_UNIV = prove
 (`!(r:A ring) (s:V->bool) (x:(V->num)->A) (n:num).
        ring_pow (poly_ring r s) x n = ring_pow (powser_ring r (:V)) x n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; POLY_RING; POWSER_RING]);;

let POLY_RING_PRODUCT_POWSER_UNIV = prove
 (`!(r:A ring) (s:V->bool) (k:K->bool) (f:K->(V->num)->A).
        FINITE k /\ (!i. i IN k ==> f i IN ring_carrier(poly_ring r s))
        ==> ring_product (poly_ring r s) k f =
            ring_product (powser_ring r (:V)) k f`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_PRODUCT_CLAUSES; POLY_RING; POWSER_RING]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `k:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `f:K->(V->num)->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:K->(V->num)->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(f:K->(V->num)->A) x IN ring_carrier(powser_ring r (:V))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC POWSER_RING_MONO THEN EXISTS_TAC `s:V->bool` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; POLY_IN_POWSER_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES] THEN
  ASM_REWRITE_TAC[POLY_RING; POWSER_RING]);;

let RING_SUM_PRIME_ORBITS = prove
 (`!(k:K ring) (f:V->V) p g S.
        prime p /\ ring_of_num k p = ring_0 k /\ FINITE S /\
        (!x. x IN S ==> f x IN S /\ ITER p f x = x /\ ~(f x = x) /\
                        g(f x) = g x /\ g x IN ring_carrier k)
        ==> ring_sum k S g = ring_0 k`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  WF_INDUCT_TAC `CARD(S:V->bool)` THEN STRIP_TAC THEN
  ASM_CASES_TAC `S:V->bool = {}` THEN ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:V` o GEN_REWRITE_RULE I
                [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `!j. ITER j (f:V->V) a IN S /\ (g:V->K) (ITER j f a) = g a`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ITER p (f:V->V) a = a /\ ~(f a = a)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:V->V`; `p:num`; `a:V`] ITER_PERIOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `O = IMAGE (\j. ITER j (f:V->V) a) {j | j < p}` THEN
  SUBGOAL_THEN `O SUBSET (S:V->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < p /\ j < p /\ ITER i (f:V->V) a = ITER j f a ==> i = j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p - j + i:num` o check (fun th ->
      is_forall(concl th) && not(is_imp(snd(dest_forall(concl th))) &&
      can (find_term (fun t -> t = `ITER p (f:V->V) a`)) (concl th)) &&
      can (find_term (fun t -> t = `0 < t`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[GSYM ITER_ADD] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ITER_ADD] THEN
    SUBGOAL_THEN `p - j + j = p:num` SUBST1_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:V. x IN S DIFF O ==> f x IN S DIFF O` ASSUME_TAC THENL
   [X_GEN_TAC `x:V` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~((x:V) IN O)` THEN EXPAND_TAC "O" THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; CONTRAPOS_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:V) = ITER (p - 1 + j) f a` ASSUME_TAC THENL
     [SUBGOAL_THEN `(x:V) = ITER p f x`
      (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `p = SUC(p - 1)` SUBST1_TAC THENL
       [MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
        ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ITER_ALT; SUC_SUB1] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check
                    (fun th -> lhs(concl th) = `(f:V->V) x`)) THEN
      REWRITE_TAC[ITER_ADD];
      ALL_TAC] THEN
    ASM_CASES_TAC `j = 0` THENL
     [EXISTS_TAC `p - 1` THEN UNDISCH_TAC `(x:V) = ITER (p - 1 + j) f a` THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
      MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      EXISTS_TAC `j - 1` THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
      SUBGOAL_THEN `p - 1 + j = (j - 1) + p:num` (fun th ->
        UNDISCH_TAC `(x:V) = ITER (p - 1 + j) f a` THEN REWRITE_TAC[th]) THENL
       [MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        ASM_REWRITE_TAC[GSYM ITER_ADD]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum k O (g:V->K) = ring_0 k` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; DISCH_THEN
                    SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:V->K) a IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
                 RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `S:V->bool = O UNION (S DIFF O)` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ASM_SIMP_TAC[FINITE_DIFF]; SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `S DIFF O:V->bool`) THEN ANTS_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PSUBSET; SUBSET_DIFF] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\t:V->bool. (a:V) IN t`) THEN
    REWRITE_TAC[IN_DIFF] THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "O" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[ITER] THEN
    MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_DIFF; RING_ADD_LZERO; RING_0; RING_SUM] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[IN_DIFF]);;
