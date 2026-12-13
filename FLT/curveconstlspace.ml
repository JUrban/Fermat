(* ========================================================================= *)
(* L-spaces and principal divisors under algebraic separable constant field  *)
(* extensions, and the effective divisors in a class over a finite field,    *)
(* with no new constant. For k'/k algebraic separable, l' = l[k'] and the    *)
(* constants of l in k, the L-space of the pullback of d is the k'-span of   *)
(* j(L(d)), and a divisor whose pullback is principal is principal when the  *)
(* constants are k. Over a finite k with q elements, (q - 1) times the       *)
(* number of effective d with d - c principal, plus 1, is q^ell(c).          *)
(*                                                                           *)
(* Pullbacks: places of l' over k' are its places over k                     *)
(* (CURVE_CONSTANT_EXTENSION_PLACE_IFF), fibres are finite                   *)
(* (CURVE_CONSTANT_EXTENSION_FIBRE_FINITE), and with e = 1 the pullback      *)
(* takes the value d(v) at every w over v                                    *)
(* (CURVE_CONSTANT_EXTENSION_PULLBACK_AT). L-spaces: an element of           *)
(* L(pullback d) lies in a finite layer l[h'(a)] with power basis over l     *)
(* (CURVE_CONSTANT_EXTENSION_POWER_LAYER), and its coordinates lie in L(d)   *)
(* by the discriminant and trace argument of curvebcnewplaces.ml             *)
(* (CURVE_BASE_CHANGE_COORD_IN_PLACE_GEN,                                    *)
(* CURVE_CONSTANT_EXTENSION_COORD_LSPACE). Descent: nonzero x in L(d) and y  *)
(* in L(-d) give x y in L(0) = h(k), so d is the divisor of 1/x. Counting:   *)
(* L(c) has q^ell(c) elements (CURVE_LSPACE_CARD_FINITE_FIELD), and f |->    *)
(* div f + c from L(c) minus 0 onto the class has fibres the orbits of k*    *)
(* (CARD_EQ_IMAGE_MUL_FIBRES).                                               *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them.               *)
(* ========================================================================= *)

needs "FLT/curveconstext.ml";;

(* ------------------------------------------------------------------------- *)
(* Places over k' and the pullback                                           *)
(* ------------------------------------------------------------------------- *)

(* A place of l' over k' is a place over k through j o h, and conversely, as *)
(* k' is algebraic over k                                                    *)
let CURVE_CONSTANT_EXTENSION_PLACE_IFF = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) w.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i
        ==> (curve_place (k',l') h' w <=> curve_place (k,l') (j o h) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
      CURVE_CONSTANT_EXTENSION_PLACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k') (i:A->C) /\ ring_monomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k',l') h' /\ field_extension (k,l') ((j:B->D) o h)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_TRANS];
    ALL_TAC] THEN
  REWRITE_TAC[curve_place; o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`; `w:D->bool`;
                 `(h':C->D) c`] VALUATION_SUBRING_ALGEBRAIC_IN) THEN
  ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) c`;
                 `(h':C->D) o (i:A->C)`; `(j:B->D) o (h:A->B)`]
    ALGEBRAIC_OVER_EQ_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`; `l':D ring`;
                 `c:C`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[algebraic_extension]);;

(* The places of l' over a place v of l are finitely many: they lie in the   *)
(* support of the divisor of j t, for t a uniformizer of v                   *)
let CURVE_CONSTANT_EXTENSION_FIBRE_FINITE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\
        curve_has_principal_divisors (k',l') h' /\
        curve_place (k,l) h v
        ==> FINITE {w | curve_place (k,l') (j o h) w /\
                        !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC o
    MATCH_MP CURVE_ORD_EQ_1) THEN
  SUBGOAL_THEN `~(t:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `curve_ord l v (ring_0 l:B) = &1` THEN
    REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l,l') (j:B->D)`)) THEN
  SUBGOAL_THEN `(j:B->D) t IN ring_carrier l' /\ ~(j t = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(j:B->D) t` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:(D->bool)frag` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `frag_support (dd:(D->bool)frag)` THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
  X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
      CURVE_CONSTANT_EXTENSION_PLACE_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `v:B->bool`; `w:D->bool`; `t:B`] CURVE_ORD_RESTRICT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `v:B->bool`; `w:D->bool`] CURVE_RAMIFICATION_INDEX_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ] THEN ASM_ARITH_TAC);;

(* The pullback at a place w of l' over k' is d at the restriction of w      *)
let CURVE_CONSTANT_EXTENSION_PULLBACK_AT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d w v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        curve_place (k',l') h' w /\
        {x | x IN ring_carrier l /\ j x IN w} = v
        ==> dest_frag (curve_divisor_pullback (k,l,l') h j d) w =
            dest_frag d v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d) =
    \w. if curve_place (k,l') (j o h) w
        then &(ramification_index
                (subring_generated l {x | x IN ring_carrier l /\ j x IN w},
                 subring_generated l' w) j
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
             dest_frag d {x | x IN ring_carrier l /\ j x IN w}
        else &0`
  SUBST1_TAC THENL
   [REWRITE_TAC[curve_divisor_pullback; GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\v. {w | curve_place (k,l') ((j:B->D) o (h:A->B)) w /\
                              !x. x IN ring_carrier l
                                  ==> (j x IN w <=> x IN v)})
                    {v | v IN frag_support d /\ curve_place (k,l) h v})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        REWRITE_TAC[FINITE_FRAG_SUPPORT];
        X_GEN_TAC `u:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `u:B->bool`]
          CURVE_CONSTANT_EXTENSION_FIBRE_FINITE) THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `u:D->bool` THEN COND_CASES_TAC THEN
      REWRITE_TAC[INT_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier l /\ (j:B->D) x IN u}` THEN
      ASM_SIMP_TAC[frag_support; IN_ELIM_THM] THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':D ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
    CURVE_CONSTANT_EXTENSION_PLACE_IFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
    CURVE_CONSTANT_EXTENSION_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_MUL_LID]);;

(* j maps L(d) into the L-space of the pullback                              *)
let CURVE_CONSTANT_EXTENSION_IMAGE_LSPACE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d f.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        f IN curve_lspace (k,l) h d
        ==> j f IN
            curve_lspace (k',l') h' (curve_divisor_pullback (k,l,l') h j d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k:A ring,l) (h:A->B) d` THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `(j:B->D) f IN ring_carrier l'` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `f:B = ring_0 l` THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN DISJ2_TAC THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  ABBREV_TAC `v = {x | x IN ring_carrier l /\ (j:B->D) x IN w}` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) v` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN
    EXISTS_TAC `l':D ring` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
      CURVE_CONSTANT_EXTENSION_PLACE_IFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`;
                 `w:D->bool`; `v:B->bool`]
                     CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                 `w:D->bool`] CURVE_CONSTANT_EXTENSION_ORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The finite layers l[h'(a)]                                                *)
(* ------------------------------------------------------------------------- *)

(* h'(a) has the minimal polynomial of a over k, along j o h                 *)
let CURVE_CONSTANT_EXTENSION_MINPOLY_CONST = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) a.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_over (k,k') i a
        ==> algebraic_over (k,l') (j o h) (h' a) /\
            minimal_polynomial (k,l') (j o h) (h' a) =
            minimal_polynomial (k,k') i a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,k') (i:A->C) /\ ring_monomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k',l') h' /\ a IN ring_carrier k'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  algebraic_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,l') ((h':C->D) o (i:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) a`;
                   `(h':C->D) o (i:A->C)`; `(j:B->D) o (h:A->B)`]
      ALGEBRAIC_OVER_EQ_EQ) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`; `l':D ring`;
                   `a:C`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) o (i:A->C)`;
                   `(j:B->D) o (h:A->B)`; `(h':C->D) a`]
      MINIMAL_POLYNOMIAL_BASE_EQ) THEN
    ASM_SIMP_TAC[o_THM] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC MINIMAL_POLYNOMIAL_MONOMORPHIC_IMAGE THEN
    ASM_REWRITE_TAC[]]);;

(* h' maps the generators of k[a] to generators of l[h'(a)]                  *)
let CURVE_CONSTANT_EXTENSION_IMAGE_SIMPLE_SUBSET = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) a.
        ring_homomorphism (k,l) h /\ ring_homomorphism (k',l') h' /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c))
        ==> IMAGE h' (a INSERT IMAGE i (ring_carrier k)) SUBSET
            h' a INSERT IMAGE j (ring_carrier l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IMAGE_CLAUSES; SUBSET; FORALL_IN_INSERT; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `(h:A->B) c` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[]);;

(* The layer l1 = l[h'(a)]: finite and separable over l, below l', with the  *)
(* basis of powers of h'(a), of discriminant h e for a nonzero e in k        *)
let CURVE_CONSTANT_EXTENSION_POWER_LAYER = prove
 (`!k l k' l' l1 (h:A->B) (h':C->D) (i:A->C) (j:B->D) a n.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        a IN ring_carrier k' /\
        l1 = subring_generated l' (h' a INSERT IMAGE j (ring_carrier l)) /\
        n = poly_deg k (minimal_polynomial (k,k') i a)
        ==> finite_extension (l,l1) j /\ separable_extension (l,l1) j /\
            field_extension (l1,l') I /\ algebraic_extension (l1,l') I /\
            free_basis (l,l1) j n (ring_pow l' (h' a)) /\
            ?e. e IN ring_carrier k /\ ~(e = ring_0 k) /\
                basis_discriminant (l,l1) j n (ring_pow l' (h' a)) = h e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  FIRST_X_ASSUM(LABEL_TAC "l1def" o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `l1:D ring`)) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_homomorphism (k,k') (i:A->C) /\
    ring_monomorphism (k,l) h /\ ring_monomorphism (k',l') h' /\
    ring_monomorphism (l,l') j /\ ring_monomorphism (k,k') i`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h':C->D) a IN ring_carrier l'` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `algebraic_over (k,k') (i:A->C) a /\ separable_element (k,k') i a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_extension; separable_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `a:C`]
    CURVE_CONSTANT_EXTENSION_MINPOLY_CONST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `(h':C->D) a`] MINIMAL_POLYNOMIAL_DEG_CONSTANTS_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_deg l (minimal_polynomial (l,l') (j:B->D) ((h':C->D) a)) <= n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `a:C`]
      MINIMAL_POLYNOMIAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_polynomial k (minimal_polynomial (k,k') (i:A->C) a)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
    TRANS_TAC LE_TRANS
     `poly_deg l ((h:A->B) o minimal_polynomial (k,k') (i:A->C) a)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
        MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN
        EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                       `minimal_polynomial (k,k') (i:A->C) a`]
          POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `a:C`;
                       `minimal_polynomial (k,k') (i:A->C) a`]
          POLY_EXTEND_TOWER_SQUARE) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "n" THEN MATCH_MP_TAC POLY_DEG_HOMOMORPHIC_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg l (minimal_polynomial (l,l') (j:B->D) ((h':C->D) a)) = n`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[GSYM LE_ANTISYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `(h':C->D) a`]
    FREE_BASIS_SIMPLE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`; `(h':C->D) a`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sf" o SYM) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field_extension (l,l1) (j:B->D)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l1,l') (I:D->D)` ASSUME_TAC THENL
   [USE_THEN "sf" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension (l1,l') (I:D->D)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebraic_extension] THEN X_GEN_TAC `y:D` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->D`; `I:D->D`; `l:B ring`; `l1:D ring`; `l':D ring`;
                   `y:D`] ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[algebraic_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension (l,l1) (j:B->D)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`; `(h':C->D) a`]
      SEPARABLE_EXTENSION_SIMPLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `j:B->D`; `k:A ring`; `l:B ring`; `l':D ring`;
                   `(h':C->D) a`] SEPARABLE_ELEMENT_INTERMEDIATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `separable_element (k,k') (i:A->C) a` THEN
    ASM_REWRITE_TAC[separable_element];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `K1 = subring_generated k' ((a:C) INSERT IMAGE (i:A->C) (ring_carrier k))`
  THEN
  SUBGOAL_THEN
   `ring_homomorphism (k,K1) (i:A->C) /\ ring_homomorphism (K1,l1) (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K1" THEN USE_THEN "l1def" (SUBST1_TAC o SYM) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_BETWEEN_SUBRINGS THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `a:C`]
        CURVE_CONSTANT_EXTENSION_IMAGE_SIMPLE_SUBSET) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `i:A->C`; `a:C`]
    FREE_BASIS_SIMPLE_EXTENSION) THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `a:C`]
    SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
  MP_TAC(ISPECL [`i:A->C`; `k:A ring`; `k':C ring`; `a:C`]
    SEPARABLE_EXTENSION_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `basis_discriminant (k,K1) (i:A->C) n (ring_pow k' a)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[basis_discriminant; RING_DET];
    MATCH_MP_TAC BASIS_DISCRIMINANT_NONZERO_SEPARABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l' ((h':C->D) a) = h' o ring_pow k' a`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:A->C`; `j:B->D`; `h:A->B`; `h':C->D`; `k:A ring`;
                 `K1:C ring`; `l:B ring`; `l1:D ring`; `n:num`;
                 `ring_pow k' (a:C)`] BASIS_DISCRIMINANT_HOMOMORPHIC_IMAGE)
                     THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  SUBGOAL_THEN `(h':C->D) o ring_pow k' a = ring_pow l' (h' a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates in the layer                                                  *)
(* ------------------------------------------------------------------------- *)

(* Coordinates in a basis whose discriminant is a unit at v are integral at  *)
(* v when the element and the basis are integral at every place over v       *)
(* (j-version of CURVE_BASE_CHANGE_COORD_IN_PLACE)                           *)
let CURVE_BASE_CHANGE_COORD_IN_PLACE_GEN = prove
 (`!k l l1 (h:A->B) (j:B->D) n g v e y.
        field_extension (k,l) h /\ finite_extension (l,l1) j /\
        separable_extension (l,l1) j /\ curve_place (k,l) h v /\
        free_basis (l,l1) j n g /\
        e IN v /\ ring_mul l e (basis_discriminant (l,l1) j n g) = ring_1 l /\
        y IN ring_carrier l1 /\
        (!w. curve_place (k,l1) (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
             ==> y IN w /\ !m. m < n ==> g m IN w)
        ==> !m. m < n ==> basis_coordinates (l,l1) j n g y m IN v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
    check (fun th -> concl th = `curve_place (k:A ring,l:B ring) h v`)) THEN
  SUBGOAL_THEN `field_extension (l,l1) (j:B->D)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_IMP_FIELD_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier l1 /\
        (!w. curve_place (k,l1) ((j:B->D) o (h:A->B)) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
             ==> f IN w)
        ==> algebra_trace (l,l1) j f IN v`
  (LABEL_TAC "tr") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:D ring`; `h:A->B`;
                         `j:B->D`] CURVE_TRACE_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l1:D ring`; `n:num`; `g:num->D`;
                 `v:B->bool`; `y:D`] BASIS_DISCRIMINANT_TIMES_COORD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN USE_THEN "tr" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:D->bool` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
      check (fun th -> concl th =
        `curve_place (k:A ring,l1:D ring) ((j:B->D) o (h:A->B)) w`)) THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(e:B) IN ring_carrier l /\
    basis_discriminant (l,l1) (j:B->D) n g IN ring_carrier l /\
    basis_coordinates (l,l1) (j:B->D) n g y m IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[basis_discriminant; RING_DET;
                 BASIS_COORDINATES_IN_CARRIER] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_coordinates (l,l1) (j:B->D) n g y m =
    ring_mul l e (ring_mul l (basis_discriminant (l,l1) j n g)
                  (basis_coordinates (l,l1) j n g y m))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]]);;

(* The coordinates of an element of the L-space of the pullback lying in l1  *)
(* lie in L(d)                                                               *)
let CURVE_CONSTANT_EXTENSION_COORD_LSPACE = prove
 (`!k l k' l' l1 (h:A->B) (h':C->D) (i:A->C) (j:B->D) d a n f.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        a IN ring_carrier k' /\
        l1 = subring_generated l' (h' a INSERT IMAGE j (ring_carrier l)) /\
        n = poly_deg k (minimal_polynomial (k,k') i a) /\
        f IN curve_lspace (k',l') h' (curve_divisor_pullback (k,l,l') h j d) /\
        f IN ring_carrier l1
        ==> !m. m < n
                ==> basis_coordinates (l,l1) j n (ring_pow l' (h' a)) f m IN
                    curve_lspace (k,l) h d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(fun th -> if is_eq(concl th) && is_var(lhs(concl th))
                           then SYM th else th) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `a:C`; `n:num`] CURVE_CONSTANT_EXTENSION_POWER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e0:A` STRIP_ASSUME_TAC))))))
  THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_homomorphism (l,l1) j /\
    ring_monomorphism (k,l) h /\ ring_monomorphism (l,l') j /\
    field_extension (l,l1) j /\ (h':C->D) a IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FINITE_IMP_FIELD_EXTENSION; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l1 = ring_mul (l':D ring) /\
    (h':C->D) a IN ring_carrier l1 /\
    (!x. x IN ring_carrier l ==> (j:B->D) x IN ring_carrier l1)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `l1:D ring`)) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      SUBRING_GENERATED))))] THEN
    MP_TAC(ISPECL [`l':D ring`;
                   `(h':C->D) a INSERT IMAGE (j:B->D) (ring_carrier l)`]
      SUBRING_GENERATED_SUBSET_CARRIER) THEN
    SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j:B->D) x IN ring_carrier l'`
    MP_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    UNDISCH_TAC `(h':C->D) a IN ring_carrier l'` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:D) IN ring_carrier l' /\
    (~(f = ring_0 l')
     ==> !w. curve_place (k',l') (h':C->D) w
             ==> &0 <= curve_ord l' w f +
                       dest_frag (curve_divisor_pullback (k,l,l') (h:A->B)
                                   (j:B->D) d) w)`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fP")) THENL
   [UNDISCH_TAC
     `(f:D) IN curve_lspace (k',l') (h':C->D)
                (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d)` THEN
    REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `basis_coordinates (l,l1) (j:B->D) n (ring_pow l' ((h':C->D) a)) f m IN
    ring_carrier l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
  (ASM_CASES_TAC
    `basis_coordinates (l,l1) (j:B->D) n (ring_pow l' ((h':C->D) a)) f m =
     ring_0 l` THEN
   ASM_REWRITE_TAC[]) THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `dest_frag (d:(B->bool)frag) v`] CURVE_ORD_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(j:B->D) c IN ring_carrier l' /\ ~(j c = ring_0 l') /\
    (h:A->B) e0 IN ring_carrier l /\ ~(h e0 = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l' ((j:B->D) c) f IN ring_carrier l1 /\
    (!m. m < n ==> ring_pow l' ((h':C->D) a) m IN ring_carrier l1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_mul l' ((j:B->D) c) f = ring_mul l1 (j c) f`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
      MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l1:D ring`; `n:num`;
                     `ring_pow l' ((h':C->D) a)`] FREE_BASIS_IN_CARRIER) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:D ring`; `h:A->B`; `j:B->D`;
                 `n:num`; `ring_pow l' ((h':C->D) a)`; `v:B->bool`;
                 `ring_inv l ((h:A->B) e0)`; `ring_mul l' ((j:B->D) c) f`]
    CURVE_BASE_CHANGE_COORD_IN_PLACE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `ring_inv l ((h:A->B) e0) = h(ring_inv k e0)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          FIELD_HOMOMORPHISM_INV) THEN
        ASM_SIMP_TAC[];
        UNDISCH_TAC `curve_place (k:A ring,l:B ring) h v` THEN
        REWRITE_TAC[curve_place] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
      MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w1:D->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fib")) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `j:B->D`; `I:D->D`; `w1:D->bool`]
        CURVE_CONSTANT_EXTENSION_PLACE_OVER) THEN
      ASM_REWRITE_TAC[I_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:D->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `{x | x IN ring_carrier l /\ (j:B->D) x IN w} = v`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
          CURVE_PLACE_IMP) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:B` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_CASES_TAC `(x:B) IN ring_carrier l` THENL
         [SUBGOAL_THEN `(j:B->D) x IN ring_carrier l1` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          USE_THEN "fib" (fun th -> MP_TAC(MATCH_MP (SPEC `x:B` th)
            (ASSUME `(x:B) IN ring_carrier l`))) THEN
          REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `(v:B->bool) SUBSET ring_carrier l` THEN
          UNDISCH_TAC `~((x:B) IN ring_carrier l)` THEN SET_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                     `d:(B->bool)frag`; `w:D->bool`; `v:B->bool`]
        CURVE_CONSTANT_EXTENSION_PULLBACK_AT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                     `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                     `w:D->bool`] CURVE_CONSTANT_EXTENSION_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o
        check (fun th -> concl th =
                         `curve_place (k':C ring,l':D ring) h' w`)) THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [ASM_CASES_TAC `f:D = ring_0 l'` THENL
         [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
        MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                             `w:D->bool`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_SIMP_TAC[RING_MUL] THEN
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                       `(j:B->D) c`; `f:D`] CURVE_ORD_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        USE_THEN "fP" (MP_TAC o SPEC `w:D->bool` o
          C MP (ASSUME `~(f:D = ring_0 l')`)) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        X_GEN_TAC `p:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC IN_SUBRING_POW THEN ASM_SIMP_TAC[]]];
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l1:D ring`; `n:num`;
                 `ring_pow l' ((h':C->D) a)`; `c:B`; `f:D`; `m:num`]
    BASIS_COORDINATES_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `ring_mul l c (basis_coordinates (l,l1) (j:B->D) n
                     (ring_pow l' ((h':C->D) a)) f m)`]
    CURVE_PLACE_ORD_NONNEG) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:B`;
                 `basis_coordinates (l,l1) (j:B->D) n
                     (ring_pow l' ((h':C->D) a)) f m`]
    CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The L-space of a pulled-back divisor: the theorem                         *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANT_EXTENSION_LSPACE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> curve_lspace (k',l') h' (curve_divisor_pullback (k,l,l') h j d) =
            module_span k' (algebra_module (k',l') h')
             (IMAGE j (curve_lspace (k,l) h d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (k',l') (h':C->D) /\ ring_homomorphism (l,l') (j:B->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
                   `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d`]
      CURVE_LSPACE_SUBMODULE) THEN
    ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC(SET_RULE `(t:D->bool) SUBSET u ==> s INTER t SUBSET u`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `f:B` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `d:(B->bool)frag`;
                   `f:B`] CURVE_CONSTANT_EXTENSION_IMAGE_LSPACE) THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_SPAN_ALGEBRA_MODULE] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:D` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:D) IN ring_carrier l'` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:D) IN curve_lspace (k',l') (h':C->D)
                (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d)` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `f:D`]
    CURVE_CONSTANT_EXTENSION_ELEMENT_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `p:(1->num)->B`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `l1 = subring_generated l'
          ((h':C->D) a INSERT IMAGE (j:B->D) (ring_carrier l))` THEN
  ABBREV_TAC `n = poly_deg k (minimal_polynomial (k,k') (i:A->C) a)` THEN
  SUBGOAL_THEN `(f:D) IN ring_carrier l1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l':D ring`; `(h':C->D) a`]
      IMAGE_POLY_EXTEND_1) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `p:(1->num)->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `a:C`; `n:num`] CURVE_CONSTANT_EXTENSION_POWER_LAYER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `l1:D ring`; `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `d:(B->bool)frag`; `a:C`; `n:num`; `f:D`]
    CURVE_CONSTANT_EXTENSION_COORD_LSPACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`j:B->D`; `l:B ring`; `l1:D ring`; `n:num`;
                 `ring_pow l' ((h':C->D) a)`; `f:D`]
    BASIS_COORDINATES_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC
   `cf = basis_coordinates (l,l1) (j:B->D) n (ring_pow l' ((h':C->D) a)) f`
  THEN
  SUBGOAL_THEN
   `!t (g:num->D).
        (!m. m IN t
             ==> g m IN ring_span (k',l') (h':C->D)
                         (IMAGE (j:B->D) (curve_lspace (k,l) (h:A->B) d)))
        ==> ring_sum l1 t g IN
            ring_span (k',l') h' (IMAGE j (curve_lspace (k,l) h d))`
  MATCH_MP_TAC THENL
   [EXPAND_TAC "l1" THEN REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SPAN_SUM THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l1 = ring_mul (l':D ring)` SUBST1_TAC THENL
   [EXPAND_TAC "l1" THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      SUBRING_GENERATED))))];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(cf:num->B) m IN curve_lspace (k,l) (h:A->B) d /\
    cf m IN ring_carrier l /\ (j:B->D) (cf m) IN ring_carrier l' /\
    ring_pow k' (a:C) m IN ring_carrier k' /\
    (h':C->D) (ring_pow k' a m) IN ring_carrier l' /\
    ring_pow l' (h' a) m = h' (ring_pow k' a m)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(cf:num->B) m IN curve_lspace (k,l) (h:A->B) d`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(cf:num->B) m IN ring_carrier l` ASSUME_TAC THENL
     [UNDISCH_TAC `(cf:num->B) m IN curve_lspace (k,l) (h:A->B) d` THEN
      SIMP_TAC[curve_lspace; IN_ELIM_THM];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_pow k' (a:C) m IN ring_carrier k'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ASM_REWRITE_TAC[]] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k':C ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul l' ((j:B->D) ((cf:num->B) m)) ((h':C->D) (ring_pow k' a m)) =
    ring_mul l' (h' (ring_pow k' a m)) (j (cf m))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Places and fibres of the constant field extension                         *)
(* ------------------------------------------------------------------------- *)

(* The places of l' over k through j o h are its places over k'              *)
let CURVE_CONSTANT_EXTENSION_PLACES_SAME = prove
 (`!k k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) w.
        field_extension (k,k') i /\ field_extension (k',l') h' /\
        algebraic_extension (k,k') i /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c))
        ==> (curve_place (k,l') (j o h) w <=> curve_place (k',l') h' w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
      CURVE_CONSTANT_EXTENSION_PLACE) THEN
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[curve_place; o_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(h':C->D) o (i:A->C)`;
                 `w:D->bool`; `(h':C->D) c`]
    VALUATION_SUBRING_ALGEBRAIC_IN) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `k':C ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(h':C->D)((i:A->C) a) = j((h:A->B) a)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`i:A->C`; `h':C->D`; `k:A ring`; `k':C ring`;
                   `l':D ring`; `c:C`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM];
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC `algebraic_extension (k,k') (i:A->C)` THEN
    REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[]]);;

(* The fibre over a place v of l is finite: it lies in the support of the    *)
(* divisor of j t for a uniformizer t of v                                   *)
let CURVE_CONSTANT_EXTENSION_FIBRE_FINITE_ALT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) v.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        curve_place (k,l) h v
        ==> FINITE {w | curve_place (k,l') (j o h) w /\
                        !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`curve_uniformizer l (v:B->bool)`,`t:B`) THEN
  X_GEN_TAC `t:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B->D) t IN ring_carrier l' /\ ~(j t = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `t:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
      DISCH_THEN(K ALL_TAC) THEN DISCH_TAC THEN
      UNDISCH_TAC `curve_ord l (v:B->bool) t = &1` THEN
      ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{w | curve_place (k',l') (h':C->D) w /\
                   ~(curve_ord l' w ((j:B->D) t) = &0)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PRINCIPAL_DIVISOR_FINITE THEN
    UNDISCH_TAC `curve_has_principal_divisors (k',l') (h':C->D)` THEN
    REWRITE_TAC[curve_has_principal_divisors] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `w:D->bool` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `curve_place (k',l') (h':C->D) w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `i:A->C`; `j:B->D`; `w:D->bool`]
      CURVE_CONSTANT_EXTENSION_PLACES_SAME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `v:B->bool`;
                 `w:D->bool`] CURVE_CONSTANT_EXTENSION_ORD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
      CURVE_PLACE_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The pullback of divisors                                                  *)
(* ------------------------------------------------------------------------- *)

(* The formula lemma for the pullback when l' is only algebraic over l       *)
let CURVE_CONSTANT_EXTENSION_PULLBACK = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l'
        ==> curve_divisor_pullback (k,l,l') h j d IN
            group_carrier
             (free_abelian_group {w | curve_place (k,l') (j o h) w}) /\
            !w. dest_frag (curve_divisor_pullback (k,l,l') h j d) w =
                if curve_place (k,l') (j o h) w
                then &(ramification_index
                        (subring_generated l
                          {x | x IN ring_carrier l /\ j x IN w},
                         subring_generated l' w) j
                        {y | y IN w /\
                             (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
                     dest_frag d {x | x IN ring_carrier l /\ j x IN w}
                else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `dest_frag (curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d) =
    \w. if curve_place (k,l') (j o h) w
        then &(ramification_index
                (subring_generated l {x | x IN ring_carrier l /\ j x IN w},
                 subring_generated l' w) j
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
             dest_frag d {x | x IN ring_carrier l /\ j x IN w}
        else &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[curve_divisor_pullback; GSYM(CONJUNCT2 frag_tybij)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\v. {w | curve_place (k,l') ((j:B->D) o (h:A->B)) w /\
                              !x. x IN ring_carrier l
                                  ==> (j x IN w <=> x IN v)})
                    {v | v IN frag_support d /\ curve_place (k,l) h v})` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        REWRITE_TAC[FINITE_FRAG_SUPPORT];
        X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                       `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                       `v:B->bool`] CURVE_CONSTANT_EXTENSION_FIBRE_FINITE_ALT)
                           THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `w:D->bool` THEN COND_CASES_TAC THEN
      REWRITE_TAC[INT_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      EXISTS_TAC `{x | x IN ring_carrier l /\ (j:B->D) x IN w}` THEN
      ASM_SIMP_TAC[frag_support; IN_ELIM_THM] THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':D ring` THEN
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    X_GEN_TAC `w:D->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* The pullback of -d is minus the pullback of d                             *)
let CURVE_CONSTANT_EXTENSION_PULLBACK_NEG = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l'
        ==> curve_divisor_pullback (k,l,l') h j (frag_neg d) =
            frag_neg (curve_divisor_pullback (k,l,l') h j d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; t]
      CURVE_CONSTANT_EXTENSION_PULLBACK))
   [`d:(B->bool)frag`; `frag_neg d:(B->bool)frag`] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[FRAG_EQ; FUN_EQ_THM] THEN X_GEN_TAC `w:D->bool` THEN
  ASM_REWRITE_TAC[DEST_FRAG_NEG] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_NEG_0; INT_MUL_RNEG]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero elements of L-spaces                                              *)
(* ------------------------------------------------------------------------- *)

(* A nonzero element of the span of IMAGE j s needs a nonzero element of s   *)
let MODULE_SPAN_IMAGE_NONZERO = prove
 (`!k' l l' (h':C->D) (j:B->D) s z.
        ring_homomorphism (k',l') h' /\ ring_homomorphism (l,l') j /\
        z IN module_span k' (algebra_module (k',l') h') (IMAGE j s) /\
        ~(z = ring_0 l')
        ==> ?f. f IN s /\ ~(f = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MESON[] `(?f:B. f IN s /\ ~(f = a)) <=>
                       ~(!f. f IN s ==> f = a)`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `module_span k' (algebra_module (k',l') (h':C->D)) (IMAGE (j:B->D) s)
    SUBSET {ring_0 l'}`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k':C ring`; `ring_additive_group (l':D ring)`;
                     `\a x. ring_mul (l':D ring) ((h':C->D) a) x`]
        SUBMODULE_TRIVIAL) THEN
      ASM_REWRITE_TAC[RING_ADDITIVE_GROUP];
      REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE; IN_SING] THEN
      X_GEN_TAC `y:D` THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `b:B`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `z:D`) THEN ASM_REWRITE_TAC[]]);;

(* A nonzero element of L'(pullback d) gives a nonzero element of L(d), by   *)
(* CURVE_CONSTANT_EXTENSION_LSPACE                                           *)
let CURVE_CONSTANT_EXTENSION_LSPACE_NONZERO = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d z.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        (!y. algebraic_over (k,l) h y ==> y IN IMAGE h (ring_carrier k)) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        z IN curve_lspace (k',l') h' (curve_divisor_pullback (k,l,l') h j d) /\
        ~(z = ring_0 l')
        ==> ?f. f IN curve_lspace (k,l) h d /\ ~(f = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`k':C ring`; `l:B ring`; `l':D ring`; `h':C->D`;
                       `j:B->D`] MODULE_SPAN_IMAGE_NONZERO) THEN
  EXISTS_TAC `z:D` THEN ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `d:(B->bool)frag`] CURVE_CONSTANT_EXTENSION_LSPACE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors descend                                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_CONSTANT_EXTENSION_PRINCIPAL_DESCENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraic_extension (k,k') i /\ separable_extension (k,k') i /\
        algebraic_extension (l,l') j /\
        curve_has_principal_divisors (k',l') h' /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l' /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_pullback (k,l,l') h j d IN
        curve_principal_divisors (k',l') h'
        ==> d IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. algebraic_over (k,l) (h:A->B) y ==> y IN IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`]
      CURVE_CONSTANTS_BASE_ALGEBRAIC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_neg d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier(free_abelian_group
                          {w | curve_place (k,l) (h:A->B) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `d:(B->bool)frag`] CURVE_CONSTANT_EXTENSION_PULLBACK_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `curve_divisor_pullback (k,l,l') (h:A->B) (j:B->D) d IN
    curve_principal_divisors (k',l') (h':C->D)` THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `?f. f IN curve_lspace (k,l) (h:A->B) d /\ ~(f = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `d:(B->bool)frag`; `ring_inv l' (x:D)`]
      CURVE_CONSTANT_EXTENSION_LSPACE_NONZERO) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FIELD_INV_EQ_0; curve_lspace; IN_ELIM_THM; RING_INV] THEN
    X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`; `x:D`]
      CURVE_ORD_INV) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?g. g IN curve_lspace (k,l) (h:A->B) (frag_neg d) /\ ~(g = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `frag_neg d:(B->bool)frag`; `x:D`]
      CURVE_CONSTANT_EXTENSION_LSPACE_NONZERO) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_NEG] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l f g IN IMAGE (h:A->B) (ring_carrier k)`
  MP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `curve_lspace (k,l) (h:A->B) frag_0`)) THEN
    SUBST1_TAC(FRAG_MODULE
     `frag_0 = frag_add d (frag_neg d):(B->bool)frag`) THEN
    MATCH_MP_TAC CURVE_LSPACE_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) d` THEN
  UNDISCH_TAC `(g:B) IN curve_lspace (k,l) (h:A->B) (frag_neg d)` THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_NEG] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_inv l (f:B)` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`]
    CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`;
                 `g:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The size of L(c) over a finite field                                      *)
(* ------------------------------------------------------------------------- *)

(* L(c) is finite with q^ell(c) elements *)
let CURVE_LSPACE_CARD_FINITE_FIELD = prove
 (`!k l (h:A->B) c.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        (!w. curve_place (k,l) h w ==> ~(curve_place_degree (k,l) h w = 0)) /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> FINITE (curve_lspace (k,l) h c) /\
            CARD (curve_lspace (k,l) h c) =
            CARD (ring_carrier k) EXP
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_ALGEBRA_MODULE) THEN
  SUBGOAL_THEN
   `!d. group_carrier(FST(submodule_generated k (algebra_module (k,l) h)
                           (curve_lspace (k,l) (h:A->B) d))) =
        curve_lspace (k,l) h d`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_SPAN_EQ_SELF;
                 CURVE_LSPACE_SUBMODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `submodule_generated k (algebra_module (k,l) (h:A->B))
                    (curve_lspace (k,l) h c)`] CARD_MODULE_DIMENSION) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED] THEN
  MATCH_MP_TAC CURVE_LSPACE_FINITE THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC FINITE_IMP_FINITELY_GENERATED_MODULE THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE_GENERATED; FINITE_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The effective divisors in the class of c                                  *)
(* ------------------------------------------------------------------------- *)

(* the count from principal divisors, L(0) = h(k) and L(c) finite *)
let CURVE_EFFECTIVE_CLASS_COUNT = prove
 (`!k l (h:A->B) c.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_has_principal_divisors (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        FINITE (curve_lspace (k,l) h c)
        ==> (CARD (ring_carrier k) - 1) *
            CARD {d | d IN
                  group_carrier(free_abelian_group
                                {w | curve_place (k,l) h w}) /\
                      (!w. &0 <= dest_frag d w) /\
                      frag_sub d c IN curve_principal_divisors (k,l) h} + 1 =
            CARD (curve_lspace (k,l) h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `?dv:B->(B->bool)frag.
      (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
           ==> dv x IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w})) /\
      (!x w. x IN ring_carrier l /\ ~(x = ring_0 l) /\
             curve_place (k,l) (h:A->B) w
             ==> dest_frag (dv x) w = curve_ord l w x)`
  (X_CHOOSE_THEN `dv:B->(B->bool)frag` STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
      [curve_has_principal_divisors]) THEN
    REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN group_carrier
                (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
          b IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
          ==> frag_add a b IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
              frag_sub a b IN
              group_carrier(free_abelian_group {w | curve_place (k,l) h w})`
  ASSUME_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:(B->bool)frag`; `b:(B->bool)frag`] THEN
    MP_TAC(ISPECL [`a:(B->bool)frag`; `b:(B->bool)frag`] FRAG_SUPPORT_ADD) THEN
    MP_TAC(ISPECL [`a:(B->bool)frag`; `b:(B->bool)frag`] FRAG_SUPPORT_SUB) THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d v. d IN group_carrier
                (free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
          ~curve_place (k,l) h v
          ==> dest_frag d v = &0`
  ASSUME_TAC THENL
   [REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; SUBSET; frag_support] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN ring_carrier l /\ ~(x = ring_0 l) /\
            y IN ring_carrier l /\ ~(y = ring_0 l)
            ==> (frag_add ((dv:B->(B->bool)frag) x) c = frag_add (dv y) c <=>
                 !w. curve_place (k,l) (h:A->B) w
                     ==> curve_ord l w x = curve_ord l w y)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM
        `dest_frag:(B->bool)frag->(B->bool)->int`) THEN
      REWRITE_TAC[DEST_FRAG_ADD; FUN_EQ_THM] THEN
      DISCH_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN ASM_SIMP_TAC[] THEN
      INT_ARITH_TAC;
      DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_DIVISOR_EQ) THEN
      ASM_SIMP_TAC[DEST_FRAG_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{d | d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
         (!w. &0 <= dest_frag d w) /\
         frag_sub d c IN curve_principal_divisors (k,l) h} =
    IMAGE (\x:B. frag_add ((dv:B->(B->bool)frag) x) c)
          (curve_lspace (k,l) (h:A->B) c DELETE ring_0 l)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `d:(B->bool)frag` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_DELETE] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o GEN_REWRITE_RULE I [IN_CURVE_PRINCIPAL_DIVISORS]))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dx"))))) THEN
      EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          CURVE_DIVISOR_EQ) THEN
        ASM_SIMP_TAC[] THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        REMOVE_THEN "dx" (MP_TAC o SPEC `w:B->bool`) THEN
        ASM_SIMP_TAC[DEST_FRAG_ADD; DEST_FRAG_SUB] THEN INT_ARITH_TAC;
        ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
        X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        REMOVE_THEN "dx" (MP_TAC o SPEC `w:B->bool`) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool` o
                      check (is_forall o concl)) THEN
        ASM_REWRITE_TAC[DEST_FRAG_SUB] THEN INT_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST1_TAC
        (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[DEST_FRAG_ADD] THEN
        ASM_CASES_TAC `curve_place (k,l) (h:A->B) w` THEN
        ASM_SIMP_TAC[INT_ADD_LID; INT_LE_REFL];
        REWRITE_TAC[FRAG_MODULE
          `!a c:(B->bool)frag. frag_sub (frag_add a c) c = a`;
          IN_CURVE_PRINCIPAL_DIVISORS] THEN
        ASM_SIMP_TAC[] THEN EXISTS_TAC `x:B` THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(curve_lspace (k,l) (h:A->B) c) =
    CARD(curve_lspace (k,l) h c DELETE ring_0 l) + 1`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_0 l IN curve_lspace (k,l) (h:A->B) c` ASSUME_TAC THENL
     [REWRITE_TAC[curve_lspace; IN_ELIM_THM; RING_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_DELETE] THEN
    MATCH_MP_TAC(ARITH_RULE `~((n:num) = 0) ==> n = n - 1 + 1`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ring_0 l:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `!a b m:num. a = m * b ==> m * b + 1 = a + 1`) THEN
  SUBGOAL_THEN
   `CARD(ring_carrier k DELETE ring_0 k) = CARD(ring_carrier (k:A ring)) - 1`
  (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[CARD_DELETE; RING_0]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x:B. frag_add ((dv:B->(B->bool)frag) x) c`;
    `curve_lspace (k,l) (h:A->B) c DELETE ring_0 l`;
    `ring_carrier (k:A ring) DELETE ring_0 k`] CARD_EQ_IMAGE_MUL_FIBRES)) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[CARD_EQ_CARD; CARD_MUL_FINITE; FINITE_IMAGE; FINITE_DELETE;
                 CARD_MUL_C] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[MULT_SYM]] THEN
  X_GEN_TAC `x0:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x0 IN ring_carrier l /\ ~(x0 = ring_0 l) /\
    !w. curve_place (k,l) (h:A->B) w
        ==> &0 <= curve_ord l w x0 + dest_frag c w`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x0 IN curve_lspace (k,l) (h:A->B) c DELETE ring_0 l` THEN
    REWRITE_TAC[IN_DELETE; curve_lspace; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN curve_lspace (k,l) (h:A->B) c DELETE ring_0 l /\
         frag_add ((dv:B->(B->bool)frag) y) c = frag_add (dv x0) c} =
    IMAGE (\a. ring_mul l ((h:A->B) a) x0) (ring_carrier k DELETE ring_0 k)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `y:B` THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; IN_DELETE] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)
        MP_TAC) THEN
      SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
       [UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) c` THEN
        SIMP_TAC[curve_lspace; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul l y (ring_inv l x0) IN curve_lspace (k,l) (h:A->B) frag_0`
      MP_TAC THENL
       [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV] THEN DISJ2_TAC THEN
        X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                       `ring_inv l x0:B`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x0:B`]
          CURVE_ORD_INV) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                     RING_MUL_RID];
        DISCH_TAC THEN
        UNDISCH_TAC `(h:A->B) a = ring_mul l y (ring_inv l x0)` THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        DISCH_THEN(MP_TAC o SYM) THEN
        ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0]];
      DISCH_THEN(X_CHOOSE_THEN `a:A`
        (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(h:A->B) a IN ring_carrier l /\ ~(h a = ring_0 l)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:A`]
          RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l ((h:A->B) a) x0 IN ring_carrier l /\
        ~(ring_mul l (h a) x0 = ring_0 l)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!w. curve_place (k,l) (h:A->B) w
            ==> curve_ord l w (ring_mul l (h a) x0) = curve_ord l w x0`
      ASSUME_TAC THENL
       [X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                       `(h:A->B) a`; `x0:B`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `a:A`]
          CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_EQ_IMAGE THEN REWRITE_TAC[IN_DELETE] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`l:B ring`; `x0:B`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]);;

let CURVE_EFFECTIVE_CLASS_CARD = prove
 (`!k l (h:A->B) c.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        c IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> (CARD (ring_carrier k) - 1) *
            CARD {d | d IN
                  group_carrier(free_abelian_group
                                {w | curve_place (k,l) h w}) /\
                      (!w. &0 <= dest_frag d w) /\
                      frag_sub d c IN curve_principal_divisors (k,l) h} + 1 =
            CARD (ring_carrier k) EXP
            module_dimension k
             (submodule_generated k (algebra_module (k,l) h)
              (curve_lspace (k,l) h c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_OVER_IMP) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:(B->bool)frag`]
    CURVE_LSPACE_CARD_FINITE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC CURVE_EFFECTIVE_CLASS_COUNT THEN ASM_REWRITE_TAC[]);;
