(* ========================================================================= *)
(* The fixed places of an iterated relative Frobenius, with no new constant. *)
(* For k finite with q elements, k' algebraically closed (no map from k to   *)
(* k' is given), l' = k'(l) and fr a k'-endomorphism of l' with l' algebraic *)
(* over fr(l') and fr(j(x)) = j(x^q), the places w of l' with (restriction   *)
(* along fr)^r w = w are finitely many, and their number is the sum over d   *)
(* dividing r of d times the number of places of l of degree d.              *)
(*                                                                           *)
(* Route: j(h(c)) is a root of X^q - X, so it is algebraic over k' and lies  *)
(* in h'(k') (ALGEBRAIC_OVER_ALGEBRAICALLY_CLOSED), which gives i : k -> k'  *)
(* with j o h = h' o i (CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP).              *)
(* CURVE_FROBENIUS_CONSTANTS_ARE_BASE gives constants k for l, so            *)
(* CURVE_BASE_CHANGE_FIBRE_CARD_CONSTANTS counts the places of l' over each  *)
(* place v (deg v of them) and gives its fibre criterion; no linear          *)
(* disjointness is needed. The r-th iterate of the restriction is the comap  *)
(* along g = fr^r, again a place (CURVE_RESTRICT_ALONG_ITER,                 *)
(* CURVE_PLACE_RESTRICT_ALONG_ITER), and g(j(x)) = j(x^(q^r))                *)
(* (CURVE_RELATIVE_FROBENIUS_ITER). A fixed place w is rational over k', so  *)
(* j(f) - h'(a) lies in its maximal ideal m for some a, and g preserves m:   *)
(* j(f^(q^r)) - j(f) is in m whenever j(f) is in w                           *)
(* (CURVE_RELATIVE_FROBENIUS_FIXED_RESIDUE). Were j(l) inside w, a           *)
(* transcendental x of l would satisfy x^(q^r) = x; so w lies over a place v *)
(* of l, every residue of v is fixed by z |-> z^(q^r), and deg v divides r   *)
(* (CURVE_PLACE_RESIDUE_POW_FIXED_DIVIDES, from Library/finite_fields.ml's   *)
(* FINITE_FIELD_POW_CARD_EXP; CURVE_RELATIVE_FROBENIUS_FIXED_DEGREE).        *)
(* Conversely, over a place v whose degree divides r, the comap of w along g *)
(* is a place over v with the nonunits j(f) - h'(a) of w, so it is w         *)
(* (CURVE_RELATIVE_FROBENIUS_FIBRE_FIXED). The count regroups along the      *)
(* restriction to l and the degrees (CARD_REGROUP_FIBRES_NSUM_FINITE,        *)
(* curveconstdiff.ml's CARD_REGROUP_FIBRES_NSUM with FINITE s added).        *)
(*                                                                           *)
(* The fields k, l, k', l' come with homomorphisms h, h', j; a               *)
(* k'-endomorphism is a ring homomorphism fr with fr(h' c) = h' c, and l'    *)
(* algebraic over fr(l') is algebraic_extension (l',l') fr; the restriction  *)
(* along fr is the comap {y | y IN ring_carrier l' /\ fr y IN u}. Every      *)
(* hypothesis is used; ring_homomorphism (l',l') fr also follows from        *)
(* algebraic_extension (l',l') fr.                                           *)
(* ========================================================================= *)

needs "FLT/curveconstfibre.ml";;
needs "FLT/curvefinitefield.ml";;

(* ------------------------------------------------------------------------- *)
(* Constants of a finite field                                               *)
(* ------------------------------------------------------------------------- *)

(* x^n = x with 2 <= n makes x algebraic over k                              *)
let ALGEBRAIC_OVER_POW_FIXED = prove
 (`!k l (h:A->B) x n.
        field_extension (k,l) h /\ x IN ring_carrier l /\ 2 <= n /\
        ring_pow l x n = x
        ==> algebraic_over (k,l) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  ASM_CASES_TAC `x:B = ring_0 l` THENL
   [ASM_MESON_TAC[ALGEBRAIC_OVER_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. n = SUC m /\ ~(m = 0)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `(n:num) - 1` THEN UNDISCH_TAC `2 <= (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`; `m:num`]
    ALGEBRAIC_OVER_POW_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_pow l (x:B) m = ring_1 l` SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    EXISTS_TAC `l:B ring` THEN EXISTS_TAC `x:B` THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_1;
                 RING_MUL_RID] THEN
    UNDISCH_TAC `ring_pow l (x:B) n = x` THEN
    ASM_REWRITE_TAC[ring_pow];
    ASM_SIMP_TAC[ALGEBRAIC_OVER_1]]);;

(* For k finite and k' algebraically closed, j o h factors through h': each  *)
(* j(h(c)) is a root of X^q - X, hence algebraic over k', hence in h'(k')    *)
let CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\ FINITE (ring_carrier k) /\
        algebraically_closed_field k'
        ==> ?i. field_extension (k,k') i /\
                !c. c IN ring_carrier k ==> j(h c) = h'(i c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_monomorphism (k,l) (h:A->B) /\ ring_monomorphism (k',l') (h':C->D) /\
    ring_monomorphism (l,l') (j:B->D) /\
    ring_homomorphism (k,l) h /\ ring_homomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,l') ((j:B->D) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(j:B->D) o (h:A->B)`; `h':C->D`; `k:A ring`; `k':C ring`;
                 `l':D ring`] RING_HOMOMORPHISM_MONOMORPHISM_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:A` THEN
    DISCH_TAC THEN MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      ALGEBRAIC_OVER_ALGEBRAICALLY_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_OVER_POW_FIXED THEN
    EXISTS_TAC `CARD(ring_carrier(k:A ring))` THEN
    ASM_SIMP_TAC[FINITE_FIELD_CARD_GE_2] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l':D ring`; `(j:B->D) o (h:A->B)`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`c:A`; `CARD(ring_carrier(k:A ring))`]) THEN
    ASM_SIMP_TAC[FINITE_FIELD_ELEMENT_POW] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_THEN(X_CHOOSE_THEN `i:A->C` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `i:A->C` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  ASM_SIMP_TAC[field_extension; ring_monomorphism] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
  REWRITE_TAC[ring_monomorphism] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Nonunits under comaps and iterated restrictions                           *)
(* ------------------------------------------------------------------------- *)

(* the maximal ideal of a comap v of w along a field monomorphism g is the   *)
(* preimage of that of w                                                     *)
let RING_MONOMORPHISM_COMAP_NONUNIT = prove
 (`!(l:B ring) (l':C ring) (g:B->C) v w y.
        field l /\ ring_monomorphism (l,l') g /\
        (!x. x IN ring_carrier l ==> (x IN v <=> g x IN w)) /\
        y IN ring_carrier l
        ==> (y IN {z | z IN v /\ (z = ring_0 l \/ ~(ring_inv l z IN v))} <=>
             g y IN {z | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))})`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_inv l (y:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`] FIELD_HOMOMORPHISM_INV)
      THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(ISPECL [`l:B ring`; `l':C ring`; `g:B->C`; `y:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* the n-th iterate of the restriction along fr is the comap along fr^n      *)
let CURVE_RESTRICT_ALONG_ITER = prove
 (`!(l':D ring) (fr:D->D) w n.
        ring_homomorphism (l',l') fr /\ w SUBSET ring_carrier l'
        ==> ITER n (\u. {y | y IN ring_carrier l' /\ fr y IN u}) w =
            {y | y IN ring_carrier l' /\ ITER n fr y IN w}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ITER] THEN ASM SET_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER] THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  REWRITE_TAC[CONJUNCT2 ITER_ALT; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `y:D` THEN ASM_CASES_TAC `(y:D) IN ring_carrier l'` THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* the restriction along a k'-endomorphism fr of l', with l' algebraic over  *)
(* fr(l'), is a place over k'                                                *)
let CURVE_PLACE_RESTRICT_ALONG_ALGEBRAIC = prove
 (`!k' l' (h':C->D) fr w.
        field_extension (k',l') h' /\ algebraic_extension (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        curve_place (k',l') h' w
        ==> curve_place (k',l') h' {y | y IN ring_carrier l' /\ fr y IN w}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                 `fr:D->D`; `w:D->bool`] CURVE_PLACE_RESTRICT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `curve_place (k',l') (h':C->D) w` THEN
  REWRITE_TAC[curve_place; o_THM] THEN ASM_SIMP_TAC[]);;

(* so are its iterates                                                       *)
let CURVE_PLACE_RESTRICT_ALONG_ITER = prove
 (`!k' l' (h':C->D) fr w n.
        field_extension (k',l') h' /\ algebraic_extension (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        curve_place (k',l') h' w
        ==> curve_place (k',l') h'
             (ITER n (\u. {y | y IN ring_carrier l' /\ fr y IN u}) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN BETA_TAC THEN
  MATCH_MP_TAC CURVE_PLACE_RESTRICT_ALONG_ALGEBRAIC THEN ASM_REWRITE_TAC[]);;

(* the iterates of fr: monomorphisms fixing h'(k') and acting as             *)
(* x |-> x^(q^n) on l                                                        *)
let CURVE_RELATIVE_FROBENIUS_ITER = prove
 (`!(k:A ring) l k' l' (h':C->D) (j:B->D) fr n.
        ring_monomorphism (l',l') fr /\ ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k))))
        ==> ring_monomorphism (l',l') (ITER n fr) /\
            (!c. c IN ring_carrier k' ==> ITER n fr (h' c) = h' c) /\
            (!x. x IN ring_carrier l
                 ==> ITER n fr (j x) =
                     j (ring_pow l x (CARD (ring_carrier k) EXP n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ITER_POINTLESS; RING_MONOMORPHISM_I; I_THM; EXP;
                 RING_POW_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "c") (LABEL_TAC "x"))) THEN
  REWRITE_TAC[ITER_POINTLESS; o_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `l':D ring` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `c:C` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    USE_THEN "x" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
      `(x:B) IN ring_carrier l`)]) THEN
    SUBGOAL_THEN
     `ring_pow l (x:B) (CARD(ring_carrier(k:A ring)) EXP n) IN
      ring_carrier l`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_POW; EXP] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Residues and fixed places                                                 *)
(* ------------------------------------------------------------------------- *)

(* Over a finite k with q elements, every x in v has x^(q^n) - x in the      *)
(* maximal ideal iff deg v divides n (the residue field has q^(deg v)        *)
(* elements; FINITE_FIELD_POW_CARD_EXP)                                      *)
let CURVE_PLACE_RESIDUE_POW_FIXED_DIVIDES = prove
 (`!k l (h:A->B) v n.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_place (k,l) h v /\ ~(curve_place_degree (k,l) h v = 0)
        ==> ((!x. x IN v
                  ==> ring_sub l (ring_pow l x (CARD(ring_carrier k) EXP n)) x
                      IN {y | y IN v /\
                              (y = ring_0 l \/ ~(ring_inv l y IN v))}) <=>
             curve_place_degree (k,l) h v divides n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  ABBREV_TAC
   `m = {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`]
    CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (subring_generated l v) (m:B->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_coset (subring_generated l v) m o (h:A->B)`;
                   `k:A ring`;
                   `quotient_ring (subring_generated l v) (m:B->bool)`]
      FINITE_FINITE_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `m:B->bool`] CURVE_PLACE_FINITE_RESIDUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `m:B->bool`]
    CURVE_PLACE_DEGREE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ring_coset (subring_generated l v) m o (h:A->B)`;
                 `k:A ring`;
                 `quotient_ring (subring_generated l v) (m:B->bool)`;
                 `n:num`] FINITE_FIELD_POW_CARD_EXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; FORALL_IN_GSPEC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`;
                 `quotient_ring (subring_generated l v) (m:B->bool)`;
                 `ring_coset (subring_generated l v) (m:B->bool)`]
    RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  SUBGOAL_THEN
   `!x:B. x IN v
          ==> (ring_coset (subring_generated l v) m
                (ring_pow (subring_generated l v) x
                   (CARD(ring_carrier (k:A ring)) EXP n)) =
               ring_coset (subring_generated l v) m x <=>
               ring_sub l (ring_pow l x (CARD(ring_carrier k) EXP n)) x IN m)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated l (v:B->bool)`; `m:B->bool`;
                 `ring_pow l (x:B) (CARD(ring_carrier (k:A ring)) EXP n)`;
                 `x:B`] RING_COSET_EQ) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_SUB_SUBRING_GENERATED;
               RING_POW_SUBRING_GENERATED; IN_SUBRING_POW]);;

(* At a rational place w fixed by g (g(y) in w iff y in w), with g = I on    *)
(* h'(k') and g(j(x)) = j(x^Q): j(f^Q) - j(f) is in the maximal ideal of w   *)
(* when j(f) is in w (j(f) - h'(a) is in it for some a, and so is its image  *)
(* under g)                                                                  *)
let CURVE_RELATIVE_FROBENIUS_FIXED_RESIDUE = prove
 (`!k' l' l (h':C->D) (j:B->D) g Q w f.
        field_extension (k',l') h' /\ ring_homomorphism (l,l') j /\
        ring_monomorphism (l',l') g /\
        curve_place (k',l') h' w /\ curve_place_degree (k',l') h' w = 1 /\
        (!y. y IN ring_carrier l' ==> (g y IN w <=> y IN w)) /\
        (!c. c IN ring_carrier k' ==> g (h' c) = h' c) /\
        (!x. x IN ring_carrier l ==> g (j x) = j (ring_pow l x Q)) /\
        f IN ring_carrier l /\ j f IN w
        ==> ring_sub l' (j (ring_pow l f Q)) (j f) IN
            {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field (l':D ring) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (l',l') (g:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                 `{y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`;
                 `(j:B->D) f`] CURVE_EVAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(h':C->D) a IN ring_carrier l' /\ (j:B->D) f IN ring_carrier l' /\
    j(ring_pow l f Q) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((h':C->D) a) ((j:B->D)(ring_pow l f Q)) IN
    {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `g:D->D`; `w:D->bool`;
                   `w:D->bool`; `ring_sub l' ((h':C->D) a) ((j:B->D) f)`]
      RING_MONOMORPHISM_COMAP_NONUNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `g:D->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `(h':C->D) a IN ring_carrier l'`)
      (ASSUME `(j:B->D) f IN ring_carrier l'`))]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D)(ring_pow l f Q)) (j f) =
    ring_sub (subring_generated l' w)
     (ring_sub l' ((h':C->D) a) (j f)) (ring_sub l' (h' a) (j(ring_pow l f
         Q)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    UNDISCH_TAC `(h':C->D) a IN ring_carrier l'` THEN
    UNDISCH_TAC `(j:B->D) f IN ring_carrier l'` THEN
    UNDISCH_TAC `(j:B->D)(ring_pow l f Q) IN ring_carrier l'` THEN
    SPEC_TAC(`(j:B->D)(ring_pow l f Q)`,`z3:D`) THEN
    SPEC_TAC(`(j:B->D) f`,`z2:D`) THEN SPEC_TAC(`(h':C->D) a`,`z1:D`) THEN
    RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]]);;

(* A place w of l' fixed by g (g = I on h'(k'), g(j(x)) = j(x^(q^n))) lies   *)
(* over a place v of l (were j(l) inside w, a transcendental x would have    *)
(* x^(q^n) = x), and deg v divides n                                         *)
let CURVE_RELATIVE_FROBENIUS_FIXED_DEGREE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) g n w.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        ring_monomorphism (l',l') g /\
        (!c. c IN ring_carrier k' ==> g (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> g (j x) = j (ring_pow l x (CARD (ring_carrier k) EXP n))) /\
        ~(n = 0) /\ curve_place (k',l') h' w /\
        (!y. y IN ring_carrier l' ==> (g y IN w <=> y IN w))
        ==> curve_place (k,l) h {y | y IN ring_carrier l /\ j y IN w} /\
            curve_place_degree (k,l) h {y | y IN ring_carrier l /\ j y IN w}
            divides n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `curve_place_degree (k',l') (h':C->D) w = 1` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[curve_over];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring)) EXP n` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 <= x <=> ~(x = 0) /\ ~(x = 1)`;
                    EXP_EQ_0; EXP_EQ_1] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q = CARD(ring_carrier (k:A ring)) EXP n` THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier l /\ (j:B->D) f IN w
        ==> ring_sub l' (j (ring_pow l f Q)) (j f) IN
            {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l:B ring`; `h':C->D`;
                         `j:B->D`; `g:D->D`]
                             CURVE_RELATIVE_FROBENIUS_FIXED_RESIDUE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier l
        ==> (x IN {y | y IN ring_carrier l /\ (j:B->D) y IN w} <=> j x IN w)`
  ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `j:B->D`; `w:D->bool`]
      CURVE_PLACE_RESTRICT_NE) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT; NOT_EXISTS_THM] THEN
    X_GEN_TAC `x:B` THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[transcendental_over] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!y:B. y IN ring_carrier l ==> (j:B->D) y IN w`
    (LABEL_TAC "all") THENL
     [UNDISCH_TAC
       `{y | y IN ring_carrier l /\ (j:B->D) y IN w} = ring_carrier l` THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow l (x:B) Q IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:B->D) (ring_sub l (ring_pow l x Q) x) IN
      {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
        RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
        (ASSUME `ring_pow l (x:B) Q IN ring_carrier l`)
        (ASSUME `(x:B) IN ring_carrier l`))]) THEN
      USE_THEN "key" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "key" (K ALL_TAC) THEN
    ABBREV_TAC `z = ring_sub l (ring_pow l (x:B) Q) x` THEN
    SUBGOAL_THEN `(z:B) IN ring_carrier l` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    ASM_CASES_TAC `z = ring_0 (l:B ring)` THENL
     [UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) x` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC ALGEBRAIC_OVER_POW_FIXED THEN
      EXISTS_TAC `Q:num` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `z = ring_0 (l:B ring)` THEN EXPAND_TAC "z" THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0];
      ALL_TAC] THEN
    UNDISCH_TAC
     `(j:B->D) z IN
      {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `z:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z:B`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_INV];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                 `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`; `n:num`]
    CURVE_PLACE_RESIDUE_POW_FIXED_DIVIDES) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `x:B` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
  SUBGOAL_THEN `ring_pow l (x:B) Q IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                 `{y | y IN ring_carrier l /\ (j:B->D) y IN w}`; `w:D->bool`;
                 `ring_sub l (ring_pow l (x:B) Q) x`]
                     RING_MONOMORPHISM_COMAP_NONUNIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `ring_pow l (x:B) Q IN ring_carrier l`)
    (ASSUME `(x:B) IN ring_carrier l`))]) THEN
  USE_THEN "key" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A place w of l' over a place v whose degree divides n is fixed by g: the  *)
(* comap w' of w along g is a place over v too, and every nonunit            *)
(* j(f) - h'(a) of w is one of w' (j(f^(q^n)) - j(f) is in the maximal ideal *)
(* of w), so the fibre criterion gives w' = w                                *)
let CURVE_RELATIVE_FROBENIUS_FIBRE_FIXED = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) g n v w.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\ FINITE (ring_carrier k) /\
        ring_monomorphism (l',l') g /\
        (!c. c IN ring_carrier k' ==> g (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> g (j x) = j (ring_pow l x (CARD (ring_carrier k) EXP n))) /\
        ~(n = 0) /\
        curve_place (k,l) h v /\ ~(curve_place_degree (k,l) h v = 0) /\
        curve_place_degree (k,l) h v divides n /\
        curve_place (k',l') h' w /\
        {y | y IN ring_carrier l /\ j y IN w} = v /\
        curve_place (k',l') h' {y | y IN ring_carrier l' /\ g y IN w} /\
        (!w1 w2. curve_place (k',l') h' w1 /\ curve_place (k',l') h' w2 /\
                 {y | y IN ring_carrier l /\ j y IN w1} = v /\
                 {y | y IN ring_carrier l /\ j y IN w2} = v /\
                 (!f a. f IN v /\ a IN ring_carrier k' /\
                        ring_sub l' (j f) (h' a) IN w1 /\
                        (ring_sub l' (j f) (h' a) = ring_0 l' \/
                         ~(ring_inv l' (ring_sub l' (j f) (h' a)) IN w1))
                        ==> ring_sub l' (j f) (h' a) IN w2 /\
                            (ring_sub l' (j f) (h' a) = ring_0 l' \/
                             ~(ring_inv l' (ring_sub l' (j f) (h' a)) IN
                               w2)))
                 ==> w1 = w2)
        ==> {y | y IN ring_carrier l' /\ g y IN w} = w`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "inj" o check (fun th ->
    is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 2 &&
    type_of(fst(dest_forall(concl th))) = `:D->bool`)) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j /\
    ring_homomorphism (l',l') (g:D->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`]
    CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l ==> (y IN v <=> (j:B->D) y IN w)`
  (LABEL_TAC "cv") THENL
   [UNDISCH_TAC `{y | y IN ring_carrier l /\ (j:B->D) y IN w} = v` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `w' = {y | y IN ring_carrier l' /\ (g:D->D) y IN w}` THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l' ==> (y IN w' <=> (g:D->D) y IN w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w'" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `Q = CARD(ring_carrier (k:A ring)) EXP n` THEN
  SUBGOAL_THEN `~(Q = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[EXP_EQ_0] THEN
    MP_TAC(ISPEC `k:A ring` FINITE_FIELD_CARD_GE_2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN v
          ==> ring_sub l (ring_pow l x Q) x IN
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`
  (LABEL_TAC "res") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `n:num`]
      CURVE_PLACE_RESIDUE_POW_FIXED_DIVIDES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `{y | y IN ring_carrier l' /\ (g:D->D) y IN w} = w'` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `ring_pow l (y:B) Q IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:B->D) y IN ring_carrier l'` (fun th -> REWRITE_TAC[th])
    THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:D->D)((j:B->D) y) = j(ring_pow l y Q)` SUBST1_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "cv" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `ring_pow l (y:B) Q IN ring_carrier l`))]) THEN
    EQ_TAC THEN DISCH_TAC THENL
     [MATCH_MP_TAC(ISPECL [`l:B ring`; `v:B->bool`; `y:B`; `Q:num`]
        VALUATION_SUBRING_POW_IN) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_SUBRING_POW]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:B`; `a:C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(f:B) IN ring_carrier l /\ (h':C->D) a IN ring_carrier l' /\
    (j:B->D) f IN ring_carrier l' /\
    ring_pow l f Q IN ring_carrier l /\
    j (ring_pow l f Q) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_POW; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `g:D->D`; `w':D->bool`;
                 `w:D->bool`; `ring_sub l' ((j:B->D) f) ((h':C->D) a)`]
    RING_MONOMORPHISM_COMAP_NONUNIT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `g:D->D`]
    RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th (CONJ
    (ASSUME `(j:B->D) f IN ring_carrier l'`)
    (ASSUME `(h':C->D) a IN ring_carrier l'`))]) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated l' w)
     {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
    MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`]
      CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D)(ring_pow l f Q)) (j f) IN
    {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
      (ASSUME `ring_pow l (f:B) Q IN ring_carrier l`)
      (ASSUME `(f:B) IN ring_carrier l`)))]) THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `v:B->bool`;
                   `w:D->bool`; `ring_sub l (ring_pow l (f:B) Q) f`]
      RING_MONOMORPHISM_COMAP_NONUNIT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "res" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D) f) ((h':C->D) a) IN
    {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D)(ring_pow l f Q)) ((h':C->D) a) IN
    {y:D | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  (fun th -> MP_TAC th THEN REWRITE_TAC[IN_ELIM_THM]) THEN
  SUBGOAL_THEN
   `ring_sub l' ((j:B->D)(ring_pow l f Q)) ((h':C->D) a) =
    ring_add (subring_generated l' w)
     (ring_sub l' (j(ring_pow l f Q)) (j f)) (ring_sub l' (j f) (h' a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
      SUBRING_GENERATED))))] THEN
    UNDISCH_TAC `(h':C->D) a IN ring_carrier l'` THEN
    UNDISCH_TAC `(j:B->D) f IN ring_carrier l'` THEN
    UNDISCH_TAC `(j:B->D)(ring_pow l f Q) IN ring_carrier l'` THEN
    SPEC_TAC(`(j:B->D)(ring_pow l f Q)`,`z3:D`) THEN
    SPEC_TAC(`(j:B->D) f`,`z2:D`) THEN SPEC_TAC(`(h':C->D) a`,`z1:D`) THEN
    RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The count                                                                 *)
(* ------------------------------------------------------------------------- *)

(* A count regrouped along a map rm into a finite set t whose fibres have    *)
(* dg(y) elements, then along the values of dg (the regrouping lemma of      *)
(* curveconstdiff.ml, outside this closure, with FINITE s added)             *)
let CARD_REGROUP_FIBRES_NSUM_FINITE = prove
 (`!(s:X->bool) (t:Y->bool) (rm:X->Y) (dg:Y->num) dd (c:num->num).
        FINITE t /\ (!x. x IN s ==> rm x IN t) /\
        (!y. y IN t ==> FINITE {x | x IN s /\ rm x = y} /\
                        CARD {x | x IN s /\ rm x = y} = dg y) /\
        (!y. y IN t ==> dg y IN dd) /\
        (!d. d IN dd ==> CARD {y | y IN t /\ dg y = d} = c d)
        ==> FINITE s /\ CARD s = nsum dd (\d. d * c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (s:X->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `s = {x:X | x IN s /\ (rm:X->Y) x IN t}` SUBST1_TAC THENL
     [ASM SET_TAC[];
      MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  MP_TAC(ISPECL [`rm:X->Y`; `\x:X. 1`; `s:X->bool`; `t:Y->bool`]
    NSUM_GROUP) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS `nsum t (dg:Y->num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `y:Y` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`dg:Y->num`; `dg:Y->num`; `t:Y->bool`; `dd:num->bool`]
    NSUM_GROUP) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `nsum {y:Y | y IN t /\ dg y = d} (\y. d)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ASM_SIMP_TAC[NSUM_CONST; FINITE_RESTRICT] THEN ARITH_TAC]);;

let CURVE_FROBENIUS_FIXED_PLACES_COUNT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr r.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        algebraic_extension (l',l') fr /\
        (!x. x IN ring_carrier l
             ==> fr (j x) =
                 j (ring_pow l x (CARD (ring_carrier k)))) /\
        0 < r
        ==> FINITE
             {w | curve_place (k',l') h' w /\
                  ITER r (\u. {y | y IN ring_carrier l' /\ fr y IN u}) w =
                  w} /\
            CARD
             {w | curve_place (k',l') h' w /\
                  ITER r (\u. {y | y IN ring_carrier l' /\ fr y IN u}) w =
                  w} =
            nsum {d:num | d divides r}
                 (\d. d * CARD {v | curve_place (k,l) h v /\
                                    curve_place_degree (k,l) h v = d})`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (l,l') (j:B->D) /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `perfect_field (k:A ring) /\ ~((r:num) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `j:B->D`]
                     CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `curve_lspace (k,l) (h:A->B) frag_0 = IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `j:B->D`; `fr:D->D`]
      CURVE_FROBENIUS_CONSTANTS_ARE_BASE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(GEN `v:B->bool` (ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `v:B->bool`]
    CURVE_BASE_CHANGE_FIBRE_CARD_CONSTANTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fib") THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h':C->D`; `j:B->D`; `fr:D->D`; `r:num`]
                     CURVE_RELATIVE_FROBENIUS_ITER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{w | curve_place (k',l') (h':C->D) w /\
         ITER r (\u. {y | y IN ring_carrier l' /\ (fr:D->D) y IN u}) w = w} =
    {w | curve_place (k',l') h' w /\
         {y | y IN ring_carrier l' /\ ITER r fr y IN w} = w}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:D->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `curve_place (k',l') (h':C->D) w` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l':D ring`; `fr:D->D`; `w:D->bool`; `r:num`]
      CURVE_RESTRICT_ALONG_ITER) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`{w | curve_place (k',l') (h':C->D) w /\
          {y | y IN ring_carrier l' /\ ITER r (fr:D->D) y IN w} = w}`;
    `{v | curve_place (k,l) (h:A->B) v /\
          curve_place_degree (k,l) h v divides r}`;
    `\w. {y | y IN ring_carrier l /\ (j:B->D) y IN w}`;
    `curve_place_degree (k,l) (h:A->B)`;
    `{d:num | d divides r}`;
    `\d. CARD {v | curve_place (k,l) (h:A->B) v /\
                   curve_place_degree (k,l) h v = d}`]
   CARD_REGROUP_FIBRES_NSUM_FINITE)) THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{v | v IN {v | curve_place (k,l) (h:A->B) v} /\
           curve_place_degree (k,l) h v IN {d:num | d divides r}}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN
      ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CURVE_PLACES_OF_DEGREE_FINITE_PRINCIPAL THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `(d:num) divides r` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    X_GEN_TAC `w:D->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                   `ITER r (fr:D->D)`; `r:num`; `w:D->bool`]
      CURVE_RELATIVE_FROBENIUS_FIXED_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC
     `{y | y IN ring_carrier l' /\ ITER r (fr:D->D) y IN w} = w` THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "fib" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `curve_place (k,l) (h:A->B) v`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "inj"))) THEN
    MATCH_MP_TAC(MESON[]
     `!(s:(D->bool)->bool) t n. s = t /\ FINITE t /\ CARD t = n
                                ==> FINITE s /\ CARD s = n`) THEN
    EXISTS_TAC
     `{w | curve_place (k',l') (h':C->D) w /\
           {y | y IN ring_carrier l /\ (j:B->D) y IN w} = v}` THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:D->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(curve_place_degree (k,l) (h:A->B) v = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[curve_over]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k',l') (h':C->D)
       {y | y IN ring_carrier l' /\ ITER r (fr:D->D) y IN w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `fr:D->D`; `w:D->bool`; `r:num`]
        CURVE_RESTRICT_ALONG_ITER) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC CURVE_PLACE_RESTRICT_ALONG_ITER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                         `h:A->B`; `h':C->D`; `j:B->D`; `ITER r (fr:D->D)`;
                         `r:num`; `v:B->bool`; `w:D->bool`]
      CURVE_RELATIVE_FROBENIUS_FIBRE_FIXED) THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[IN_ELIM_THM];
    X_GEN_TAC `d:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `v:B->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;
