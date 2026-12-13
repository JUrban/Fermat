(* ========================================================================= *)
(* The fibre of the constant field extension over a place, and Kahler        *)
(* coefficients under it (steps of the residue theorem over a perfect        *)
(* field).                                                                   *)
(*                                                                           *)
(* Setting (curvebasechange.ml): l a function field over a perfect k whose   *)
(* constants are k, j : l -> L with L algebraically closed, k' the algebraic *)
(* closure of k in L and l' = k'(j l), a function field over k'. Over a      *)
(* place v of l the places w of l' are finitely many and unramified, and w   *)
(* |-> (the value at w of j y, for y in O_v) is a bijection onto the         *)
(* k-embeddings of the residue field of v into k' (CURVE_BASE_CHANGE_FIBRE,  *)
(* by counting at finite Galois levels: labels by the roots of the minimal   *)
(* polynomial of a lift of a primitive element, Galois transitivity, the     *)
(* residue-field bound and the fundamental identity); hence deg v places     *)
(* (CURVE_BASE_CHANGE_FIBRE_CARD) and the values of j y over the fibre sum   *)
(* to the trace of its residue class (CURVE_BASE_CHANGE_FIBRE_TRACE). The    *)
(* constants hypothesis is needed: for l = Q(sqrt 2)(x) the place x = 0 has  *)
(* degree 2 and only one place of k'(x) over it.                             *)
(*                                                                           *)
(* The Kahler map Omega(l/k) -> Omega(l'/k') (kahler_lift of z |-> d(j z))   *)
(* is j-semilinear and sends dz to d(j z) (CURVE_BASE_CHANGE_KAHLER_MAP),    *)
(* and the coefficient of the image of om on d(j t) is j of the coefficient  *)
(* of om on dt (CURVE_BASE_CHANGE_KAHLER_COEFF).                             *)
(*                                                                           *)
(* The residue field of v is quotient_ring (subring_generated l v) of its    *)
(* maximal ideal, with k acting through the class map composed with h; the   *)
(* k-embeddings into k' are ring_homomorphism_extensions; a place w of l'    *)
(* over v has !y. y IN ring_carrier l ==> (j y IN w <=> y IN v).             *)
(* ========================================================================= *)
(* Pruned for this repository: 26 of the 30 theorems of this file are kept.  *)

needs "FLT/curvebasechange.ml";;

(* ------------------------------------------------------------------------- *)
(* Counting at a finite Galois level                                         *)
(* ------------------------------------------------------------------------- *)

(* n <= d f for every place, sum e f <= n and d <= #places: e = 1 *)
let NSUM_FIBRE_COUNT = prove
 (`!(s:X->bool) (e:X->num) (f:X->num) d n m.
        FINITE s /\ d <= m /\ m <= CARD s /\ 0 < n /\
        (!x. x IN s ==> 1 <= e x /\ n <= d * f x) /\
        nsum s (\x. e x * f x) <= n
        ==> (!x. x IN s ==> e x = 1) /\ CARD s = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:X. x IN s ==> (d:num) * (f:X->num) x <= d * ((e:X->num) x * f x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN REWRITE_TAC[LE_MULT_LCANCEL] THEN
    DISJ2_TAC THEN MATCH_MP_TAC(ARITH_RULE `1 * a <= b ==> a <= b:num`) THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsum (s:X->bool) (\x. n) <= nsum s (\x. d * f x)`
  ASSUME_TAC THENL [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (s:X->bool) (\x. d * f x) <= nsum s (\x. d * (e x * f x))`
  ASSUME_TAC THENL [MATCH_MP_TAC NSUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `d * nsum (s:X->bool) (\x. e x * f x) <= d * n /\
    d * n <= m * n /\ m * n <= CARD(s:X->bool) * n`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL]; ALL_TAC] THEN
  SUBGOAL_THEN `nsum (s:X->bool) (\x. n) = CARD s * n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSUM_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum (s:X->bool) (\x. d * (e x * f x)) = d * nsum s (\x. e x * f x)`
  ASSUME_TAC THENL [REWRITE_TAC[NSUM_LMUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:X. x IN s ==> (d:num) * ((e:X->num) x * (f:X->num) x) = d * f x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `a <= b /\ ~(a < b) ==> b = a:num`) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:X. (d:num) * (f:X->num) x`;
                   `\x:X. (d:num) * ((e:X->num) x * (f:X->num) x)`;
                   `s:X->bool`]
      NSUM_LT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `CARD(s:X->bool) * n <= m * n` MP_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LE_MULT_RCANCEL; LT_NZ; LE_REFL] THEN
      ASM_ARITH_TAC]] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= e(x:X) /\ n <= d * f x /\ d * (e x * f x) = d * f x`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(f(x:X) = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN UNDISCH_TAC `(n:num) <= d * f(x:X)` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(d:num) * (e x * f x) = d * f(x:X)` THEN
  ASM_REWRITE_TAC[EQ_MULT_LCANCEL] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `x = 1 * x`] THEN
  ASM_REWRITE_TAC[EQ_MULT_RCANCEL]);;

(* a finite Galois e linearly disjoint from j(l): e(j l) is Galois over *)
(* l with group Gal(e/k)                                                     *)
let CURVE_BASE_CHANGE_COMPOSITUM = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) e.
        field_extension (k,l) h /\ field_extension (l,L) j /\
        e subfield_of L /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        finite_extension (k,subfield_generated L e) (j o h) /\
        galois_extension (k,subfield_generated L e) (j o h) /\
        e INTER IMAGE j (ring_carrier l) = IMAGE (j o h) (ring_carrier k)
        ==> field_extension
             (k,subfield_generated L (e UNION IMAGE j (ring_carrier l)))
             (j o h) /\
            field_extension
             (l,subfield_generated L (e UNION IMAGE j (ring_carrier l))) j /\
            finite_extension
             (l,subfield_generated L (e UNION IMAGE j (ring_carrier l))) j /\
            galois_extension
             (l,subfield_generated L (e UNION IMAGE j (ring_carrier l))) j /\
            extension_degree
             (l,subfield_generated L (e UNION IMAGE j (ring_carrier l))) j =
            extension_degree (k,subfield_generated L e) (j o h) /\
            (!s. s IN group_carrier
                       (galois_group (k,subfield_generated L e) (j o h))
                 ==> ?t. t IN group_carrier
                               (galois_group
                                 (l,subfield_generated L
                                      (e UNION IMAGE j (ring_carrier l))) j) /\
                         !x. x IN e ==> t x = s x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `t = IMAGE (j:B->C) (ring_carrier l)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l:B ring,L:C ring) j`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:C->bool) subfield_of L` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`; `L:C ring`]
      RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k) SUBSET t`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k) subfield_of L`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> is_eq(concl th) && is_binary "INTER" (lhs(concl th))))
    THEN ASM_SIMP_TAC[SUBFIELD_OF_INTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `L:C ring`; `e:C->bool`;
                 `t:C->bool`] GALOIS_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `L:C ring`; `e:C->bool`;
                 `t:C->bool`] GALOIS_COMPOSITUM_DISJOINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `L:C ring`; `e:C->bool`;
                 `t:C->bool`] GALOIS_COMPOSITUM_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L t) = (t:C->bool)` ASSUME_TAC
  THENL [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (l,subfield_generated L (e UNION t)) (j:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_group (l,subfield_generated L (e UNION t)) (j:B->C) =
    galois_group (subfield_generated L t,subfield_generated L (e UNION t)) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_GROUP_EQ_IMAGE THEN ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `extension_degree (l,subfield_generated L (e UNION t)) (j:B->C) =
    extension_degree
     (subfield_generated L t,subfield_generated L (e UNION t)) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN ASM_REWRITE_TAC[IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension (l,subfield_generated L (e UNION t)) (j:B->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `l:B ring`;
                   `subfield_generated (L:C ring) t`;
                   `subfield_generated (L:C ring) (e UNION t)`]
      FINITE_EXTENSION_EQ_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION] THEN
      ASM_REWRITE_TAC[IMAGE_I];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`;
                   `subfield_generated (L:C ring) (e UNION t)`]
      FIELD_EXTENSION_TRANS) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`j:B->C`; `l:B ring`;
                   `subfield_generated (L:C ring) (e UNION t)`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    MP_TAC(ISPECL [`I:C->C`; `subfield_generated (L:C ring) t`;
                   `subfield_generated (L:C ring) (e UNION t)`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`I:C->C`; `(j:B->C) o (h:A->B)`;
                   `subfield_generated (L:C ring)
                     (IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k))`;
                   `k:A ring`;
                   `subfield_generated (L:C ring) e`]
      EXTENSION_DEGREE_EQ_IMAGE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD];
    X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM] o
      check (fun th -> is_comb(concl th) &&
             can (find_term ((=) `k:A ring`)) (concl th))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `s:C->C`) THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:C->C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]]);;

(* the finite level: places of e(j l) over v are labelled by R               *)
(* bijectively and are unramified                                            *)
let CURVE_BASE_CHANGE_LEVEL = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) e l1 v c R.
        field_extension (k,l) h /\ field_extension (l,L) j /\
        curve_place (k,l) h v /\ ~(curve_place_degree (k,l) h v = 0) /\
        e subfield_of L /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        finite_extension (k,subfield_generated L e) (j o h) /\
        galois_extension (k,subfield_generated L e) (j o h) /\
        e INTER IMAGE j (ring_carrier l) = IMAGE (j o h) (ring_carrier k) /\
        (!x. x IN e ==> algebraic_over (k,L) (j o h) x) /\
        l1 = subfield_generated L (e UNION IMAGE j (ring_carrier l)) /\
        c IN ring_carrier l /\
        FINITE R /\ R SUBSET e /\ curve_place_degree (k,l) h v <= CARD R /\
        (!a b. a IN R /\ b IN R
               ==> ?s. s IN group_carrier
                          (galois_group (k,subfield_generated L e) (j o h)) /\
                       s a = b) /\
        (!w. curve_place (k,l1) (j o h) w /\
             (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
             ==> ?a. a IN R /\
                     ring_sub l1 a (j c) IN
                     {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))})
        ==> (!w. curve_place (k,l1) (j o h) w /\
                 (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
                 ==> ramification_index
                      (subring_generated l v,subring_generated l1 w) j
                      {y | y IN w /\
                           (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))} = 1) /\
            (!w w' a.
                 curve_place (k,l1) (j o h) w /\
                 (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                 curve_place (k,l1) (j o h) w' /\
                 (!x. x IN ring_carrier l ==> (j x IN w' <=> x IN v)) /\
                 a IN R /\
                 ring_sub l1 a (j c) IN
                 {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))} /\
                 ring_sub l1 a (j c) IN
                 {y | y IN w' /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w'))}
                 ==> w = w') /\
            (!a. a IN R
                 ==> ?w. curve_place (k,l1) (j o h) w /\
                         (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                         ring_sub l1 a (j c) IN
                         {y | y IN w /\
                              (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l1:C ring`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension (l:B ring,L:C ring) j`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `e:C->bool`] CURVE_BASE_CHANGE_COMPOSITUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(l1:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:C->bool) SUBSET ring_carrier l1 /\
    IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier l1 /\
    ring_carrier l1 SUBSET ring_carrier L /\
    e subfield_of l1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l1" THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
                SUBFIELD_OF_SUBFIELD_GENERATED_EQ] THEN
    REWRITE_TAC[ASSUME `(e:C->bool) subfield_of L`] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> p /\ q /\ p`) THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    REWRITE_TAC[SUBSET_UNION] THENL
     [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [ring_homomorphism] o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th -> concl th = `ring_monomorphism (l:B ring,L:C ring) j`))
      THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,subfield_generated L e) ((j:B->C) o (h:A->B)) /\
    ring_carrier(subfield_generated L e) = e /\
    field_extension (subfield_generated L e,l1) (I:C->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    SUBGOAL_THEN `subfield_generated L e = subfield_generated l1 (e:C->bool)`
    SUBST1_TAC THENL
     [EXPAND_TAC "l1" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN e ==> algebraic_over (k,l1) ((j:B->C) o (h:A->B)) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN EXPAND_TAC "l1" THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[IN_UNION] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l1) ((j:B->C) o (h:A->B)) w ==> e SUBSET w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `x:C`] VALUATION_SUBRING_ALGEBRAIC_IN) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[CURVE_PLACE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l1) ((j:B->C) o (h:A->B)) w
        ==> curve_place (subfield_generated L e,l1) I w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_place]) THEN
    REWRITE_TAC[curve_place] THEN ASM_REWRITE_TAC[I_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `e SUBSET (w:C->bool)`)) (concl th))) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t w. t IN group_carrier(galois_group (l,l1) (j:B->C)) /\
          curve_place (k,l1) (j o (h:A->B)) w /\
          (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
          ==> curve_place (k,l1) (j o h) (IMAGE t w) /\
              (!x. x IN ring_carrier l ==> (j x IN IMAGE t w <=> x IN v)) /\
              (!x. x IN {y | y IN w /\
                             (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}
                   ==> t x IN {y | y IN IMAGE t w /\
                                   (y = ring_0 l1 \/
                                    ~(ring_inv l1 y IN IMAGE t w))})`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `t:C->C`; `w:C->bool`]
      CURVE_PLACE_GALOIS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_automorphism l1 (t:C->C)` MP_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
    REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
    DISCH_THEN(X_CHOOSE_TAC `t':C->C`) THEN
    MP_TAC(ISPECL [`l1:C ring`; `t:C->C`; `t':C->C`; `w:C->bool`]
      VALUATION_SUBRING_ISOMORPHISM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o
        check (fun th -> concl th = `curve_place (k,l1) ((j:B->C) o (h:A->B))
                                       (w:C->bool)`)) THEN SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC
       `{y | y IN (w:C->bool) /\
             (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}` o
       CONJUNCT2)] THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `IMAGE (t:C->C) w`;
                   `IMAGE (t:C->C)
                     {y | y IN (w:C->bool) /\
                          (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th3 ->
      REWRITE_TAC[GSYM(EQ_MP th (MP th3 th2))]))) THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {w | curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
                !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT_FIBER_FINITE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?w0. curve_place (k,l1) ((j:B->C) o (h:A->B)) w0 /\
         !x. x IN ring_carrier l ==> (j x IN w0 <=> x IN v)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`] CURVE_PLACE_RESTRICT_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `v:B->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN R
        ==> ?w. curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
                (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                ring_sub l1 a (j c) IN
                {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w0:C->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `R:C->bool`)) (concl th) &&
      can (find_term ((=) `v:B->bool`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a0:C` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`a0:C`; `a:C`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `R:C->bool`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                               with Failure _ -> false)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `s:C->C` STRIP_ASSUME_TAC)] THEN
    FIRST_ASSUM(MP_TAC o SPEC `s:C->C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `l1:C ring`)) (concl th) &&
      can (find_term ((=) `e:C->bool`)) (concl th) &&
      not (can (find_term ((=) `R:C->bool`)) (concl th)) &&
      can (find_term (fun t -> try fst(dest_const t) = "galois_group"
                               with Failure _ -> false)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `IMAGE (t:C->C) w0` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:C->C`; `w0:C->bool`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "IMAGE"
                               with Failure _ -> false)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l1 a ((j:B->C) c) = (t:C->C)(ring_sub l1 a0 (j c))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(a0:C) IN ring_carrier l1 /\ (j:B->C) c IN ring_carrier l1`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l1:C ring`; `l1:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_SUB) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
        DISCH_THEN(MP_TAC o SPECL [`a0:C`; `(j:B->C) c`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC]
      THEN
      MP_TAC(ISPECL [`j:B->C`; `t:C->C`; `l:B ring`; `l1:C ring`; `c:B`]
        GALOIS_GROUP_FIXES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(a0:C) IN e` (fun th -> ASM_SIMP_TAC[th]) THEN
      ASM SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
        (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
        ==> extension_degree (k,subfield_generated L e) (j o h) <=
            curve_place_degree (k,l) h v *
            residue_degree (subring_generated l v,subring_generated l1 w) j
             {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_PLACE_DEGREE_RESTRICT) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`; `j:B->C`;
                   `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(curve_place_degree (k,l1) ((j:B->C) o (h:A->B)) w = 0)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_binary "*" (lhs(concl th)))) THEN
      REWRITE_TAC[MULT_EQ_0] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `maximal_ideal (subring_generated l1 w)
       {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN (w:C->bool)))}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                     `w:C->bool`;
                     `{y | y IN (w:C->bool) /\
                           (y = ring_0 (l1:C ring) \/
                            ~(ring_inv l1 y IN w))}`]
        CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`]
      CURVE_PLACE_DEGREE_EXTENSION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                           REWRITE_TAC[th])] THEN
    MP_TAC(ISPECL [`subfield_generated (L:C ring) e`; `l1:C ring`;
                   `I:C->C`; `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`]
      CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`(j:B->C) o (h:A->B)`;
      `ring_coset (subring_generated l1 w)
        {y | y IN (w:C->bool) /\
             (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))} o
       (I:C->C)`;
      `k:A ring`; `subfield_generated (L:C ring) e`;
      `quotient_ring (subring_generated l1 w)
        {y | y IN (w:C->bool) /\
             (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[I_O_ID; GSYM o_ASSOC] THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_binary "*" (lhs(dest_neg(concl th))))) THEN
    REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `n = n * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (fun th -> is_forall(concl th) &&
      (let bod = snd(strip_forall(concl th)) in
       is_imp bod && is_exists(rand bod) &&
       type_of(fst(dest_exists(rand bod))) = `:C`))) THEN
  DISCH_THEN(X_CHOOSE_TAC `lab:(C->bool)->C`) THEN
  SUBGOAL_THEN
   `!w a. curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
          (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
          a IN R /\
          ring_sub l1 a (j c) IN
          {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}
          ==> (lab:(C->bool)->C) w = a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:C->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `lab:(C->bool)->C`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `b = (lab:(C->bool)->C) w` THEN
    SUBGOAL_THEN
     `valuation_subring l1 (w:C->bool) /\
      maximal_ideal (subring_generated l1 w)
       {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
          concl th = `curve_place (k,l1) ((j:B->C) o (h:A->B)) w`)) THEN
        SIMP_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                       `w:C->bool`;
                       `{y | y IN (w:C->bool) /\
                             (y = ring_0 (l1:C ring) \/
                              ~(ring_inv l1 y IN w))}`]
          CURVE_PLACE_MAXIMAL_IDEAL) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l1:C ring`; `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`]
      VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
                 CONJUNCT2)] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`ring_sub l1 b (j(c:B)):C`; `ring_sub l1 a (j(c:B)):C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN `(a:C) IN e /\ (b:C) IN e` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:C) IN R`; `(b:C) IN R`; `(R:C->bool) SUBSET e`] THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:C) IN ring_carrier l1 /\ b IN ring_carrier l1 /\
                  j(c:B) IN ring_carrier l1`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(a:C) IN e`; `(b:C) IN e`; `(e:C->bool) SUBSET ring_carrier l1`;
        `(c:B) IN ring_carrier l`;
        `IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier l1`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub (l1:C ring) (ring_sub l1 b ((j:B->C) c)) (ring_sub l1 a (j c)) =
      ring_sub l1 b a`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_RULE
       `ring_sub (r:C ring) (ring_sub r a c) (ring_sub r b c) =
        ring_sub r a b`];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l1 b a IN (e:C->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBFIELD_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w))}`;
                   `ring_sub l1 b a:C`] CURVE_PLACE_IDEAL_ORD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(e:C->bool) SUBSET w` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_sub l1 b a IN (e:C->bool)` THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `ring_sub l1 b a:C`] CURVE_ORD_ALGEBRAIC) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; INT_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (lab:(C->bool)->C)
     {w | curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
          !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)} = R`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:C` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `w:C->bool` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM SUBST1_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `w:C->bool` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `lab:(C->bool)->C`)) (concl th) &&
        is_conj(rand(snd(strip_forall(concl th)))))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `a:C` o check (fun th ->
        is_forall(concl th) &&
        (let bod = snd(strip_forall(concl th)) in
         is_imp bod && is_exists(rand bod) &&
         type_of(fst(dest_exists(rand bod))) = `:C->bool`))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`{w | curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
          !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`;
    `\w:C->bool. ramification_index
                  (subring_generated l v,subring_generated l1 w) (j:B->C)
                  {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}`;
    `\w:C->bool. residue_degree
                  (subring_generated l v,subring_generated l1 w) (j:B->C)
                  {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))}`;
    `curve_place_degree (k,l) (h:A->B) v`;
    `extension_degree (k,subfield_generated (L:C ring) e)
                      ((j:B->C) o (h:A->B))`;
    `CARD(R:C->bool)`] NSUM_FIBRE_COUNT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> is_eq(concl th) &&
                             rhs(concl th) = `R:C->bool`)) THEN
      MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[LT_NZ] THEN ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`;
                       `j:B->C`; `v:B->bool`; `w:C->bool`]
          CURVE_RAMIFICATION_INDEX_POS) THEN
        ASM_REWRITE_TAC[] THEN ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "extension_degree"
                                   with Failure _ -> false)) (concl th))) THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`;
                     `j:B->C`; `v:B->bool`] CURVE_FUNDAMENTAL_IDENTITY) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GALOIS_IMP_SEPARABLE_EXTENSION];
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      ASM_REWRITE_TAC[LE_REFL]];
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:C->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ramification_index"
                               with Failure _ -> false)) (concl th) &&
      is_eq(rand(snd(strip_forall(concl th)))))) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`w:C->bool`; `w':C->bool`; `a:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`lab:(C->bool)->C`;
                   `{w | curve_place (k,l1) ((j:B->C) o (h:A->B)) w /\
                         !x. x IN ring_carrier l ==> (j x IN w <=> x IN v)}`]
      CARD_IMAGE_EQ_INJ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`w:C->bool`; `w':C->bool`]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `a:C` THEN CONJ_TAC THENL
     [ALL_TAC; CONV_TAC SYM_CONV] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The base change field and its finite levels                               *)
(* ------------------------------------------------------------------------- *)

(* constants k: the algebraic elements of j(l) are those of j(h(k)) *)
let CURVE_BASE_CHANGE_CONSTANTS_MEET = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) e.
        field_extension (k,l) h /\ field_extension (l,L) j /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        IMAGE (j o h) (ring_carrier k) SUBSET e /\
        (!x. x IN e ==> algebraic_over (k,L) (j o h) x)
        ==> e INTER IMAGE j (ring_carrier l) = IMAGE (j o h) (ring_carrier k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET_INTER] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_IMAGE] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) c` THEN
    REWRITE_TAC[] THEN
    ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER]] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_IMAGE] THEN X_GEN_TAC `x:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:B`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(y:B) IN curve_lspace (k:A ring,l) (h:A->B) frag_0` MP_TAC
  THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `c:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[o_THM]] THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) y` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `j:B->C`; `k:A ring`; `l:B ring`; `L:C ring`;
                   `y:B`] ALGEBRAIC_OVER_MONOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                   FIELD_EXTENSION_IMP_MONOMORPHISM];
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:C`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_ORD_ALGEBRAIC) THEN
  ASM_SIMP_TAC[INT_LE_REFL]);;

(* facts about k' and l' from the placeholders *)
let CURVE_BASE_CHANGE_BASICS = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l'.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z})
        ==> field_extension (k,l) h /\ field l /\ field L /\
            field_extension (k,L) (j o h) /\
            ring_carrier k' = {z | algebraic_over (k,L) (j o h) z} /\
            field_extension (k,k') (j o h) /\
            algebraically_closed_field k' /\
            galois_extension (k,k') (j o h) /\
            field_extension (k',l') I /\ field_extension (l,l') j /\
            algebraic_extension (l,l') j /\ curve_over (k',l') I /\
            ring_carrier k' SUBSET ring_carrier l' /\
            ring_carrier l' SUBSET ring_carrier L /\
            IMAGE j (ring_carrier l) SUBSET ring_carrier l' /\
            (?x. x IN ring_carrier l' /\
                 finite_extension
                  (subfield_generated l' (x INSERT IMAGE I (ring_carrier k')),
                   l') I) /\
            (!w. curve_place (k',l') I w <=> curve_place (k,l') (j o h) w) /\
            (!w. curve_place (k',l') I w
                 ==> curve_place_degree (k',l') I w = 1) /\
            (!v. curve_place (k,l) h v
                 ==> (?w. curve_place (k',l') I w /\
                          (!y. y IN ring_carrier l ==>
                           (j y IN w <=> y IN v))) /\
                     FINITE {w | curve_place (k',l') I w /\
                                 (!y. y IN ring_carrier l ==>
                                  (j y IN w <=> y IN v))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finitely_generated_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`]
    CURVE_BASE_CHANGE_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_PLACES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `k':C ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l':C ring`)) THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (L:C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k,L) ((j:B->C) o (h:A->B))` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "l'" THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    REWRITE_TAC[SUBSET_UNION; SUBSET; IN_ELIM_THM] THEN
    MESON_TAC[ALGEBRAIC_OVER_IN_CARRIER];
    EXPAND_TAC "l'" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    EXPAND_TAC "l'" THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    REWRITE_TAC[SUBSET_UNION] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o check (fun th ->
        concl th = `field_extension (l:B ring,L:C ring) j`)) THEN
    REWRITE_TAC[];
    MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`]
      CURVE_OVER_PERFECT_FINITE_EXISTS) THEN
    ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT];
    X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[CURVE_OVER_IMP]]);;

(* l1 = e(j l) for e in k' sits between j(l) and l' *)
let CURVE_BASE_CHANGE_TOWER = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' e l1.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        e SUBSET ring_carrier k' /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        l1 = subfield_generated L (e UNION IMAGE j (ring_carrier l))
        ==> field_extension (k,l1) (j o h) /\ field_extension (l,l1) j /\
            field_extension (l1,l') I /\ algebraic_extension (l1,l') I /\
            ring_carrier l1 SUBSET ring_carrier l' /\
            e SUBSET ring_carrier l1 /\
            IMAGE j (ring_carrier l) SUBSET ring_carrier l1 /\
            ring_sub l1 = ring_sub l'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `k':C ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l':C ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `l1:C ring`)) THEN
  SUBGOAL_THEN
   `IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier L` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM o check (fun th ->
        concl th = `field_extension (l:B ring,L:C ring) j`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:C->bool) SUBSET ring_carrier L` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:C->bool) SUBSET ring_carrier l1 /\
    IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier l1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l1" THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET_UNION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e UNION IMAGE (j:B->C) (ring_carrier l)) SUBSET ring_carrier l'`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNION_SUBSET] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `subfield_generated l' (e UNION IMAGE (j:B->C) (ring_carrier l))
                = l1`
  ASSUME_TAC THENL
   [EXPAND_TAC "l1" THEN EXPAND_TAC "l'" THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binary "SUBSET" (concl th) &&
      is_binary "UNION" (lhand(concl th)))) THEN
    EXPAND_TAC "l'" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l1:C ring,l') I` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `l1:C ring` &&
      can (find_term ((=) `l':C ring`)) (concl th))) THEN
    REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (l,l1) (j:B->C)` ASSUME_TAC THENL
   [EXPAND_TAC "l1" THEN MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED
    THEN ASM_REWRITE_TAC[SUBSET_UNION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[algebraic_extension] THEN X_GEN_TAC `z:C` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `l:B ring`; `l1:C ring`; `l':C ring`;
                   `z:C`] ALGEBRAIC_OVER_FIELD_EXTENSION) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[I_O_ID] THEN
    ASM_SMT_TAC[algebraic_extension];
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `l1:C ring` &&
      can (find_term ((=) `l':C ring`)) (concl th))) THEN
    REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
    EXPAND_TAC "l1" THEN EXPAND_TAC "l'" THEN
    REWRITE_TAC[RING_SUB_SUBFIELD_GENERATED]]);;

(* a place of l' over v restricts to a place of l1 over v *)
let CURVE_BASE_CHANGE_RESTRICT = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' e l1 v w.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        e SUBSET ring_carrier k' /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        l1 = subfield_generated L (e UNION IMAGE j (ring_carrier l)) /\
        curve_place (k',l') I w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> curve_place (k,l1) (j o h) (w INTER ring_carrier l1) /\
            (!x. x IN ring_carrier l
                 ==> (j x IN w INTER ring_carrier l1 <=> x IN v)) /\
            (!x. x IN ring_carrier l1
                 ==> (x IN {y | y IN w INTER ring_carrier l1 /\
                                (y = ring_0 l1 \/
                                 ~(ring_inv l1 y IN w INTER ring_carrier l1))}
                      <=> x IN {y | y IN w /\
                                    (y = ring_0 l' \/
                                     ~(ring_inv l' y IN w))}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `l1:C ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`]
    CURVE_BASE_CHANGE_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `w INTER ring_carrier l1 = {x:C | x IN ring_carrier l1 /\ I x IN w}`
  SUBST1_TAC THENL [REWRITE_TAC[I_THM] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_place (k,l1) ((j:B->C) o (h:A->B))
     {x:C | x IN ring_carrier l1 /\ I x IN w}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_RESTRICT THEN EXISTS_TAC `l':C ring` THEN
    ASM_REWRITE_TAC[I_O_ID] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM; I_THM] THEN
    SUBGOAL_THEN `(j:B->C) x IN ring_carrier l1` (fun th -> REWRITE_TAC[th])
    THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l1:C ring`; `l':C ring`; `I:C->C`;
                   `{x:C | x IN ring_carrier l1 /\ I x IN w}`; `w:C->bool`;
                   `z:C`] CURVE_PLACE_LIES_OVER_IDEAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; I_THM] THEN MESON_TAC[];
      REWRITE_TAC[I_THM; IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[]]]);;

(* a place of l1 over v extends to a place of l' *)
let CURVE_BASE_CHANGE_EXTEND = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' e l1 v w1.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        e SUBSET ring_carrier k' /\ IMAGE (j o h) (ring_carrier k) SUBSET e /\
        l1 = subfield_generated L (e UNION IMAGE j (ring_carrier l)) /\
        curve_place (k,l1) (j o h) w1 /\
        (!y. y IN ring_carrier l ==> (j y IN w1 <=> y IN v))
        ==> ?w. curve_place (k',l') I w /\
                (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
                w INTER ring_carrier l1 = w1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `l1:C ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`]
    CURVE_BASE_CHANGE_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
         POP_ASSUM(fun th -> if is_exists(concl th) then
                              X_CHOOSE_THEN `x0:C` STRIP_ASSUME_TAC th
                            else ASSUME_TAC th)) THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k,l1) ((j:B->C) o (h:A->B)) w1`)) THEN
  MP_TAC(ISPECL [`I:C->C`; `l1:C ring`; `l':C ring`; `w1:C->bool`;
                 `{y | y IN (w1:C->bool) /\
                       (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w1))}`]
    VALUATION_SUBRING_EXTENSION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l1:C ring`; `(j:B->C) o (h:A->B)`;
                   `w1:C->bool`;
                   `{y | y IN (w1:C->bool) /\
                         (y = ring_0 (l1:C ring) \/ ~(ring_inv l1 y IN w1))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[I_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->bool` (X_CHOOSE_THEN `n:C->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `w:C->bool` THEN
  SUBGOAL_THEN `w INTER ring_carrier l1 = (w1:C->bool)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:C` THEN
    REWRITE_TAC[IN_INTER] THEN ASM_CASES_TAC `(z:C) IN ring_carrier l1` THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:B->C) y IN ring_carrier l1` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]]] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`; `x0:C`]
    CURVE_PLACE_FUNCTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l':C ring`; `(j:B->C) o (h:A->B)`;
                   `w:C->bool`; `c:C`] VALUATION_SUBRING_ALGEBRAIC_IN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `d:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `((j:B->C) o (h:A->B)) d IN ring_carrier l1 /\
                    ((j:B->C) o (h:A->B)) d IN w1`
      STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[]];
      EXPAND_TAC "l'" THEN
      MATCH_MP_TAC ALGEBRAIC_OVER_SUBFIELD_GENERATED THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FIELD_EXTENSION_TRANS THEN EXISTS_TAC `l:B ring` THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_UNION] THEN
        X_GEN_TAC `d:A` THEN DISCH_TAC THEN DISJ1_TAC THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(h:A->B) d` THEN
        REWRITE_TAC[] THEN
        ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM;
                      RING_HOMOMORPHISM_IN_CARRIER];
        FIRST_ASSUM(MP_TAC o check (fun th -> is_binary "IN" (concl th) &&
          lhand(concl th) = `c:C`)) THEN SIMP_TAC[IN_ELIM_THM];
        FIRST_ASSUM(MP_TAC o check (fun th -> is_binary "IN" (concl th) &&
          lhand(concl th) = `c:C`)) THEN SIMP_TAC[IN_ELIM_THM; IN_UNION]]];
    DISCH_TAC THEN
    UNDISCH_TAC `~(w1 = ring_carrier (l1:C ring))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o check
      (fun th -> is_eq(concl th) && rhs(concl th) = `w1:C->bool`)) THEN
    ASM SET_TAC[]]);;

(* a place of l' over v gives a k-embedding of k(v) into k' *)
let CURVE_BASE_CHANGE_EMBED = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v w.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v /\ curve_place (k',l') I w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
        ==> ?s. s IN ring_homomorphism_extensions
                 (k,quotient_ring (subring_generated l v)
                     {y | y IN v /\ (y = ring_0 l \/
                                     ~(ring_inv l y IN v))},k')
                 (ring_coset (subring_generated l v)
                   {y | y IN v /\ (y = ring_0 l \/
                                   ~(ring_inv l y IN v))} o
                  h,j o h) /\
                !y. y IN v
                    ==> s(ring_coset (subring_generated l v)
                          {y | y IN v /\ (y = ring_0 l \/
                                          ~(ring_inv l y IN v))} y) =
                        curve_eval (k',l') I w (j y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') ((j:B->C) o (h:A->B)) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_carrier (k':C ring)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w:C->bool`] CURVE_INERTIA_DEGREE_QUOTIENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:(B->bool)->(C->bool)` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `MW = {y | y IN (w:C->bool) /\
                        (y = ring_0 (l':C ring) \/
                         ~(ring_inv l' y IN w))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated l' w) (MW:C->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "MW" THEN
    MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l':C ring) \/ ~(ring_inv l' y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                 `MW:C->bool`] CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier (quotient_ring (subring_generated l' w) MW)
        ==> ?c. c IN ring_carrier k' /\
                ring_coset (subring_generated l' w) MW ((I:C->C) c) = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                   `MW:C->bool`] CURVE_PLACE_RATIONAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      is_imp(snd(dest_forall(concl th))) &&
      is_eq(rand(snd(dest_forall(concl th)))) &&
      rhs(rand(snd(dest_forall(concl th)))) = `1`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism (k',quotient_ring (subring_generated l' w) MW)
                      (ring_coset (subring_generated l' w) MW o (I:C->C))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      can (find_term ((=) `MW:C->bool`)) (concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "field_extension")) THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism (k',quotient_ring (subring_generated l' w) MW)
                     (ring_coset (subring_generated l' w) MW o (I:C->C))`
  MP_TAC THENL
   [REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM; ring_epimorphism] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]
        o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_IMAGE; o_THM] THEN
      X_GEN_TAC `y:C->bool` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:C->bool` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    REWRITE_TAC[ring_isomorphism] THEN
    DISCH_THEN(X_CHOOSE_TAC `iv:(C->bool)->C`)] THEN
  EXISTS_TAC
   `RESTRICTION (ring_carrier (quotient_ring (subring_generated l v)
                  {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}))
                ((iv:(C->bool)->C) o (g:(B->bool)->(C->bool)))` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms] o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "ring_isomorphisms")) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k'
        ==> (iv:(C->bool)->C)
             (ring_coset (subring_generated l' w) MW c) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:C` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `iv:(C->bool)->C`)) (concl th) &&
      type_of(fst(dest_forall(concl th))) = `:C`)) THEN
    ASM_REWRITE_TAC[o_THM; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN (v:B->bool)
        ==> ring_coset (subring_generated l v)
              {y | y IN v /\ (y = ring_0 (l:B ring) \/
                              ~(ring_inv l y IN v))} y IN
            ring_carrier (quotient_ring (subring_generated l v)
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))})`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated (l:B ring) v`;
                   `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                   ~(ring_inv l y IN v))}`]
      RING_EPIMORPHISM_RING_COSET) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                     `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                     ~(ring_inv l y IN v))}`]
        CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ring_epimorphism] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:B` THEN REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RESTRICTION_IN_RING_HOMOMORPHISM_EXTENSIONS THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
      MATCH_MP_TAC CURVE_PLACE_RESIDUE_FIELD_EXTENSION THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                     `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                     ~(ring_inv l y IN v))}`]
        CURVE_PLACE_MAXIMAL_IDEAL) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `quotient_ring (subring_generated l' w) (MW:C->bool)` THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check
        (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        not(can (find_term ((=) `I:C->C`)) (concl th)) &&
        can (find_term ((=) `iv:(C->bool)->C`)) (concl th))) THEN
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `(j:B->C) o (h:A->B)`;
                     `x:A`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; o_THM]];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; o_THM] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                   `MW:C->bool`; `(j:B->C) y`] CURVE_EVAL_RESIDUE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check
        (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
      ASM SET_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER; I_THM]]);;

(* finite Galois subfields of k' as subfields of L *)
let CURVE_BASE_CHANGE_GALOIS_LEVEL_FACTS = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' e.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        e IN finite_galois_subfields (k,k') (j o h)
        ==> e subfield_of L /\ e SUBSET ring_carrier k' /\
            IMAGE (j o h) (ring_carrier k) SUBSET e /\
            finite_extension (k,subfield_generated L e) (j o h) /\
            galois_extension (k,subfield_generated L e) (j o h) /\
            (!x. x IN e ==> algebraic_over (k,L) (j o h) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN `(e:C->bool) SUBSET ring_carrier k'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `subfield_generated k' e = subfield_generated L (e:C->bool)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(e:C->bool) SUBSET ring_carrier k'` THEN
    EXPAND_TAC "k'" THEN SIMP_TAC[SUBFIELD_GENERATED_IDEMPOT_GEN];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(e:C->bool) subfield_of k'` THEN
    EXPAND_TAC "k'" THEN SIMP_TAC[SUBFIELD_OF_SUBFIELD_GENERATED_EQ];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier k'` MP_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[IN_ELIM_THM]]]);;

(* each element of l' lies in some e(j l) with e finite Galois *)
let CURVE_BASE_CHANGE_FINITARY = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' y t.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        y IN ring_carrier l' /\ FINITE t /\ t SUBSET ring_carrier k'
        ==> ?e. e IN finite_galois_subfields (k,k') (j o h) /\ t SUBSET e /\
                y IN ring_carrier
                      (subfield_generated L
                        (e UNION IMAGE j (ring_carrier l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`;
                 `IMAGE (j:B->C) (ring_carrier l) UNION
                  {z | algebraic_over (k,L) ((j:B->C) o (h:A->B)) z}`;
                 `y:C`] IN_SUBFIELD_GENERATED_FINITARY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(j:B->C) o (h:A->B)`; `k:A ring`; `k':C ring`;
                 `(t:C->bool) UNION
                  (u INTER
                   {z | algebraic_over (k,L) ((j:B->C) o (h:A->B)) z})`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_INTER; UNION_SUBSET] THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:C->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binary "IN" (concl th) && lhand(concl th) = `y:C`)) THEN
    SPEC_TAC(`y:C`,`y:C`) THEN REWRITE_TAC[GSYM SUBSET] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN ASM SET_TAC[]]);;

(* the primitive element of k(v), the roots R and the embeddings *)
let CURVE_BASE_CHANGE_RESIDUE_FIELD = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v kv cls.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v /\
        kv = quotient_ring (subring_generated l v)
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        cls = ring_coset (subring_generated l v)
               {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}
        ==> ?c R. c IN v /\ FINITE R /\
                  CARD R = curve_place_degree (k,l) h v /\
                  R SUBSET ring_carrier k' /\
                  (!s. s IN ring_homomorphism_extensions (k,kv,k')
                              (cls o h,j o h)
                       ==> s(cls c) IN R) /\
                  (!s t. s IN ring_homomorphism_extensions (k,kv,k')
                                (cls o h,j o h) /\
                         t IN ring_homomorphism_extensions (k,kv,k')
                                (cls o h,j o h) /\
                         s(cls c) = t(cls c)
                         ==> s = t) /\
                  (!e a b. e IN finite_galois_subfields (k,k') (j o h) /\
                           R SUBSET e /\ a IN R /\ b IN R
                           ==> ?s. s IN group_carrier
                                         (galois_group
                                          (k,subfield_generated L e)
                                          (j o h)) /\
                                   s a = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `kv:(B->bool)ring`; `cls:B->B->bool`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_carrier (k':C ring)`)) THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l v)
      {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN (v:B->bool)))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                   ~(ring_inv l y IN v))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension (k,kv) ((cls:B->B->bool) o (h:A->B)) /\
    finite_extension (k,kv) (cls o h) /\
    extension_degree (k,kv) (cls o h) = curve_place_degree (k,l) h v`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                   ~(ring_inv l y IN v))}`]
      CURVE_PLACE_DEGREE_EXTENSION) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                   ~(ring_inv l y IN v))}`]
      CURVE_PLACE_FINITE_RESIDUE) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                   ~(ring_inv l y IN v))}`]
      CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[CURVE_OVER_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension (k,kv) ((cls:B->B->bool) o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(cls:B->B->bool) o (h:A->B)`; `k:A ring`;
                 `kv:(B->bool)ring`] PRIMITIVE_ELEMENT_THEOREM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?c:B. c IN v /\ (cls:B->B->bool) c = a` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (l:B ring) v`;
                   `{y | y IN v /\ (y = ring_0 (l:B ring) \/
                                   ~(ring_inv l y IN v))}`]
      RING_EPIMORPHISM_RING_COSET) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; ring_epimorphism] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `a:B->bool`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `a:B->bool`)) THEN
  EXISTS_TAC `c:B` THEN
  ABBREV_TAC
   `q = minimal_polynomial (k,kv) ((cls:B->B->bool) o (h:A->B)) (cls c)` THEN
  EXISTS_TAC
   `{u | u IN ring_carrier k' /\
         poly_eval k' (((j:B->C) o (h:A->B)) o (q:(1->num)->A)) u =
         ring_0 k'}` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `algebraic_over (k,kv) ((cls:B->B->bool) o (h:A->B)) (cls c)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension] o
      MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated kv ((cls:B->B->bool) c INSERT
                           IMAGE (cls o (h:A->B)) (ring_carrier k)) = kv`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kv:(B->bool)ring`;
                   `(cls:B->B->bool) c INSERT
                    IMAGE (cls o (h:A->B)) (ring_carrier k)`]
      SUBRING_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension]; DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism_extensions (k,kv,k')
     ((cls:B->B->bool) o (h:A->B),(j:B->C) o h) HAS_SIZE
    curve_place_degree (k,l) h v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(cls:B->B->bool) o (h:A->B)`; `(j:B->C) o (h:A->B)`;
                   `k:A ring`; `kv:(B->bool)ring`; `k':C ring`]
      HAS_SIZE_SEPARABLE_DEGREE) THEN
    MP_TAC(ISPECL [`(cls:B->B->bool) o (h:A->B)`; `k:A ring`;
                   `kv:(B->bool)ring`]
      SEPARABLE_DEGREE_EQ_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:(1->num)->A) IN ring_carrier(poly_ring k (:1)) /\
                ring_irreducible (poly_ring k (:1)) q`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(cls:B->B->bool) o (h:A->B)`; `k:A ring`;
                   `kv:(B->bool)ring`; `(cls:B->B->bool) c`]
      MINIMAL_POLYNOMIAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | u IN ring_carrier k' /\
         poly_eval k' (((j:B->C) o (h:A->B)) o (q:(1->num)->A)) u =
         ring_0 k'} HAS_SIZE curve_place_degree (k,l) h v`
  MP_TAC THENL
   [MP_TAC(ISPECL [`(cls:B->B->bool) o (h:A->B)`; `(j:B->C) o (h:A->B)`;
                   `k:A ring`; `kv:(B->bool)ring`; `k':C ring`;
                   `(cls:B->B->bool) c`]
      RING_HOMOMORPHISM_EXTENSIONS_SIMPLE) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP CARD_HAS_SIZE_CONG th)]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [SET_TAC[];
    X_GEN_TAC `s:(B->bool)->C` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o REWRITE_RULE
        [ring_homomorphism_extensions; IN_ELIM_THM] o check (fun th ->
          is_binary "IN" (concl th) && lhand(concl th) =
          `s:(B->bool)->C`)) THEN
      STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kv:(B->bool)ring` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "q" THEN MATCH_MP_TAC RING_HOMOMORPHISM_EXTENSIONS_ROOT THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`s:(B->bool)->C`; `t:(B->bool)->C`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`(cls:B->B->bool) o (h:A->B)`; `(j:B->C) o (h:A->B)`;
                   `k:A ring`; `kv:(B->bool)ring`; `k':C ring`;
                   `(cls:B->B->bool) c`; `s:(B->bool)->C`; `t:(B->bool)->C`]
      RING_HOMOMORPHISM_EXTENSIONS_SIMPLE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:C->bool`; `a:C`; `b:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`]
    CURVE_BASE_CHANGE_GALOIS_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC GALOIS_GROUP_TRANSITIVE_ON_ROOTS THEN
  EXISTS_TAC `q:(1->num)->A` THEN
  ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  SUBGOAL_THEN
   `((j:B->C) o (h:A->B)) o (q:(1->num)->A) IN
    ring_carrier(poly_ring (subfield_generated L e) (:1)) /\
    ((j:B->C) o (h:A->B)) o (q:(1->num)->A) IN
    ring_carrier(poly_ring k' (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:C. y IN ring_carrier k' /\
          poly_eval k' (((j:B->C) o (h:A->B)) o (q:(1->num)->A)) y =
          ring_0 k' /\ y IN e
          ==> poly_eval (subfield_generated L e) ((j o h) o q) y =
              ring_0 (subfield_generated L e)`
  MP_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `poly_eval (subfield_generated L e)
        (((j:B->C) o (h:A->B)) o (q:(1->num)->A)) y =
      poly_eval L ((j o h) o q) y /\
      poly_eval k' (((j:B->C) o (h:A->B)) o (q:(1->num)->A)) y =
      poly_eval L ((j o h) o q) y`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC POLY_EVAL_SUBFIELD_GENERATED THEN
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
        EXPAND_TAC "k'" THEN MATCH_MP_TAC POLY_EVAL_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC
     `poly_eval k' (((j:B->C) o (h:A->B)) o (q:(1->num)->A)) y =
      ring_0 k'` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "k'" THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    DISCH_TAC] THEN
  ASM SET_TAC[]);;

(* the finite level with its label hypothesis discharged *)
let CURVE_BASE_CHANGE_LEVEL_FULL = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v kv cls c R e l1.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v /\
        kv = quotient_ring (subring_generated l v)
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        cls = ring_coset (subring_generated l v)
               {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        c IN v /\ FINITE R /\ CARD R = curve_place_degree (k,l) h v /\
        R SUBSET ring_carrier k' /\
        (!s. s IN ring_homomorphism_extensions (k,kv,k') (cls o h,j o h)
             ==> s(cls c) IN R) /\
        (!e a b. e IN finite_galois_subfields (k,k') (j o h) /\
                 R SUBSET e /\ a IN R /\ b IN R
                 ==> ?s. s IN group_carrier
                               (galois_group
                                (k,subfield_generated L e) (j o h)) /\
                         s a = b) /\
        e IN finite_galois_subfields (k,k') (j o h) /\ R SUBSET e /\
        l1 = subfield_generated L (e UNION IMAGE j (ring_carrier l))
        ==> (!w. curve_place (k,l1) (j o h) w /\
                 (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v))
                 ==> ramification_index
                      (subring_generated l v,subring_generated l1 w) j
                      {y | y IN w /\
                           (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))} = 1) /\
            (!w w' a.
                 curve_place (k,l1) (j o h) w /\
                 (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                 curve_place (k,l1) (j o h) w' /\
                 (!x. x IN ring_carrier l ==> (j x IN w' <=> x IN v)) /\
                 a IN R /\
                 ring_sub l1 a (j c) IN
                 {y | y IN w /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))} /\
                 ring_sub l1 a (j c) IN
                 {y | y IN w' /\ (y = ring_0 l1 \/ ~(ring_inv l1 y IN w'))}
                 ==> w = w') /\
            (!a. a IN R
                 ==> ?w. curve_place (k,l1) (j o h) w /\
                         (!x. x IN ring_carrier l ==> (j x IN w <=> x IN v)) /\
                         ring_sub l1 a (j c) IN
                         {y | y IN w /\
                              (y = ring_0 l1 \/ ~(ring_inv l1 y IN w))})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `kv:(B->bool)ring`; `cls:B->B->bool`;
    `l1:C ring`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`]
    CURVE_BASE_CHANGE_GALOIS_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`]
    CURVE_BASE_CHANGE_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `e:C->bool`; `l1:C ring`; `v:B->bool`; `c:B`; `R:C->bool`]
    CURVE_BASE_CHANGE_LEVEL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
    concl th = `curve_place (k,l) (h:A->B) v`)) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CURVE_OVER_IMP];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                   `e:C->bool`] CURVE_BASE_CHANGE_CONSTANTS_MEET) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`a:C`; `b:C`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w1:C->bool` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w1:C->bool`] CURVE_BASE_CHANGE_EXTEND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `v:B->bool`; `w:C->bool`]
    CURVE_BASE_CHANGE_EMBED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(s:(B->bool)->C) ((cls:B->B->bool) c)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:(B->bool)->C) ((cls:B->B->bool) c) IN ring_carrier l1 /\
    (j:B->C) c IN ring_carrier l1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
    SUBGOAL_THEN `(s:(B->bool)->C) ((cls:B->B->bool) c) IN R` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l1 ((s:(B->bool)->C) ((cls:B->B->bool) c)) ((j:B->C) c) IN
    ring_carrier l1`
  MP_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(s:(B->bool)->C) ((cls:B->B->bool) c) =
    curve_eval (k',l') I w ((j:B->C) c)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w:C->bool`] CURVE_BASE_CHANGE_RESTRICT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC
      `ring_sub l' (curve_eval (k',l') I w ((j:B->C) c)) (j c)` o
      CONJUNCT2 o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                 `{y | y IN (w:C->bool) /\
                       (y = ring_0 (l':C ring) \/ ~(ring_inv l' y IN w))}`;
                 `(j:B->C) c`] CURVE_EVAL_IN_IDEAL) THEN
  REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l':C ring) \/ ~(ring_inv l' y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre over v                                                          *)
(* ------------------------------------------------------------------------- *)

(* &n * x = &1 forces n = 1 *)
let INT_OF_NUM_MUL_EQ_1 = prove
 (`!n (x:int). &n * x = &1 ==> n = 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_MUL_EQ_1] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN INT_ARITH_TAC);;

(* two places of l' over v with the same label are equal *)
let CURVE_BASE_CHANGE_FIBRE_UNIQUE = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v kv cls c R w w' b.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v /\
        kv = quotient_ring (subring_generated l v)
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        cls = ring_coset (subring_generated l v)
               {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        c IN v /\ FINITE R /\ CARD R = curve_place_degree (k,l) h v /\
        R SUBSET ring_carrier k' /\
        (!s. s IN ring_homomorphism_extensions (k,kv,k') (cls o h,j o h)
             ==> s(cls c) IN R) /\
        (!e a b. e IN finite_galois_subfields (k,k') (j o h) /\
                 R SUBSET e /\ a IN R /\ b IN R
                 ==> ?s. s IN group_carrier
                               (galois_group
                                (k,subfield_generated L e) (j o h)) /\
                         s a = b) /\
        curve_place (k',l') I w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        curve_place (k',l') I w' /\
        (!y. y IN ring_carrier l ==> (j y IN w' <=> y IN v)) /\
        b IN R /\
        ring_sub l' b (j c) IN
        {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} /\
        ring_sub l' b (j c) IN
        {y | y IN w' /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w'))}
        ==> w = w'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `kv:(B->bool)ring`; `cls:B->B->bool`] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?z. z IN ring_carrier l' /\ ~((z:C) IN w <=> z IN w')`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o MATCH_MP CURVE_PLACE_IMP o
      check (fun th -> concl th = t)))
     [`curve_place (k',l') (I:C->C) w`; `curve_place (k',l') (I:C->C) w'`]
    THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(w:C->bool = w')` THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN ring_carrier l'` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:C` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_iff(rand(snd(dest_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`(w:C->bool) SUBSET ring_carrier l'`;
        `(w':C->bool) SUBSET ring_carrier l'`;
        `~((x:C) IN ring_carrier l')`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `z:C`; `R:C->bool`]
    CURVE_BASE_CHANGE_FINITARY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `l1 = subfield_generated L (e UNION IMAGE (j:B->C) (ring_carrier l))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`]
    CURVE_BASE_CHANGE_GALOIS_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`]
    CURVE_BASE_CHANGE_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                 `cls:B->B->bool`; `c:B`; `R:C->bool`; `e:C->bool`;
                 `l1:C ring`] CURVE_BASE_CHANGE_LEVEL_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`w INTER ring_carrier (l1:C ring)`; `w' INTER ring_carrier (l1:C ring)`;
    `b:C`]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w:C->bool`] CURVE_BASE_CHANGE_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w':C->bool`] CURVE_BASE_CHANGE_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ring_sub l1 b ((j:B->C) c) IN ring_carrier l1` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_SUB THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(b:C) IN R`; `(R:C->bool) SUBSET e`;
        `(e:C->bool) SUBSET ring_carrier l1`] THEN SET_TAC[];
      MAP_EVERY UNDISCH_TAC
       [`(c:B) IN v`; `(v:B->bool) SUBSET ring_carrier l`;
        `IMAGE (j:B->C) (ring_carrier l) SUBSET ring_carrier l1`] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  UNDISCH_TAC `~((z:C) IN w <=> z IN w')` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:C` o REWRITE_RULE[EXTENSION] o
    check (fun th -> is_eq(concl th) && is_binary "INTER" (lhs(concl th)) &&
                     is_binary "INTER" (rhs(concl th)))) THEN
  REWRITE_TAC[IN_INTER] THEN ASM_REWRITE_TAC[]);;

(* every root in R is the label of a place of l' over v *)
let CURVE_BASE_CHANGE_FIBRE_EXISTS = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v kv cls c R b.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v /\
        kv = quotient_ring (subring_generated l v)
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        cls = ring_coset (subring_generated l v)
               {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        c IN v /\ FINITE R /\ CARD R = curve_place_degree (k,l) h v /\
        R SUBSET ring_carrier k' /\
        (!s. s IN ring_homomorphism_extensions (k,kv,k') (cls o h,j o h)
             ==> s(cls c) IN R) /\
        (!e a b. e IN finite_galois_subfields (k,k') (j o h) /\
                 R SUBSET e /\ a IN R /\ b IN R
                 ==> ?s. s IN group_carrier
                               (galois_group
                                (k,subfield_generated L e) (j o h)) /\
                         s a = b) /\
        b IN R
        ==> ?w. curve_place (k',l') I w /\
                (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
                ring_sub l' b (j c) IN
                {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `kv:(B->bool)ring`; `cls:B->B->bool`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `ring_0 l':C`; `R:C->bool`]
    CURVE_BASE_CHANGE_FINITARY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `l1 = subfield_generated L (e UNION IMAGE (j:B->C) (ring_carrier l))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`]
    CURVE_BASE_CHANGE_GALOIS_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`]
    CURVE_BASE_CHANGE_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                 `cls:B->B->bool`; `c:B`; `R:C->bool`; `e:C->bool`;
                 `l1:C ring`] CURVE_BASE_CHANGE_LEVEL_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `b:C` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:C->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w1:C->bool`] CURVE_BASE_CHANGE_EXTEND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w:C->bool`] CURVE_BASE_CHANGE_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_sub l1 b ((j:B->C) c)` o
    CONJUNCT2 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check (fun th ->
      concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_binary "IN" (concl th) && is_comb(lhand(concl th)) &&
    can (find_term ((=) `w1:C->bool`)) (rand(concl th)))) THEN
  ASM_REWRITE_TAC[]);;

(* the places of l' over v are unramified *)
let CURVE_BASE_CHANGE_FIBRE_UNRAMIFIED = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v kv cls c R w x.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v /\
        kv = quotient_ring (subring_generated l v)
              {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        cls = ring_coset (subring_generated l v)
               {y | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} /\
        c IN v /\ FINITE R /\ CARD R = curve_place_degree (k,l) h v /\
        R SUBSET ring_carrier k' /\
        (!s. s IN ring_homomorphism_extensions (k,kv,k') (cls o h,j o h)
             ==> s(cls c) IN R) /\
        (!e a b. e IN finite_galois_subfields (k,k') (j o h) /\
                 R SUBSET e /\ a IN R /\ b IN R
                 ==> ?s. s IN group_carrier
                               (galois_group
                                (k,subfield_generated L e) (j o h)) /\
                         s a = b) /\
        curve_place (k',l') I w /\
        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v)) /\
        x IN ring_carrier l
        ==> curve_ord l' w (j x) = curve_ord l v x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`; `kv:(B->bool)ring`; `cls:B->B->bool`] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `curve_place (k,l') ((I:C->C) o (j:B->C) o (h:A->B)) w`
  ASSUME_TAC THENL [ASM_SMT_TAC[I_O_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `t:C`; `R:C->bool`]
    CURVE_BASE_CHANGE_FINITARY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `l1 = subfield_generated L (e UNION IMAGE (j:B->C) (ring_carrier l))` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`]
    CURVE_BASE_CHANGE_GALOIS_LEVEL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`]
    CURVE_BASE_CHANGE_TOWER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `e:C->bool`; `l1:C ring`;
                 `v:B->bool`; `w:C->bool`] CURVE_BASE_CHANGE_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                 `cls:B->B->bool`; `c:B`; `R:C->bool`; `e:C->bool`;
                 `l1:C ring`] CURVE_BASE_CHANGE_LEVEL_FULL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w INTER ring_carrier (l1:C ring)` o CONJUNCT1) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier l1
        ==> curve_ord l' w ((I:C->C) y) =
            &(ramification_index
               (subring_generated l1 (w INTER ring_carrier l1),
                subring_generated l' w) I
               {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}) *
            curve_ord l1 (w INTER ring_carrier l1) y`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC CURVE_ORD_RESTRICT THEN EXISTS_TAC `k:A ring` THEN
    EXISTS_TAC `(j:B->C) o (h:A->B)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[I_THM; IN_INTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index
     (subring_generated l1 (w INTER ring_carrier l1),subring_generated l' w)
     (I:C->C) {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))} = 1`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:C`) THEN ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP INT_OF_NUM_MUL_EQ_1 o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) x IN ring_carrier l1` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(j:B->C) x` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "curve_ord"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[I_THM; INT_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l1:C ring`; `h:A->B`; `j:B->C`;
                 `v:B->bool`; `w INTER ring_carrier (l1:C ring)`; `x:B`]
    CURVE_ORD_RESTRICT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The target                                                                *)
(* ------------------------------------------------------------------------- *)

(* Over a place v of l the places w of l' are finitely many and              *)
(* unramified, and w |-> (the value at w of j y, for y in O_v) is a          *)
(* bijection onto the k-embeddings of the residue field of v into            *)
(* k' (k perfect, constants k)                                               *)
let CURVE_BASE_CHANGE_FIBRE = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v
        ==> FINITE {w | curve_place (k',l') I w /\
                        (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))} /\
            (!w. curve_place (k',l') I w /\
                 (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
                 ==> !y. y IN ring_carrier l
                         ==> curve_ord l' w (j y) = curve_ord l v y) /\
            (!w. curve_place (k',l') I w /\
                 (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))
                 ==> ?s. s IN ring_homomorphism_extensions
                          (k,quotient_ring (subring_generated l v)
                              {y | y IN v /\ (y = ring_0 l \/
                                              ~(ring_inv l y IN v))},k')
                          (ring_coset (subring_generated l v)
                            {y | y IN v /\ (y = ring_0 l \/
                                            ~(ring_inv l y IN v))} o
                           h,j o h) /\
                         !y. y IN v
                             ==> s(ring_coset (subring_generated l v)
                                   {y | y IN v /\ (y = ring_0 l \/
                                                   ~(ring_inv l y IN v))} y) =
                                 curve_eval (k',l') I w (j y)) /\
            (!s. s IN ring_homomorphism_extensions
                       (k,quotient_ring (subring_generated l v)
                           {y | y IN v /\ (y = ring_0 l \/
                                           ~(ring_inv l y IN v))},k')
                       (ring_coset (subring_generated l v)
                         {y | y IN v /\ (y = ring_0 l \/
                                         ~(ring_inv l y IN v))} o
                        h,j o h)
                 ==> ?!w. curve_place (k',l') I w /\
                          (!y. y IN ring_carrier l ==>
                           (j y IN w <=> y IN v)) /\
                          !y. y IN v
                              ==> s(ring_coset (subring_generated l v)
                                    {y | y IN v /\ (y = ring_0 l \/
                                                    ~(ring_inv l y IN v))} y) =
                                  curve_eval (k',l') I w (j y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = t)))
   [`k':C ring`; `l':C ring`] THEN
  ABBREV_TAC
   `kv = quotient_ring (subring_generated l v)
          {y | y IN v /\
               (y = ring_0 l \/ ~(ring_inv (l:B ring) y IN v))}` THEN
  ABBREV_TAC
   `cls = ring_coset (subring_generated l v)
           {y | y IN v /\
                (y = ring_0 l \/ ~(ring_inv (l:B ring) y IN v))}` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                 `cls:B->B->bool`] CURVE_BASE_CHANGE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` (X_CHOOSE_THEN `R:C->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ring_carrier (k':C ring)`)) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `v:B->bool` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:B->bool` &&
      can (find_term (fun t -> try fst(dest_const t) = "FINITE"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                   `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                   `cls:B->B->bool`; `c:B`; `R:C->bool`; `w:C->bool`; `y:B`]
      CURVE_BASE_CHANGE_FIBRE_UNRAMIFIED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                   `k':C ring`; `l':C ring`; `v:B->bool`; `w:C->bool`]
      CURVE_BASE_CHANGE_EMBED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `s:(B->bool)->C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:(B->bool)->C) ((cls:B->B->bool) c) IN R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. curve_place (k',l') (I:C->C) w
        ==> maximal_ideal (subring_generated l' w)
             {y | y IN w /\ (y = ring_0 l' \/ ~(ring_inv l' y IN w))}`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:C->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                   `{y | y IN (w:C->bool) /\
                         (y = ring_0 (l':C ring) \/ ~(ring_inv l' y IN w))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                   `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                   `cls:B->B->bool`; `c:B`; `R:C->bool`;
                   `(s:(B->bool)->C) ((cls:B->B->bool) c)`]
      CURVE_BASE_CHANGE_FIBRE_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                   `k':C ring`; `l':C ring`; `v:B->bool`; `w:C->bool`]
      CURVE_BASE_CHANGE_EMBED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:(B->bool)->C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `s:(B->bool)->C = t` (fun th -> ASM_REWRITE_TAC[th]) THEN
    FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      is_eq(rand(snd(strip_forall(concl th)))) &&
      type_of(lhs(rand(snd(strip_forall(concl th))))) =
        `:(B->bool)->C`)) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CURVE_EVAL_UNIQUE THEN
    EXISTS_TAC
     `{y | y IN (w:C->bool) /\
           (y = ring_0 (l':C ring) \/ ~(ring_inv l' y IN w))}` THEN
    ASM_SIMP_TAC[I_THM] THEN CONJ_TAC THENL
     [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check
        (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
      ASM SET_TAC[];
      ASM SET_TAC[]];
    MAP_EVERY X_GEN_TAC [`w:C->bool`; `w':C->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                   `k':C ring`; `l':C ring`; `v:B->bool`; `kv:(B->bool)ring`;
                   `cls:B->B->bool`; `c:B`; `R:C->bool`; `w:C->bool`;
                   `w':C->bool`; `(s:(B->bool)->C) ((cls:B->B->bool) c)`]
      CURVE_BASE_CHANGE_FIBRE_UNIQUE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `c:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `curve_eval (k',l') (I:C->C) w`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w:C->bool`;
                     `{y | y IN (w:C->bool) /\
                           (y = ring_0 (l':C ring) \/ ~(ring_inv l' y IN w))}`;
                     `(j:B->C) c`] CURVE_EVAL_IN_IDEAL);
      FIRST_X_ASSUM(MP_TAC o SPEC `c:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `curve_eval (k',l') (I:C->C) w'`))
            (concl th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':C ring`; `I:C->C`; `w':C->bool`;
                     `{y | y IN (w':C->bool) /\
                           (y = ring_0 (l':C ring) \/
                            ~(ring_inv l' y IN w'))}`;
                     `(j:B->C) c`] CURVE_EVAL_IN_IDEAL)] THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP o check
      (fun th -> concl th = `curve_place (k,l) (h:A->B) v`)) THEN
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas                                                            *)
(* ------------------------------------------------------------------------- *)

(* If each w in W is R-related to some s in E, each s in E to exactly        *)
(* one w in W, and each w to at most one s, then W is the image of E         *)
(* under a map f injective on E with R (f s) s                               *)
let IMAGE_UNIQUE_RELATION = prove
 (`!(W:X->bool) (E:Y->bool) (R:X->Y->bool).
        (!w. w IN W ==> ?s. s IN E /\ R w s) /\
        (!s. s IN E ==> ?!w. w IN W /\ R w s) /\
        (!w s s'. w IN W /\ s IN E /\ s' IN E /\ R w s /\ R w s' ==> s = s')
        ==> ?f. W = IMAGE f E /\
                (!s s'. s IN E /\ s' IN E /\ f s = f s' ==> s = s') /\
                (!s. s IN E ==> f s IN W /\ R (f s) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "inj"))) THEN
  SUBGOAL_THEN
   `!s:Y. s IN E
          ==> (@w:X. w IN W /\ R w s) IN W /\ R (@w:X. w IN W /\ R w s) s`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\s:Y. @w:X. w IN W /\ R w s` THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE] THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`s:Y`; `s':Y`] THEN STRIP_TAC THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN
    EXISTS_TAC `@w:X. w IN W /\ (R:X->Y->bool) w (s:Y)` THEN
    ASM_SMT_TAC[]]);;

(* Two extensions to the residue ring at an ideal of v that agree on         *)
(* the classes of the elements of v are equal                                *)
let RESIDUE_EMBEDDING_EQ = prove
 (`!k l (m:C ring) (h:A->B) (g:A->C) v mv s s'.
        v subring_of l /\ ring_ideal (subring_generated l v) mv /\
        s IN ring_homomorphism_extensions
              (k,quotient_ring (subring_generated l v) mv,m)
              (ring_coset (subring_generated l v) mv o h,g) /\
        s' IN ring_homomorphism_extensions
              (k,quotient_ring (subring_generated l v) mv,m)
              (ring_coset (subring_generated l v) mv o h,g) /\
        (!y. y IN v
             ==> s(ring_coset (subring_generated l v) mv y) =
                 s'(ring_coset (subring_generated l v) mv y))
        ==> s = s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ring_homomorphism_extensions; IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC
   `ring_carrier(quotient_ring (subring_generated l v) (mv:B->bool))` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `x:B->bool` THEN X_GEN_TAC `a:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[]);;

(* For k perfect and a place v of nonzero degree, the residue field          *)
(* has deg v embeddings into an algebraically closed m over k, and           *)
(* they give the trace: g(Tr x) is the sum of the s(x)                       *)
let CURVE_PLACE_RESIDUE_EMBEDDINGS = prove
 (`!k l (h:A->B) v mv (m:C ring) (g:A->C).
        perfect_field k /\ field_extension (k,l) h /\ curve_place (k,l) h v /\
        ~(curve_place_degree (k,l) h v = 0) /\
        maximal_ideal (subring_generated l v) mv /\
        algebraically_closed_field m /\ ring_homomorphism (k,m) g
        ==> ring_homomorphism_extensions
             (k,quotient_ring (subring_generated l v) mv,m)
             (ring_coset (subring_generated l v) mv o h,g)
            HAS_SIZE curve_place_degree (k,l) h v /\
            !x. x IN ring_carrier(quotient_ring (subring_generated l v) mv)
                ==> g(algebra_trace
                       (k,quotient_ring (subring_generated l v) mv)
                       (ring_coset (subring_generated l v) mv o h) x) =
                    ring_sum m
                     (ring_homomorphism_extensions
                       (k,quotient_ring (subring_generated l v) mv,m)
                       (ring_coset (subring_generated l v) mv o h,g))
                     (\s. s x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `mv:B->bool`] CURVE_PLACE_FINITE_RESIDUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `mv:B->bool`] CURVE_PLACE_DEGREE_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                 `mv:B->bool`] CURVE_PLACE_RESIDUE_FIELD_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `separable_extension (k,quotient_ring (subring_generated l v) mv)
     (ring_coset (subring_generated l v) mv o (h:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_SIZE_RING_HOMOMORPHISM_EXTENSIONS THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ring_coset (subring_generated l v) mv o (h:A->B)`;
                   `g:A->C`; `k:A ring`;
                   `quotient_ring (subring_generated l v) (mv:B->bool)`;
                   `m:C ring`; `x:B->bool`]
      ALGEBRA_TRACE_NORM_EMBEDDINGS_SEPARABLE) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fibre over a place                                                    *)
(* ------------------------------------------------------------------------- *)

(* Both targets at once: the fibre over v is the injective image of          *)
(* the k-embeddings of k(v) into k' (CURVE_BASE_CHANGE_FIBRE)                *)
let CURVE_BASE_CHANGE_FIBRE_CARD_TRACE = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v
        ==> CARD {w | curve_place (k',l') I w /\
                      (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))} =
            curve_place_degree (k,l) h v /\
            !y. y IN v
                ==> ring_sum k' {w | curve_place (k',l') I w /\
                                     (!y. y IN ring_carrier l ==>
                                      (j y IN w <=> y IN v))}
                     (\w. curve_eval (k',l') I w (j y)) =
                    j(h(algebra_trace
                         (k,quotient_ring (subring_generated l v)
                             {y | y IN v /\ (y = ring_0 l \/
                                             ~(ring_inv l y IN v))})
                         (ring_coset (subring_generated l v)
                           {y | y IN v /\ (y = ring_0 l \/
                                           ~(ring_inv l y IN v))} o h)
                         (ring_coset (subring_generated l v)
                           {y | y IN v /\ (y = ring_0 l \/
                                           ~(ring_inv l y IN v))} y)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP CURVE_BASE_CHANGE_FIBRE th) THEN
                       STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b")))) THEN
  SUBGOAL_THEN `field_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP FINITELY_GENERATED_IMP_FIELD_EXTENSION);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `L:C ring`; `j:B->C`;
                 `k':C ring`; `l':C ring`] CURVE_BASE_CHANGE_CONSTANTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
    (fun th -> let c = concl th in is_eq c && is_var(lhs c)))) THEN
  SUBGOAL_THEN `ring_homomorphism (k,k') ((j:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `maximal_ideal (subring_generated l v)
     {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
      `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`]
      CURVE_PLACE_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated l v)
     {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(curve_place_degree (k,l) (h:A->B) v = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
      `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
      `k':C ring`; `(j:B->C) o (h:A->B)`] CURVE_PLACE_RESIDUE_EMBEDDINGS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[HAS_SIZE; o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "finE") (LABEL_TAC "cardE"))
    (LABEL_TAC "tr")) THEN
  MP_TAC(ISPECL
   [`{w | curve_place (k':C ring,l') I w /\
          (!y. y IN ring_carrier l ==> ((j:B->C) y IN w <=> y IN v))}`;
    `ring_homomorphism_extensions
      (k,quotient_ring (subring_generated l v)
          {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},k')
      (ring_coset (subring_generated l v)
        {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} o
       (h:A->B),(j:B->C) o h)`;
    `\(w:C->bool) (s:(B->bool)->C).
       !y. y IN v
           ==> s(ring_coset (subring_generated l v)
                  {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}
                  y) =
               curve_eval (k':C ring,l') I w ((j:B->C) y)`]
   IMAGE_UNIQUE_RELATION) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN REPEAT CONJ_TAC THENL
     [REMOVE_THEN "a" ACCEPT_TAC;
      REMOVE_THEN "b" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`w:C->bool`; `s:(B->bool)->C`; `s':(B->bool)->C`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `h:A->B`;
        `(j:B->C) o (h:A->B)`; `v:B->bool`;
        `{y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))}`;
        `s:(B->bool)->C`; `s':(B->bool)->C`] RESIDUE_EMBEDDING_EQ) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->bool)->C)->(C->bool)`
    (CONJUNCTS_THEN2 SUBST1_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "fR")))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:((B->bool)->C)->(C->bool)`;
      `ring_homomorphism_extensions
        (k,quotient_ring (subring_generated l v)
            {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))},k')
        (ring_coset (subring_generated l v)
          {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} o
         (h:A->B),(j:B->C) o h)`] CARD_IMAGE_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "cardE" ACCEPT_TAC;
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_coset (subring_generated l v)
       {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} (y:B) IN
      ring_carrier(quotient_ring (subring_generated l v)
       {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))})`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER;
                   CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "tr" (MP_TAC o SPEC
     `ring_coset (subring_generated l v)
       {y:B | y IN v /\ (y = ring_0 l \/ ~(ring_inv l y IN v))} (y:B)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `s:(B->bool)->C` THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    REMOVE_THEN "fR" (MP_TAC o SPEC `s:(B->bool)->C`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:B` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* s27b: the number of places and the trace at the fibre                     *)
(* ------------------------------------------------------------------------- *)

(* The fibre over v has deg v places (k perfect, constants k)                *)
let CURVE_BASE_CHANGE_FIBRE_CARD = prove
 (`!k l (h:A->B) (L:C ring) (j:B->C) k' l' v.
        perfect_field k /\ finitely_generated_extension (k,l) h /\
        curve_over (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        field_extension (l,L) j /\ algebraically_closed_field L /\
        k' = subfield_generated L {z | algebraic_over (k,L) (j o h) z} /\
        l' = subfield_generated L
              (IMAGE j (ring_carrier l) UNION
               {z | algebraic_over (k,L) (j o h) z}) /\
        curve_place (k,l) h v
        ==> CARD {w | curve_place (k',l') I w /\
                      (!y. y IN ring_carrier l ==> (j y IN w <=> y IN v))} =
            curve_place_degree (k,l) h v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o MATCH_MP
      CURVE_BASE_CHANGE_FIBRE_CARD_TRACE));;

(* ------------------------------------------------------------------------- *)
(* The Kahler map of a square of ring maps; coefficients on dt               *)
(* ------------------------------------------------------------------------- *)

(* The Kahler map of a square of ring maps (j(h c) = h'(i c)): kahler_lift   *)
(* of z |-> d(j z) is l-linear into Omega(l'/k'), an l-module through j,     *)
(* and sends dz to d(j z)                                                    *)
let KAHLER_BASE_CHANGE_MAP_GEN = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        ring_homomorphism (k,l) h /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_homomorphism (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c))
        ==> module_homomorphism l
             (kahler_module (k,l) h,
              (FST(kahler_module (k',l') h'),
               \a y. SND(kahler_module (k',l') h') (j a) y))
             (kahler_lift (k,l) h
               (FST(kahler_module (k',l') h'),
                \a y. SND(kahler_module (k',l') h') (j a) y)
               (\z. kahler_d (k',l') h' (j z))) /\
            (!z. z IN ring_carrier l
                 ==> kahler_lift (k,l) h
                      (FST(kahler_module (k',l') h'),
                       \a y. SND(kahler_module (k',l') h') (j a) y)
                      (\z. kahler_d (k',l') h' (j z)) (kahler_d (k,l) h z) =
                     kahler_d (k',l') h' (j z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC KAHLER_LIFT THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`;
                   `FST(kahler_module (k',l') (h':C->D))`;
                   `SND(kahler_module (k',l') (h':C->D))`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_KAHLER_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':D ring`; `h:A->B`; `j:B->D`;
                 `kahler_module (k',l') (h':C->D)`;
                 `kahler_d (k',l') (h':C->D)`] DERIVATION_RESTRICT) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[o_DEF]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `l':D ring`;
                 `(j:B->D) o (h:A->B)`; `h':C->D`;
                 `kahler_module (k',l') (h':C->D)`;
                 `kahler_d (k',l') (h':C->D)`] DERIVATION_BASE_SUBSET) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[DERIVATION_KAHLER_D] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_IMAGE] THEN
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN EXISTS_TAC `(i:A->C) c` THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

(* For dt nonzero the coefficient of g dt on dt is g                         *)
let CURVE_KAHLER_COEFF_SMUL_D_GEN = prove
 (`!k l (h:A->B) t g.
        field_extension (k,l) h /\ t IN ring_carrier l /\
        ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h))) /\
        g IN ring_carrier l
        ==> curve_kahler_coeff (k,l) h t
             (SND(kahler_module (k,l) h) g (kahler_d (k,l) h t)) = g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_D_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[curve_kahler_coeff] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `f:B` THEN BETA_TAC THEN
  EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))` THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `FST(kahler_module (k,l) (h:A->B))`;
                 `SND(kahler_module (k,l) (h:A->B))`; `ring_sub l (f:B) g`;
                 `kahler_d (k,l) (h:A->B) t`] FIELD_MODULE_SMUL_EQ_ID) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[KAHLER_MODULE_PAIR; RING_SUB; RING_SUB_EQ_0] THEN
  MP_TAC(MATCH_MP MODULE_SUB_SMUL
   (SPECL [`k:A ring`; `l:B ring`; `h:A->B`] KAHLER_MODULE_PAIR)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:(B->B)->bool`)) THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SIMP_TAC[KAHLER_MODULE_SMUL]);;

(* On a curve (Omega of rank one) every differential is its coefficient      *)
(* times a nonzero dt                                                        *)
let CURVE_KAHLER_COEFF_CURVE = prove
 (`!k l (h:A->B) t om.
        field_extension (k,l) h /\ curve_over (k,l) h /\ t IN ring_carrier l /\
        ~(kahler_d (k,l) h t = group_id(FST(kahler_module (k,l) h))) /\
        om IN group_carrier(FST(kahler_module (k,l) h))
        ==> SND(kahler_module (k,l) h) (curve_kahler_coeff (k,l) h t om)
             (kahler_d (k,l) h t) = om`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `t:B`]
    KAHLER_D_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?g. g IN ring_carrier l /\
        om = SND(kahler_module (k,l) (h:A->B)) g (kahler_d (k,l) h t)`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[curve_kahler_coeff] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN MESON_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_over]) THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; RING_MODULE_FST_SND] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((B->B)->bool)->B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_monomorphism] o
    MATCH_MP GROUP_ISOMORPHISM_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o
    check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [MODULE_HOMOMORPHISM_GEN] o
    check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_MODULE_FST_SND; RING_ADDITIVE_GROUP]) THEN
  SUBGOAL_THEN
   `(f:((B->B)->bool)->B) om IN ring_carrier l /\
    f (kahler_d (k,l) (h:A->B) t) IN ring_carrier l /\
    ~(f (kahler_d (k,l) (h:A->B) t) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(kahler_d (k,l) (h:A->B) t = group_id(FST(kahler_module (k,l) h)))`
    THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o
      check (fun th -> rand(concl th) = `f:((B->B)->bool)->B`)) THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul l ((f:((B->B)->bool)->B) om)
     (ring_inv l (f(kahler_d (k,l) (h:A->B) t)))` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV;
               RING_MUL_RID; KAHLER_MODULE_SMUL]);;
