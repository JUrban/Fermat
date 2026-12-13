(* ========================================================================= *)
(* The vertical valuations of X_1(M p) at p: the count.                      *)
(*                                                                           *)
(* Part 1: two valuation rings over a discrete valuation                     *)
(* ring whose residue degrees add up to the degree of the extension.         *)
(*   FIELD_OF_FRACTIONS_SUBFIELD_GENERATED_EQ,                               *)
(*   DVR_INTEGRAL_CLOSURE_SEPARABLE                                          *)
(*       the integral closure of a discrete valuation ring O in a finite     *)
(*       separable extension L of its field of fractions is a Dedekind       *)
(*       domain, finite over O, with field of fractions L.                   *)
(*   DVR_TWO_VALUATION_SUBRINGS_OF_FINRANK_LE_SUM   two distinct valuation   *)
(*       rings W0, W1 of L over O with residue maps onto K0, K1 over the     *)
(*       images K00, K10 of O: if [L:E] <= [K0:K00] + [K1:K10] then equality *)
(*       holds, W0 and W1 are the only valuation rings of L over O, and      *)
(*       every nonunit of W0 or W1 is a multiple of any irreducible of O.    *)
(*                                                                           *)
(* Part 2: the field fb of X_1(M p) over lz = Q(zeta_p) with the discrete    *)
(* valuation ring wa at p, residue field kf; jf the j-invariant, E = lz(jf)  *)
(* inside fb with its Gauss ring OE; W0 the Gauss ring of fb, res its        *)
(* residue map into kf((t)); sg an automorphism of fb over lz with           *)
(* sg jf = jf(t^p) and ws = the preimage of W0 under sg.                     *)
(*   The images of OE under res and under res o sg are the fields kf(j) and  *)
(*   kf(j^p) (j the j-invariant over kf); the image of ws under res o sg is  *)
(*   that of W0 under res; [kf(j) : kf(j^p)] = p.                            *)
(*   VERTICAL_VALUATIONS_X1_MUL_OF_DEGREES   if [fb : E] <= (p^2 - 1) d and  *)
(*       (p - 1) d <= [res W0 : kf(j)] and ws <> W0, then every vertical     *)
(*       valuation of fb is W0 or ws, a uniformizer of wa generates the      *)
(*       nonunits of both, [res W0 : kf(j)] = (p - 1) d and                  *)
(*       [fb : E] = (p^2 - 1) d.                                             *)
(*                                                                           *)
(* The count is by the two theorems on primes over a discrete valuation ring *)
(* (FLT/valuationtr3.ml, FLT/valuationtr4.ml).                               *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on; the *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_ig_valcount_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ig_gaussres.ml";;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_cardbase.ml";;
type_invention_error := false;;
needs "FLT/modcurve_gaussadjoin.ml";;
type_invention_error := false;;
needs "FLT/mg_ffk_deg.ml";;
type_invention_error := false;;
needs "FLT/integralfinite.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
prioritize_num();;
type_invention_error := false;;
needs "FLT/valuationtr3.ml";;
needs "FLT/valuationtr4.ml";;
type_invention_error := mg_ig_valcount_saved_tie;;

let mg_ig_valcount_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Part 1. General lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A subring R of a field E whose field of fractions is E generates E as a
   field (the local lemma of FLT/valuationtr5.ml). *)
let FIELD_OF_FRACTIONS_SUBFIELD_GENERATED_EQ = prove
 (`!(E:B ring) (R:B->bool).
     field E /\ R subring_of E /\ field_of_fractions (subring_generated E
         R,E) I
     ==> ring_carrier (subfield_generated E R) = ring_carrier E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  SUBGOAL_THEN `!y:B. y IN R ==> y IN ring_carrier E` ASSUME_TAC THENL
   [MP_TAC(ASSUME `(R:B->bool) subring_of E`) THEN SIMP_TAC[subring_of;
       SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN R ==> y IN ring_carrier (subfield_generated E
      R)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[SUBSET]
       SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[field_of_fractions] o
    check (fun th -> can (find_term ((=) `field_of_fractions:(B ring#B
        ring)->(B->B)->bool`))
      (concl th))) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM; CONJUNCT2
      SUBRING_GENERATED] THEN
  STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC
      THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [`a:B`; `b:B`]
      THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier E` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      concl th = `!y:B. y IN R ==> y IN ring_carrier E`)) THEN
          ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x = ring_mul E (ring_inv E b) (a:B)` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rhs(concl th) =
       `a:B`)) THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_LID; RING_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`E:B ring`; `R:B->bool`] SUBFIELD_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[subfield_of; subring_of] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
    ASM_SIMP_TAC[]]);;

(* The integral closure of a discrete valuation ring in a finite separable
   extension of its field of fractions (the local lemma of
   FLT/valuationtr5.ml). *)
let DVR_INTEGRAL_CLOSURE_SEPARABLE = prove
 (`!(O:A ring) (E:C ring) (L:B ring) (g:A->C) (j:C->B).
     DVR O /\ field E /\ field L /\ field_of_fractions (O,E) g /\
     ring_homomorphism (E,L) j /\
     finite_extension (E,L) j /\ separable_extension (E,L) j
     ==> ring_monomorphism (O,L) (j o g) /\
         dedekind_domain
           (subring_generated L {y:B | integral_element (O,L) (j o g) y}) /\
         finitely_generated_module O
           (algebra_module
             (O,subring_generated L
                  {y:B | integral_element (O,L) (j o g) y})
             (j o g)) /\
         ring_carrier
           (subfield_generated L {y:B | integral_element (O,L) (j o g) y}) =
         ring_carrier L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `PID (O:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
    `ring_monomorphism (O:A ring,L:B ring) ((j:C->B) o (g:A->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN EXISTS_TAC `E:C ring` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`]
    INTEGRAL_CLOSURE_FINITE_SEPARABLE) THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`]
    DEDEKIND_INTEGRAL_CLOSURE) THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`]
    FIELD_OF_FRACTIONS_INTEGRAL_CLOSURE) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; PID_IMP_NOETHERIAN_RING;
    PID_IMP_INTEGRALLY_CLOSED; FINITE_IMP_ALGEBRAIC_EXTENSION;
    finite_algebra] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FIELD_OF_FRACTIONS_SUBFIELD_GENERATED_EQ THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* A valuation ring W of L over the discrete valuation ring O with a residue
   map red onto K: W is the localization of the integral closure of O in L
   at a nonzero prime over the maximal ideal, of residue degree [K:K0], K0
   the image of O (FLT/valuationtr4.ml with the integral closure of
   DVR_INTEGRAL_CLOSURE_SEPARABLE). *)
let DVR_VALUATION_SUBRING_AT_PRIME_SEPARABLE = prove
 (`!(O:A ring) (E:C ring) (L:B ring) (g:A->C) (j:C->B) (h:A->B) (m:A->bool)
    (W:B->bool) (Om:D ring) (red:B->D) (K0:D->bool) (K:D->bool).
     DVR O /\ field E /\ field L /\ field_of_fractions (O,E) g /\
     ring_homomorphism (E,L) j /\ ring_homomorphism (O,L) h /\
     (!x. x IN ring_carrier O ==> j (g x) = h x) /\
     finite_extension (E,L) j /\ separable_extension (E,L) j /\
     m = {x:A | x IN ring_carrier O /\ ~ring_unit O x} /\
     valuation_subring L W /\
     (!x. x IN ring_carrier O ==> h x IN W) /\
     (!x. x IN m ==> ~ring_unit (subring_generated L W) (h x)) /\
     field Om /\ ring_homomorphism (subring_generated L W,Om) red /\
     {x:B | x IN W /\ red x = ring_0 Om} =
     {x:B | x IN W /\ ~ring_unit (subring_generated L W) x} /\
     K0 subfield_of Om /\ K subfield_of Om /\
     K0 = IMAGE (\x. red (h x)) (ring_carrier O) /\
     K = IMAGE red W
     ==> ?P. prime_ideal
              (subring_generated L
                {y:B | integral_element (O,L) (j o g) y}) P /\
             ~(P = {ring_0 L}) /\
             {x:A | x IN ring_carrier O /\ (j o g) x IN P} = m /\
             W = {x:B | x IN ring_carrier L /\
                        ?a b. a IN {y:B | integral_element (O,L) (j o g) y} /\
                              b IN {y:B | integral_element (O,L) (j o g) y} /\
                              ~(b IN P) /\ x = ring_div L a b} /\
             residue_degree
              (O,subring_generated L
                  {y:B | integral_element (O,L) (j o g) y}) (j o g) P =
             extension_degree
              (subfield_generated Om K0,subfield_generated Om K) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`]
    DVR_INTEGRAL_CLOSURE_SEPARABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN m ==> x IN ring_carrier O` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN m ==> ~ring_unit (subring_generated L W)
                                   ((j:C->B) (g x))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\x:A. (red:B->D) (((j:C->B) o (g:A->C)) x))
                  (ring_carrier O) = K0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v)))
    [`m:A->bool`; `K0:D->bool`; `K:D->bool`] THEN
  MP_TAC(ISPECL [`O:A ring`; `L:B ring`; `(j:C->B) o (g:A->C)`;
    `{y:B | integral_element (O,L) ((j:C->B) o (g:A->C)) y}`; `m:A->bool`;
    `W:B->bool`; `Om:D ring`; `red:B->D`; `K0:D->bool`; `K:D->bool`]
    DVR_VALUATION_SUBRING_EQ_AT_PRIME_AND_INERTIA_DEG_EQ_FINRANK) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `P0:B->bool` THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* Two distinct valuation rings of L over the discrete valuation ring O with
   residue maps onto K0, K1 over the images K00, K10 of O: if the degree of
   L over E is at most [K0:K00] + [K1:K10], then equality holds, they are
   the only valuation rings of L over O that keep the nonunits of O
   nonunits, and every nonunit of either is a multiple of any irreducible
   of O (FLT/valuationtr3.ml with the two primes of
   DVR_VALUATION_SUBRING_AT_PRIME_SEPARABLE). *)
let DVR_TWO_VALUATION_SUBRINGS_OF_FINRANK_LE_SUM = prove
 (`!(O:A ring) (E:C ring) (L:B ring) (g:A->C) (j:C->B) (h:A->B) (m:A->bool)
    (W0:B->bool) (W1:B->bool) (Om:D ring) (red0:B->D) (red1:B->D)
    (K00:D->bool) (K0:D->bool) (K10:D->bool) (K1:D->bool).
     DVR O /\ field E /\ field L /\ field_of_fractions (O,E) g /\
     ring_homomorphism (E,L) j /\ ring_homomorphism (O,L) h /\
     (!x. x IN ring_carrier O ==> j (g x) = h x) /\
     finite_extension (E,L) j /\ separable_extension (E,L) j /\
     m = {x:A | x IN ring_carrier O /\ ~ring_unit O x} /\
     field Om /\
     valuation_subring L W0 /\
     (!x. x IN ring_carrier O ==> h x IN W0) /\
     (!x. x IN m ==> ~ring_unit (subring_generated L W0) (h x)) /\
     ring_homomorphism (subring_generated L W0,Om) red0 /\
     {x:B | x IN W0 /\ red0 x = ring_0 Om} =
     {x:B | x IN W0 /\ ~ring_unit (subring_generated L W0) x} /\
     K00 subfield_of Om /\ K0 subfield_of Om /\
     K00 = IMAGE (\x. red0 (h x)) (ring_carrier O) /\
     K0 = IMAGE red0 W0 /\
     valuation_subring L W1 /\
     (!x. x IN ring_carrier O ==> h x IN W1) /\
     (!x. x IN m ==> ~ring_unit (subring_generated L W1) (h x)) /\
     ring_homomorphism (subring_generated L W1,Om) red1 /\
     {x:B | x IN W1 /\ red1 x = ring_0 Om} =
     {x:B | x IN W1 /\ ~ring_unit (subring_generated L W1) x} /\
     K10 subfield_of Om /\ K1 subfield_of Om /\
     K10 = IMAGE (\x. red1 (h x)) (ring_carrier O) /\
     K1 = IMAGE red1 W1 /\
     ~(W0 = W1) /\
     extension_degree (E,L) j <=
     extension_degree (subfield_generated Om K00,subfield_generated Om K0) I +
     extension_degree (subfield_generated Om K10,subfield_generated Om K1) I
     ==> extension_degree
          (subfield_generated Om K00,subfield_generated Om K0) I +
         extension_degree
          (subfield_generated Om K10,subfield_generated Om K1) I =
         extension_degree (E,L) j /\
         (!V. valuation_subring L V /\
              (!x. x IN ring_carrier O ==> h x IN V) /\
              (!x. x IN m ==> ~ring_unit (subring_generated L V) (h x))
              ==> V = W0 \/ V = W1) /\
         (!p x. ring_irreducible O p /\ x IN W0 /\
                ~ring_unit (subring_generated L W0) x
                ==> ?y. y IN W0 /\ x = ring_mul L (h p) y) /\
         (!p x. ring_irreducible O p /\ x IN W1 /\
                ~ring_unit (subring_generated L W1) x
                ==> ?y. y IN W1 /\ x = ring_mul L (h p) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN m ==> x IN ring_carrier O) /\
    (!x:A. x IN m ==> (j:C->B) (g x) = (h:A->B) x) /\
    (!p:A. ring_irreducible O p ==> (j:C->B) (g p) = (h:A->B) p)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; ring_irreducible] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = v)))
    [`m:A->bool`; `K00:D->bool`; `K0:D->bool`; `K10:D->bool`;
     `K1:D->bool`] THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`;
    `h:A->B`; `m:A->bool`; `W0:B->bool`; `Om:D ring`; `red0:B->D`;
    `K00:D->bool`; `K0:D->bool`] DVR_VALUATION_SUBRING_AT_PRIME_SEPARABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P0:B->bool` (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["p0",0; "n0",1; "f0",4] THEN
    LABEL_TAC "c0" (REWRITE_RULE[o_THM] (el 2 cs)) THEN
    LABEL_TAC "w0" (SYM(el 3 cs)))) THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`;
    `h:A->B`; `m:A->bool`; `W1:B->bool`; `Om:D ring`; `red1:B->D`;
    `K10:D->bool`; `K1:D->bool`] DVR_VALUATION_SUBRING_AT_PRIME_SEPARABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:B->bool` (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i cs))
     ["p1",0; "n1",1; "f1",4] THEN
    LABEL_TAC "c1" (REWRITE_RULE[o_THM] (el 2 cs)) THEN
    LABEL_TAC "w1" (SYM(el 3 cs)))) THEN
  SUBGOAL_THEN `~(P0:B->bool = P1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(W0:B->bool = W1)` THEN REWRITE_TAC[] THEN
    USE_THEN "w0" (fun w0 -> USE_THEN "w1" (fun w1 ->
      ACCEPT_TAC(TRANS (SYM(SUBS[ASSUME `P0:B->bool = P1`] w0)) w1)));
    ALL_TAC] THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`]
    DVR_INTEGRAL_CLOSURE_SEPARABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`O:A ring`; `E:C ring`; `L:B ring`; `g:A->C`; `j:C->B`;
    `(j:C->B) o (g:A->C)`;
    `{y:B | integral_element (O,L) ((j:C->B) o (g:A->C)) y}`; `m:A->bool`;
    `{P0:B->bool,P1}`; `\i:B->bool. i`;
    `\i:B->bool. {x:B | x IN ring_carrier L /\
       ?a b. a IN {y:B | integral_element (O,L) ((j:C->B) o (g:A->C)) y} /\
             b IN {y:B | integral_element (O,L) ((j:C->B) o (g:A->C)) y} /\
             ~(b IN i) /\ x = ring_div L a b}`;
    `\i:B->bool. residue_degree (O,subring_generated L
       {y:B | integral_element (O,L) ((j:C->B) o (g:A->C)) y})
       ((j:C->B) o (g:A->C)) i`]
    DVR_PRIMES_OVER_EQ_RANGE_OF_FINRANK_LE_SUM_INERTIA_DEG) THEN
  ASM_SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; ADD_0; LE_REFL; o_THM;
               RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:B->bool` THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(el 5 (CONJUNCTS th)) THEN MP_TAC(el 4 (CONJUNCTS th)) THEN
    MP_TAC(el 2 (CONJUNCTS th))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "vv") THEN DISCH_THEN(LABEL_TAC "uu") THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `V:B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "vv" (MP_TAC o SPEC `V:B->bool`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:B->bool` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:A`; `x:B`] THEN STRIP_TAC THEN
    REMOVE_THEN "uu" (MP_TAC o SPECL [`P0:B->bool`; `p:A`; `x:B`]) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:A`; `x:B`] THEN STRIP_TAC THEN
    REMOVE_THEN "uu" (MP_TAC o SPECL [`P1:B->bool`; `p:A`; `x:B`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Part 2. The field of X_1(N) over a field k of characteristic 0 with a     *)
(* valuation ring w: vertical valuations and the Gauss ring of k(j).         *)
(* ------------------------------------------------------------------------- *)

(* The field K of X_1(N) over k, the constants, j, and what a vertical
   valuation vw gives: the hypotheses of the lemmas on the contraction of a
   valuation ring to k(j) (FLT/modcurve_gaussadjoin.ml,
   VALUATION_SUBRING_GAUSS_CONTRACTION). *)
let X1_VERTICAL_VALUATION_SETTING = prove
 (`!(k:B ring) (h:real->B) w N
    (K:(((1->num)->B)#((1->num)->B)->bool)ring).
     field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
     valuation_subring k w /\
     K = laurent_base_change (rational_field,k) h (x1_function_field N)
     ==> K = subfield_generated (laurent_field k)
              (IMAGE (laurent_const k) (ring_carrier k) UNION
               int_form_ratios_c k (congruence_subgroup_1 N)) /\
         field K /\
         (!c. c IN ring_carrier k ==> laurent_const k c IN ring_carrier K) /\
         modular_jq k IN ring_carrier K /\
         field_extension(k,K) (laurent_const k) /\
         transcendental_over (k,K) (laurent_const k) (modular_jq k) /\
         maximal_ideal (subring_generated k w) (valuation_nonunits k w) /\
         (!vw. vertical_valuation (k,w) K (modular_jq k) vw
               ==> valuation_subring K vw /\
                   (!y. y IN ring_carrier k
                        ==> (laurent_const k y IN vw <=> y IN w)) /\
                   (!Q. Q IN ring_carrier
                              (poly_ring (subring_generated k w) (:1)) /\
                        (?i. ~(coeff i Q IN valuation_nonunits k w))
                        ==> poly_extend(k,K) (laurent_const k)
                              (\u:1. modular_jq k) Q IN vw /\
                            ring_inv K
                             (poly_extend(k,K) (laurent_const k)
                               (\u:1. modular_jq k) Q) IN vw))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (k:B ring)`)) THEN
  STRIP_ASSUME_TAC(MATCH_MP LAURENT_CONST (ASSUME `field (k:B ring)`)) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[x1_function_field; x1_function_field_c] THEN
    ASM_SIMP_TAC[LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C;
                 QEXP_FUNCTION_FIELD_C];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `field (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
    (!c. c IN ring_carrier k ==> laurent_const k c IN ring_carrier K) /\
    modular_jq k IN ring_carrier K /\
    subring_generated (laurent_field k) (ring_carrier K) = K /\
    ring_carrier K subfield_of laurent_field k`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `K:(((1->num)->B)#((1->num)->B)->bool)ring` &&
      can
      (find_term
       ((=) `int_form_ratios_c (k:B ring) (congruence_subgroup_1 N)`))
        (concl th)
      then SUBST1_TAC th else NO_TAC) THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED; SUBFIELD_SUBFIELD_GENERATED]
          THEN
    CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; IN_IMAGE; MODULAR_JQ;
      MODULAR_JQ_IN_INT_FORM_RATIOS_C; GAMMA1_SUBSET_SL2Z] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    DISJ1_TAC THEN EXISTS_TAC `c:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "K"))) THEN
  SUBGOAL_THEN `ring_monomorphism(k,laurent_field k) (laurent_const (k:B
      ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_monomorphism] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (k:B ring) (&0)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(k,K) (laurent_const (k:B ring)) /\
    ring_homomorphism(k,K) (laurent_const (k:B ring))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_monomorphism(k,K) (laurent_const (k:B ring))`
     (fun th -> ASM_REWRITE_TAC[field_extension; th;
                  MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM th]) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `K:(((1->num)->B)#((1->num)->B)->bool)ring`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `transcendental_over (k,K) (laurent_const k) (modular_jq (k:B ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `laurent_field (k:B ring)`;
      `laurent_const (k:B ring)`;
      `ring_carrier(K:(((1->num)->B)#((1->num)->B)->bool)ring)`;
      `modular_jq (k:B ring)`] TRANSCENDENTAL_OVER_SUBFIELD) THEN
    ASM_SIMP_TAC[field_extension; SUBSET; FORALL_IN_IMAGE;
                 MODULAR_JQ_TRANSCENDENTAL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VALUATION_NONUNITS_MAXIMAL_IDEAL] THEN
  X_GEN_TAC `vw:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN
  REWRITE_TAC[vertical_valuation] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `K:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k:B ring)`; `w:B->bool`;
      `vw:(((1->num)->B)#((1->num)->B)->bool)->bool`]
      VALUATION_SUBRING_LOCAL_PREIMAGE_EQ) THEN
    ASM_REWRITE_TAC[GSYM valuation_nonunits];
    ALL_TAC] THEN
  X_GEN_TAC `Q:(1->num)->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `Q IN ring_carrier(poly_ring k (:1)) /\ (!n. coeff n Q IN (w:B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_SUBRING_GENERATED_COEFF; valuation_subring];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `laurent_field (k:B ring)`;
    `ring_carrier(K:(((1->num)->B)#((1->num)->B)->bool)ring)`;
    `laurent_const (k:B ring)`; `(:1)`;
    `(\u:1. modular_jq (k:B ring))`; `Q:(1->num)->B`]
    POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SMT_TAC[]);;

(* The Gauss ring OE of k(j) inside K: the contraction of the Gauss ring of
   K. It is a discrete valuation ring, irreducibles of w stay irreducible,
   and EVERY vertical valuation of K contracts to it. *)
let X1_VERTICAL_VALUATION_CONTRACTION = prove
 (`!(k:B ring) (h:real->B) w N
    (K:(((1->num)->B)#((1->num)->B)->bool)ring).
     field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
     valuation_subring k w /\ DVR(subring_generated k w) /\
     K = laurent_base_change (rational_field,k) h (x1_function_field N)
     ==> valuation_subring
           (subfield_generated K
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
           (laurent_gauss_ring (k,w) K INTER
            ring_carrier
             (subfield_generated K
               (modular_jq k INSERT
                IMAGE (laurent_const k) (ring_carrier k)))) /\
         DVR (subring_generated
           (subfield_generated K
             (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)))
           (laurent_gauss_ring (k,w) K INTER
            ring_carrier
             (subfield_generated K
               (modular_jq k INSERT
                IMAGE (laurent_const k) (ring_carrier k))))) /\
         (!t. ring_irreducible (subring_generated k w) t
              ==> ring_irreducible
                   (subring_generated
                     (subfield_generated K
                       (modular_jq k INSERT
                        IMAGE (laurent_const k) (ring_carrier k)))
                     (laurent_gauss_ring (k,w) K INTER
                      ring_carrier
                       (subfield_generated K
                         (modular_jq k INSERT
                          IMAGE (laurent_const k) (ring_carrier k)))))
                   (laurent_const k t)) /\
         (!vw. vertical_valuation (k,w) K (modular_jq k) vw
               ==> vw INTER
                   ring_carrier
                    (subfield_generated K
                      (modular_jq k INSERT
                       IMAGE (laurent_const k) (ring_carrier k))) =
                   laurent_gauss_ring (k,w) K INTER
                   ring_carrier
                    (subfield_generated K
                      (modular_jq k INSERT
                       IMAGE (laurent_const k) (ring_carrier k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `K:(((1->num)->B)#((1->num)->B)->bool)ring`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
                 `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_VERTICAL_VALUATION_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "vv" (last cs))) THEN
  SUBGOAL_THEN
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`]
      VERTICAL_VALUATION_GAUSS_RING) THEN
    ASM_REWRITE_TAC[x1_function_field_bar];
    ALL_TAC] THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`)) THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
    [`laurent_const (k:B ring)`; `k:B ring`;
     `K:(((1->num)->B)#((1->num)->B)->bool)ring`; `w:B->bool`;
     `valuation_nonunits (k:B ring) w`;
     `laurent_gauss_ring (k:B ring,w) K`; `modular_jq (k:B ring)`] th))
   [GAUSS_CONTRACTION_DVR; VALUATION_SUBRING_GAUSS_CONTRACTION;
    GAUSS_CONTRACTION_UNIFORMIZER_IRREDUCIBLE] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "irr") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pres") (K ALL_TAC)) THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "irr" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  X_GEN_TAC `vw:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k:B ring,w) K (modular_jq k)
      (vw:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
  MP_TAC(ISPECL
    [`laurent_const (k:B ring)`; `k:B ring`;
     `K:(((1->num)->B)#((1->num)->B)->bool)ring`; `w:B->bool`;
     `valuation_nonunits (k:B ring) w`;
     `vw:(((1->num)->B)#((1->num)->B)->bool)->bool`; `modular_jq (k:B ring)`]
    VALUATION_SUBRING_GAUSS_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun a -> USE_THEN "pres" (fun b ->
    MP_TAC(TRANS (CONJUNCT1 a) (SYM b)))) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]);;

(* The clauses of a ring homomorphism from a subring w of l. *)
let RING_HOMOMORPHISM_SUBRING_CLAUSES = prove
 (`!(l:B ring) w (Om:C ring) (f:B->C).
        w subring_of l /\ ring_homomorphism (subring_generated l w,Om) f
        ==> f (ring_0 l) = ring_0 Om /\ f (ring_1 l) = ring_1 Om /\
            (!x. x IN w ==> f x IN ring_carrier Om) /\
            (!x. x IN w ==> f (ring_neg l x) = ring_neg Om (f x)) /\
            (!x y. x IN w /\ y IN w
                   ==> f (ring_add l x y) = ring_add Om (f x) (f y)) /\
            (!x y. x IN w /\ y IN w
                   ==> f (ring_mul l x y) = ring_mul Om (f x) (f y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ring_homomorphism (subring_generated l w,Om) (f:B->C)` THEN
  ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The preimage of a subring under such a homomorphism is a subring. *)
let RING_HOMOMORPHISM_SUBRING_PREIMAGE = prove
 (`!(l:B ring) w (Om:C ring) (f:B->C) sb.
        w subring_of l /\ ring_homomorphism (subring_generated l w,Om) f /\
        sb subring_of Om
        ==> {x | x IN w /\ f x IN sb} subring_of l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `Om:C ring`; `f:B->C`]
    RING_HOMOMORPHISM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `(sb:C->bool) subring_of Om`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `(w:B->bool) subring_of l`)) THEN
  REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The image of the Gauss contraction w INTER k(j) under a residue map f of
   w (a homomorphism of w into a field with kernel the nonunits) is the
   field generated by the images of v and of j. *)
let GAUSS_CONTRACTION_RESIDUE_IMAGE = prove
 (`!(h:A->B) k l v m w j (Om:C ring) (f:B->C).
     field_extension(k,l) h /\ valuation_subring k v /\
     maximal_ideal (subring_generated k v) m /\
     transcendental_over (k,l) h j /\ valuation_subring l w /\
     (!y. y IN ring_carrier k ==> (h y IN w <=> y IN v)) /\
     (!Q. Q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
          (?i. ~(coeff i Q IN m))
          ==> poly_extend(k,l) h (\u. j) Q IN w /\
              ring_inv l (poly_extend(k,l) h (\u. j) Q) IN w) /\
     field Om /\ ring_homomorphism (subring_generated l w,Om) f /\
     (!x. x IN w ==> (f x = ring_0 Om <=> x IN valuation_nonunits l w))
     ==> IMAGE f (w INTER ring_carrier
                   (subfield_generated l (j INSERT IMAGE h (ring_carrier k))))
                       =
         ring_carrier
          (subfield_generated Om (IMAGE (f o h) v UNION {f j}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i cs) [0;1;2;3;4;5;7;8;9]) THEN
    LABEL_TAC "prim" (el 6 cs)) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `m:A->bool`;
                 `w:B->bool`; `j:B`] VALUATION_SUBRING_GAUSS_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pres" o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k /\ (w:B->bool) subring_of l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN v ==> x IN ring_carrier k) /\
    (!x:B. x IN w ==> x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `m = valuation_nonunits (k:A ring) v` SUBST_ALL_TAC THENL
   [REWRITE_TAC[valuation_nonunits] THEN
    ASM_SMT_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `Om:C ring`; `f:B->C`]
    RING_HOMOMORPHISM_SUBRING_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `j = poly_extend(k,l) (h:A->B) (\u:1. j) (poly_var k one)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_VAR]; ALL_TAC] THEN
    USE_THEN "prim" (MP_TAC o SPEC `poly_var k one:(1->num)->A`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [SUBST1_TAC(SYM(ISPECL [`k:A ring`; `v:A->bool`; `one`]
        POLY_VAR_SUBRING_GENERATED)) THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR];
      EXISTS_TAC `1` THEN
      REWRITE_TAC[COEFF_POLY_VAR; valuation_nonunits; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_INV_1; IN_SUBRING_1; FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  ABBREV_TAC
   `tf = ring_carrier(subfield_generated Om
           (IMAGE ((f:B->C) o (h:A->B)) v UNION {f (j:B)}))` THEN
  SUBGOAL_THEN `(tf:C->bool) subfield_of Om` ASSUME_TAC THENL
   [EXPAND_TAC "tf" THEN ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  SUBGOAL_THEN
   `(!a:A. a IN v ==> (h:A->B) a IN w) /\
    (!a:A. a IN v ==> (f:B->C) (h a) IN tf) /\ f (j:B) IN tf`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    EXPAND_TAC "tf" THEN
    CONJ_TAC THENL [X_GEN_TAC `a:A` THEN DISCH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION; IN_IMAGE; IN_SING; o_THM] THEN
    DISJ1_TAC THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x:B | x IN w /\ (f:B->C) x IN tf} subring_of l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_PREIMAGE THEN
    EXISTS_TAC `Om:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. P IN ring_carrier(poly_ring (subring_generated k (v:A->bool)) (:1))
        ==> poly_extend(k,l) (h:A->B) (\u:1. j) P IN w /\
            (f:B->C) (poly_extend(k,l) h (\u:1. j) P) IN tf`
  (LABEL_TAC "pv") THENL
   [X_GEN_TAC `P:(1->num)->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`;
                   `{x:B | x IN w /\ (f:B->C) x IN tf}`; `h:A->B`; `(:1)`;
                   `(\u:1. (j:B))`; `P:(1->num)->A`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                   CARRIER_SUBRING_GENERATED_SUBRING; SUBSET;
                   FORALL_IN_IMAGE; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MP_TAC(ISPECL [`k:A ring`;
        `subring_generated l {x:B | x IN w /\ (f:B->C) x IN tf}`;
        `h:A->B`; `P:(1->num)->A`; `(\u:1. (j:B))`] POLY_EXTEND) THEN
      REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_ELIM_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    USE_THEN "pres" (MP_TAC o SPEC `z:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `P:(1->num)->A`
     (X_CHOOSE_THEN `Q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
    USE_THEN "pv" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `P IN ring_carrier(poly_ring (subring_generated k (v:A->bool)) (:1))`))
      THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `Q IN ring_carrier(poly_ring (subring_generated k (v:A->bool)) (:1))`)))
    THEN
    USE_THEN "prim" (MP_TAC o SPEC `Q:(1->num)->A`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `Q IN ring_carrier(poly_ring k (:1)) /\
      ~(Q = ring_0(poly_ring (k:A ring) (:1)))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[IN_POLY_RING_SUBRING_GENERATED_COEFF]; ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `~(coeff i (Q:(1->num)->A) IN valuation_nonunits k v)` THEN
      ASM_REWRITE_TAC[POLY_RING_CLAUSES; COEFF_POLY_0] THEN
      ASM_SMT_TAC[VALUATION_NONUNITS_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(poly_extend(k,l) (h:A->B) (\u:1. j) Q = ring_0 l)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) j` THEN
      REWRITE_TAC[transcendental_over; algebraic_over] THEN
      ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `Q:(1->num)->A`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((f:B->C) (poly_extend(k,l) (h:A->B) (\u:1. j) Q) = ring_0 Om)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(AP_TERM `f:B->C` (ASSUME
     `ring_mul l z (poly_extend (k,l) (h:A->B) (\u:1. j) Q) =
      poly_extend (k,l) h (\u:1. j) P`)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:B->C) z =
      ring_div Om (f (poly_extend (k,l) (h:A->B) (\u:1. j) P))
                  (f (poly_extend (k,l) h (\u:1. j) Q))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_DIV_EQ_MUL THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `ring_mul (Om:C ring)`)) (lhs(concl th)))) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ring_div] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_INV THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXPAND_TAC "tf" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_UNION; FORALL_IN_IMAGE; FORALL_IN_INSERT;
                NOT_IN_EMPTY; o_THM; IN_IMAGE; IN_INTER] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `(h:A->B) a`;
      EXISTS_TAC `j:B`] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated l ((j:B) INSERT IMAGE (h:A->B) (ring_carrier k))`;
    `w INTER ring_carrier(subfield_generated l
        ((j:B) INSERT IMAGE (h:A->B) (ring_carrier k)))`;
    `Om:C ring`; `f:B->C`] VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBRING_GENERATED_SUBFIELD_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    MP_TAC(ISPECL
     [`subring_generated l (w INTER ring_carrier(subfield_generated l
        ((j:B) INSERT IMAGE (h:A->B) (ring_carrier k))))`;
      `subring_generated l (w:B->bool)`; `Om:C ring`; `\x:B. x`; `f:B->C`]
     RING_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBRING_GENERATED_MONO; INTER_SUBSET] THEN
    REWRITE_TAC[o_DEF; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `a:B` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`;
                 `(j:B) INSERT IMAGE (h:A->B) (ring_carrier k)`]
    VALUATION_SUBRING_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; IN_INTER] THEN
  ASM_REWRITE_TAC[]);;

(* The residue map res of the Gauss ring W0 of the field K of X_1(N): a
   homomorphism into kf((t)) with kernel the nonunits; the image of the
   Gauss ring of k(j) is the field generated by the constants pr w and j. *)
let X1_GAUSS_RING_RESIDUE_FACTS = prove
 (`!(k:B ring) (h:real->B) w N (kf:C ring) (pr:B->C)
    (K:(((1->num)->B)#((1->num)->B)->bool)ring).
     field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
     valuation_subring k w /\ DVR(subring_generated k w) /\
     valuation_residue_map (k,w) (kf,pr) /\
     K = laurent_base_change (rational_field,k) h (x1_function_field N)
     ==> field (laurent_field kf) /\
         ring_homomorphism
          (subring_generated K (laurent_gauss_ring (k,w) K),laurent_field kf)
          (laurent_gauss_residue (k,w) (kf,pr)) /\
         (!x. x IN laurent_gauss_ring (k,w) K
              ==> (laurent_gauss_residue (k,w) (kf,pr) x =
                   ring_0 (laurent_field kf) <=>
                   x IN valuation_nonunits K (laurent_gauss_ring (k,w) K))) /\
         IMAGE (laurent_gauss_residue (k,w) (kf,pr))
               (laurent_gauss_ring (k,w) K INTER
                ring_carrier (subfield_generated K
                  (modular_jq k INSERT
                   IMAGE (laurent_const k) (ring_carrier k)))) =
         ring_carrier (subfield_generated (laurent_field kf)
           (IMAGE (laurent_const kf) (IMAGE pr w) UNION {modular_jq kf}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `K:(((1->num)->B)#((1->num)->B)->bool)ring`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
                 `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_VERTICAL_VALUATION_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kk" o SYM) (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "vv" (last cs))) THEN
  SUBGOAL_THEN
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`]
      VERTICAL_VALUATION_GAUSS_RING) THEN
    ASM_REWRITE_TAC[x1_function_field_bar];
    ALL_TAC] THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(MATCH_MP LAURENT_FIELD (ASSUME `field (kf:C ring)`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     int_form_ratios_c (k:B ring) (congruence_subgroup_1 N)`]
    LAURENT_GAUSS_RESIDUE_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`;
    `IMAGE (laurent_const k) (ring_carrier k) UNION
     int_form_ratios_c (k:B ring) (congruence_subgroup_1 N)`]
    LAURENT_GAUSS_RING_NONUNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nu") THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x. x IN laurent_gauss_ring (k:B ring,w) K
        ==> (laurent_gauss_residue (k,w) (kf:C ring,pr) x =
             ring_0 (laurent_field kf) <=>
             x IN valuation_nonunits K (laurent_gauss_ring (k,w) K))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    USE_THEN "nu" SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`laurent_const (k:B ring)`; `k:B ring`;
    `K:(((1->num)->B)#((1->num)->B)->bool)ring`; `w:B->bool`;
    `valuation_nonunits (k:B ring) w`;
    `laurent_gauss_ring (k:B ring,w) K`; `modular_jq (k:B ring)`;
    `laurent_field (kf:C ring)`;
    `laurent_gauss_residue (k:B ring,w) (kf:C ring,pr)`]
    GAUSS_CONTRACTION_RESIDUE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`]
    LAURENT_GAUSS_RESIDUE_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SIMP_TAC[o_THM; LAURENT_GAUSS_RESIDUE_CONST]);;

(* The preimage ws of the Gauss ring W0 under an automorphism sg of K over
   k with sg j = j(t^p), when it is a vertical valuation: res o sg is a
   residue map of ws with the same image as res on W0, and the image of the
   Gauss ring of k(j) is the field generated by the constants pr w and j^p
   (the residue field kf has characteristic p). *)
let X1_SIGMA_PREIMAGE_RESIDUE_FACTS = prove
 (`!(k:B ring) (h:real->B) w N (kf:C ring) (pr:B->C) p sg ws
    (K:(((1->num)->B)#((1->num)->B)->bool)ring).
     field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
     valuation_subring k w /\ DVR(subring_generated k w) /\
     valuation_residue_map (k,w) (kf,pr) /\
     prime p /\ ring_char kf = p /\
     K = laurent_base_change (rational_field,k) h (x1_function_field N) /\
     sg IN group_carrier(galois_group (k,K) (laurent_const k)) /\
     sg (modular_jq k) = laurent_qexpand k p (modular_jq k) /\
     ws = {z | z IN ring_carrier K /\ sg z IN laurent_gauss_ring (k,w) K} /\
     vertical_valuation (k,w) K (modular_jq k) ws
     ==> ring_homomorphism
          (subring_generated K ws,laurent_field kf)
          (laurent_gauss_residue (k,w) (kf,pr) o sg) /\
         (!x. x IN ws
              ==> ((laurent_gauss_residue (k,w) (kf,pr) o sg) x =
                   ring_0 (laurent_field kf) <=>
                   x IN valuation_nonunits K ws)) /\
         IMAGE (laurent_gauss_residue (k,w) (kf,pr) o sg) ws =
         IMAGE (laurent_gauss_residue (k,w) (kf,pr))
               (laurent_gauss_ring (k,w) K) /\
         IMAGE (laurent_gauss_residue (k,w) (kf,pr) o sg)
               (ws INTER
                ring_carrier (subfield_generated K
                  (modular_jq k INSERT
                   IMAGE (laurent_const k) (ring_carrier k)))) =
         ring_carrier (subfield_generated (laurent_field kf)
           (IMAGE (laurent_const kf) (IMAGE pr w) UNION
            {ring_pow (laurent_field kf) (modular_jq kf) p}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
    `kf:C ring`; `pr:B->C`; `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_GAUSS_RING_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `K:(((1->num)->B)#((1->num)->B)->bool)ring`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
                 `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_VERTICAL_VALUATION_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "vv" (last cs))) THEN
  SUBGOAL_THEN
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`]
      VERTICAL_VALUATION_GAUSS_RING) THEN
    ASM_REWRITE_TAC[x1_function_field_bar];
    ALL_TAC] THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`)) THEN
  SUBGOAL_THEN
   `(!z. z IN ws
         ==> z IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
             sg z IN laurent_gauss_ring (k:B ring,w) K) /\
    (!z. z IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
         sg z IN laurent_gauss_ring (k:B ring,w) K
         ==> z IN ws)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`)) THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k:B ring,w) K (modular_jq k)
      (ws:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (K:(((1->num)->B)#((1->num)->B)->bool)ring,K) sg`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `sg:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `laurent_gauss_ring (k:B ring,w) K`]
    VALUATION_NONUNITS_AUTOMORPHISM_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "nus") THEN
  SUBGOAL_THEN
   `(ws:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of K /\
    laurent_gauss_ring (k:B ring,w) K subring_of K`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism
     (subring_generated K
       (ws:(((1->num)->B)#((1->num)->B)->bool)->bool),laurent_field kf)
     (laurent_gauss_residue (k:B ring,w) (kf:C ring,pr) o sg)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `subring_generated K (laurent_gauss_ring (k:B ring,w) K)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ws
        ==> ((laurent_gauss_residue (k:B ring,w) (kf:C ring,pr) o sg) x =
             ring_0 (laurent_field kf) <=>
             x IN valuation_nonunits K
                   (ws:(((1->num)->B)#((1->num)->B)->bool)->bool))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `x IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
      sg x IN laurent_gauss_ring (k:B ring,w) K`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "nus" SUBST1_TAC THEN
    ASM_SIMP_TAC[o_THM; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; o_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:((1->num)->B)#((1->num)->B)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `y IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC
     `(sg:(((1->num)->B)#((1->num)->B)->bool)->
          (((1->num)->B)#((1->num)->B)->bool)) permutes ring_carrier K` THEN
    REWRITE_TAC[permutes; EXISTS_UNIQUE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`laurent_const (k:B ring)`; `k:B ring`;
    `K:(((1->num)->B)#((1->num)->B)->bool)ring`; `w:B->bool`;
    `valuation_nonunits (k:B ring) w`;
    `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`; `modular_jq (k:B ring)`;
    `laurent_field (kf:C ring)`;
    `laurent_gauss_residue (k:B ring,w) (kf:C ring,pr) o
     (sg:(((1->num)->B)#((1->num)->B)->bool)->
         (((1->num)->B)#((1->num)->B)->bool))`]
    GAUSS_CONTRACTION_RESIDUE_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`]
    LAURENT_GAUSS_RESIDUE_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`; `p:num`;
                 `modular_jq (k:B ring)`] LAURENT_GAUSS_RESIDUE_QEXPAND) THEN
  ASM_SIMP_TAC[MODULAR_JQ; PRIME_IMP_NZ] THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`kf:C ring`; `p:num`] MODULAR_JQ_QEXPAND_CHAR) THEN
  MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `kf:C ring`; `pr:B->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[o_THM] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(a:B) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Small general lemmas for the count.                                       *)
(* ------------------------------------------------------------------------- *)

(* A generator of the nonunits of a discrete valuation ring (given as a
   valuation subring) is irreducible. *)
let VALUATION_NONUNITS_GENERATOR_IRREDUCIBLE = prove
 (`!(k:A ring) w u.
        valuation_subring k w /\ DVR(subring_generated k w) /\ u IN w /\
        valuation_nonunits k w = {ring_mul k u x | x IN w}
        ==> ring_irreducible (subring_generated k w) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ (w:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN w ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN valuation_nonunits k w <=> ?y. y IN w /\ x = ring_mul k u y`
  (LABEL_TAC "nu") THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. ring_unit (subring_generated k w) x <=>
          x IN w /\ ~(?y. y IN w /\ x = ring_mul k u y)`
  (LABEL_TAC "un") THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_RING_UNIT] THEN
    USE_THEN "nu" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPEC `subring_generated k (w:A->bool)` DVR_EXISTS_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[ring_irreducible] THEN
    USE_THEN "un" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SMT_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[ring_irreducible] THEN
  USE_THEN "un" (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ring_1 k:A` THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_MUL_RID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TAUT `~p \/ ~q <=> ~(p /\ q)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(u:A) IN ring_carrier k /\ c IN ring_carrier k /\ e IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_1 k:A = ring_mul k u (ring_mul k c e)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `u:A`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL; RING_MUL_RID]
        THEN
    UNDISCH_TAC `ring_mul k (a:A) b = u` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN RING_TAC;
    ALL_TAC] THEN
  USE_THEN "un" (MP_TAC o SPEC `ring_1 k:A`) THEN
  MP_TAC(ISPEC `subring_generated k (w:A->bool)` RING_UNIT_1) THEN
  REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[IN_SUBRING_1] THEN
  EXISTS_TAC `ring_mul k (c:A) e` THEN ASM_SIMP_TAC[IN_SUBRING_MUL]);;

(* The contraction of a valuation ring v of l to a subfield lies in v, and
   its nonunits are nonunits of v. *)
let VALUATION_SUBRING_CONTRACTION_OVER = prove
 (`!(l:A ring) s v.
        valuation_subring l v
        ==> (!x. x IN ring_carrier
                       (subring_generated (subfield_generated l s)
                         (v INTER ring_carrier (subfield_generated l s)))
                 ==> x IN v) /\
            (!x. x IN ring_carrier
                       (subring_generated (subfield_generated l s)
                         (v INTER ring_carrier (subfield_generated l s))) /\
                 ~ring_unit
                   (subring_generated (subfield_generated l s)
                     (v INTER ring_carrier (subfield_generated l s))) x
                 ==> ~ring_unit (subring_generated l v) x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:A ring`; `v:A->bool`; `s:A->bool`]
    VALUATION_SUBRING_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(v INTER ring_carrier (subfield_generated l (s:A->bool))) subring_of
    subfield_generated l s`
  ASSUME_TAC THENL [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               VALUATION_NONUNITS_RING_UNIT; IN_INTER] THEN
  ASM_MESON_TAC[]);;

(* A residue map f of a valuation ring v: its kernel is the set of the
   nonunits and its image is a subfield. *)
let VALUATION_RESIDUE_KERNEL_AND_IMAGE = prove
 (`!(l:A ring) v (Om:C ring) (f:A->C).
        valuation_subring l v /\ field Om /\
        ring_homomorphism (subring_generated l v,Om) f /\
        (!x. x IN v ==> (f x = ring_0 Om <=> x IN valuation_nonunits l v))
        ==> {x | x IN v /\ f x = ring_0 Om} =
            {x | x IN v /\ ~ring_unit (subring_generated l v) x} /\
            IMAGE f v subfield_of Om`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[VALUATION_NONUNITS_RING_UNIT] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [`l:A ring`; `v:A->bool`; `Om:C ring`; `f:A->C`]
      VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]]);;

(* Two arithmetic facts of the count. *)
let SQUARE_SUB_ONE_MUL_SPLIT = prove
 (`!p d. 1 <= p ==> (p EXP 2 - 1) * d = (p - 1) * d + p * ((p - 1) * d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `?q. p = q + 1` (X_CHOOSE_THEN `q:num` SUBST1_TAC) THENL
   [EXISTS_TAC `p - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; ADD_SUB] THEN
  SUBGOAL_THEN `(q + 1) * (q + 1) = (q * q + 2 * q) + 1` SUBST1_TAC THENL
   [CONV_TAC NUM_RING; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB] THEN CONV_TAC NUM_RING);;

let ADD_MUL_SQUEEZE = prove
 (`!n a x p. n = a + p * a /\ n <= x + p * x /\ x <= a
             ==> a = x /\ n = x + p * x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p * x <= p * a` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`n = a + p * a`; `n <= x + p * x`; `x <= a`] THEN
  SPEC_TAC(`p * a`,`b:num`) THEN SPEC_TAC(`p * x`,`y:num`) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The count. K the field of X_1(N) over k (characteristic 0, a discrete     *)
(* valuation ring w with a residue map pr onto kf of characteristic p), E =  *)
(* k(j) inside K, W0 the Gauss ring of K, sg an automorphism of K over k     *)
(* with sg j = j(t^p), ws the preimage of W0 under sg, different from W0 and *)
(* over the Gauss ring of E. If [K:E] <= (p^2 - 1) d and (p - 1) d <= [res   *)
(* W0 : kf(j)], then W0 and ws are the only vertical valuations of K, a      *)
(* generator u of the nonunits of w generates the nonunits of both,          *)
(* [res W0 : kf(j)] = (p - 1) d and [K:E] = (p^2 - 1) d. (The residue        *)
(* degrees of W0 and ws over the Gauss ring of E are [res W0 : kf(j)] and    *)
(* [res W0 : kf(j^p)] = p [res W0 : kf(j)]; their sum is at most [K:E].)     *)
(* ------------------------------------------------------------------------- *)

let VERTICAL_VALUATIONS_X1_OF_DEGREES = prove
 (`!(k:B ring) (h:real->B) w N (kf:C ring) (pr:B->C) p sg ws d u
    (K:(((1->num)->B)#((1->num)->B)->bool)ring).
     field k /\ ring_char k = 0 /\ ring_homomorphism(rational_field,k) h /\
     valuation_subring k w /\ DVR(subring_generated k w) /\
     valuation_residue_map (k,w) (kf,pr) /\ IMAGE pr w = ring_carrier kf /\
     prime p /\ ring_char kf = p /\ ~(N = 0) /\
     u IN w /\ valuation_nonunits k w = {ring_mul k u x | x IN w} /\
     K = laurent_base_change (rational_field,k) h (x1_function_field N) /\
     sg IN group_carrier(galois_group (k,K) (laurent_const k)) /\
     sg (modular_jq k) = laurent_qexpand k p (modular_jq k) /\
     ws = {z | z IN ring_carrier K /\ sg z IN laurent_gauss_ring (k,w) K} /\
     ~(ws = laurent_gauss_ring (k,w) K) /\
     (!t. t IN ring_carrier(poly_ring k (:1)) /\
          (!n. coeff n t IN w) /\
          (?n. ~(coeff n t IN valuation_nonunits k w))
          ==> poly_extend (k,laurent_field k) (laurent_const k)
                (\i:1. modular_jq k) t IN ws /\
              ring_inv K
               (poly_extend (k,laurent_field k) (laurent_const k)
                 (\i:1. modular_jq k) t) IN ws) /\
     extension_degree
      (subfield_generated K
        (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),K) I <=
     (p EXP 2 - 1) * d /\
     (p - 1) * d <=
     extension_degree
      (subfield_generated (laurent_field kf)
        (IMAGE (laurent_const kf) (ring_carrier kf) UNION {modular_jq kf}),
       subring_generated (laurent_field kf)
        (IMAGE (laurent_gauss_residue (k,w) (kf,pr))
               (laurent_gauss_ring (k,w) K))) I
     ==> (!vw. vertical_valuation (k,w) K (modular_jq k) vw
               ==> vw = laurent_gauss_ring (k,w) K \/ vw = ws) /\
         (!vw z. vertical_valuation (k,w) K (modular_jq k) vw /\
                 z IN valuation_nonunits K vw
                 ==> ?y. y IN vw /\ z = ring_mul K (laurent_const k u) y) /\
         extension_degree
          (subfield_generated (laurent_field kf)
            (IMAGE (laurent_const kf) (ring_carrier kf) UNION
             {modular_jq kf}),
           subring_generated (laurent_field kf)
            (IMAGE (laurent_gauss_residue (k,w) (kf,pr))
                   (laurent_gauss_ring (k,w) K))) I =
         (p - 1) * d /\
         extension_degree
          (subfield_generated K
            (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
           K) I =
         (p EXP 2 - 1) * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!z. z IN ws
         ==> z IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
             sg z IN laurent_gauss_ring (k:B ring,w) K) /\
    (!z. z IN ring_carrier (K:(((1->num)->B)#((1->num)->B)->bool)ring) /\
         sg z IN laurent_gauss_ring (k:B ring,w) K
         ==> z IN ws)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `valuation_nonunits (k:B ring) w`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `K:(((1->num)->B)#((1->num)->B)->bool)ring`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
                 `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_VERTICAL_VALUATION_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast cs) THEN LABEL_TAC "vv" (last cs))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
                 `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_VERTICAL_VALUATION_CONTRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC (el 0 cs) THEN ASSUME_TAC (el 1 cs) THEN
    LABEL_TAC "irr" (el 2 cs) THEN LABEL_TAC "ct" (el 3 cs)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
    `kf:C ring`; `pr:B->C`; `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_GAUSS_RING_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`]
      VERTICAL_VALUATION_GAUSS_RING) THEN
    ASM_REWRITE_TAC[x1_function_field_bar];
    ALL_TAC] THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k,w) K (modular_jq k)
      (laurent_gauss_ring (k:B ring,w) K)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [vertical_valuation] o
    check (fun th -> concl th =
     `vertical_valuation (k,w) K (modular_jq k)
        (laurent_gauss_ring (k:B ring,w) K)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP] o
    check (fun th -> can (find_term ((=) `galois_group
      (k:B ring,K:(((1->num)->B)#((1->num)->B)->bool)ring)
      (laurent_const k)`)) (concl th))) THEN
  SUBGOAL_THEN `!a:B. a IN w ==> a IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vertical_valuation (k:B ring,w) K (modular_jq k)
      (ws:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[vertical_valuation] THEN
  MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `sg:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `laurent_gauss_ring (k:B ring,w) K`]
    VALUATION_NONUNITS_AUTOMORPHISM_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  CONJ_TAC THEN X_GEN_TAC `a:B` THEN DISCH_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:B ring`; `w:B->bool`; `a:B`]
      VALUATION_NONUNITS_IN_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k:B ring,w) K (modular_jq k)
      (ws:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `w:B->bool`; `N:num`;
    `kf:C ring`; `pr:B->C`; `p:num`;
    `sg:(((1->num)->B)#((1->num)->B)->bool)->
        (((1->num)->B)#((1->num)->B)->bool)`;
    `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `K:(((1->num)->B)#((1->num)->B)->bool)ring`]
    X1_SIGMA_PREIMAGE_RESIDUE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  USE_THEN "ct" (fun th ->
    ASSUME_TAC(MATCH_MP th (ASSUME
     `vertical_valuation (k:B ring,w) K (modular_jq k)
        (ws:(((1->num)->B)#((1->num)->B)->bool)->bool)`))) THEN
  SUBGOAL_THEN
   `finite_extension
     (subfield_generated K
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:B ring))),
      (K:(((1->num)->B)#((1->num)->B)->bool)ring)) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `congruence_subgroup_1 N`]
      TRANSCENDENTAL_AND_FINITE_ADJOIN_JQ_LBC_QEXP_FIELD) THEN
    REWRITE_TAC[GSYM x1_function_field_c; GSYM x1_function_field] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; GSYM MAT2_TPOW_1;
                 CONGRUENCE_SUBGROUP_1_TRANSLATION;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `separable_extension
     (subfield_generated K
       (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:B ring))),
      (K:(((1->num)->B)#((1->num)->B)->bool)ring)) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION;
                 RING_CHAR_SUBFIELD_GENERATED] THEN
    MP_TAC(ISPECL [`k:B ring`;
      `K:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `laurent_const (k:B ring)`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SMT_TAC[field_extension];
    ALL_TAC] THEN
  ABBREV_TAC
   `E = subfield_generated (K:(((1->num)->B)#((1->num)->B)->bool)ring)
         (modular_jq k INSERT IMAGE (laurent_const k)
            (ring_carrier (k:B ring)))` THEN
  ABBREV_TAC `w0 = laurent_gauss_ring (k:B ring,w) K` THEN
  ABBREV_TAC
   `OE = (w0:(((1->num)->B)#((1->num)->B)->bool)->bool) INTER
         ring_carrier (E:(((1->num)->B)#((1->num)->B)->bool)ring)` THEN
  ABBREV_TAC `Om = laurent_field (kf:C ring)` THEN
  ABBREV_TAC `res = laurent_gauss_residue (k:B ring,w) (kf:C ring,pr)` THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE
    [ASSUME `IMAGE (pr:B->C) w = ring_carrier kf`;
     ASSUME `(ws:(((1->num)->B)#((1->num)->B)->bool)->bool) INTER ring_carrier
         (E:(((1->num)->B)#((1->num)->B)->bool)ring) = OE`] o
   check (fun th -> is_eq(concl th) &&
     can (find_term ((=)
         `(res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
             C)->bool)) o
                 (sg:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
                     num)->B)->bool))`))
         (lhs(concl th)) &&
     can (find_term ((=) `E:(((1->num)->B)#((1->num)->B)->bool)ring`))
         (lhs(concl th)))) THEN
  ABBREV_TAC
   `Kj = subfield_generated (Om:(((1->num)->C)#((1->num)->C)->bool)ring)
          (IMAGE (laurent_const kf) (ring_carrier (kf:C ring)) UNION
           {modular_jq kf})` THEN
  ABBREV_TAC
   `Kjp = subfield_generated (Om:(((1->num)->C)#((1->num)->C)->bool)ring)
           (IMAGE (laurent_const kf) (ring_carrier (kf:C ring)) UNION
            {ring_pow Om (modular_jq kf) p})` THEN
  SUBGOAL_THEN
   `(OE:(((1->num)->B)#((1->num)->B)->bool)->bool) subring_of E /\ field
       (E:(((1->num)->B)#((1->num)->B)->bool)ring) /\
    ring_homomorphism (E,K:(((1->num)->B)#((1->num)->B)->bool)ring) I /\
    ring_carrier (subring_generated E
        (OE:(((1->num)->B)#((1->num)->B)->bool)->bool)) = OE`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ c /\ (a ==> d) ==> a /\ b /\ c /\ d`) THEN
    SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN
    ASM_SMT_TAC[valuation_subring; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:B ring))`;
    `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        VALUATION_SUBRING_CONTRACTION_OVER) THEN
  MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:B ring))`;
    `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`]
        VALUATION_SUBRING_CONTRACTION_OVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
          `Om:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
        bool)`] VALUATION_RESIDUE_KERNEL_AND_IMAGE) THEN
  MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`;
          `Om:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `(res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
        bool)) o
            (sg:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
                num)->B)->bool))`]
    VALUATION_RESIDUE_KERNEL_AND_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (kf:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_residue_map]; ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE
   [ASSUME `laurent_field (kf:C ring) =
       (Om:(((1->num)->C)#((1->num)->C)->bool)ring)`]
   (MATCH_MP LAURENT_CONST (ASSUME `field (kf:C ring)`))) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier (Kj:(((1->num)->C)#((1->num)->C)->bool)ring) subfield_of Om /\
    ring_carrier (Kjp:(((1->num)->C)#((1->num)->C)->bool)ring) subfield_of Om`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Kj"; "Kjp"] THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier (Kjp:(((1->num)->C)#((1->num)->C)->bool)ring) SUBSET
       ring_carrier (Kj:(((1->num)->C)#((1->num)->C)->bool)ring)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(IMAGE (laurent_const kf) (ring_carrier (kf:C ring)) UNION
       {modular_jq kf}) SUBSET ring_carrier
           (Kj:(((1->num)->C)#((1->num)->C)->bool)ring)`
    MP_TAC THENL
     [EXPAND_TAC "Kj" THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
      REWRITE_TAC[UNION_SUBSET; SING_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN STRIP_TAC THEN
    EXPAND_TAC "Kjp" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
    MATCH_MP_TAC IN_SUBRING_POW THEN
    ASM_SIMP_TAC[SUBFIELD_IMP_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated Om (IMAGE
       (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
           C)->bool)) w0) =
    subring_generated Om (IMAGE res w0) /\
    ring_carrier (subfield_generated Om (IMAGE
        (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) w0)) =
    IMAGE res w0 /\
    ring_carrier (Kj:(((1->num)->C)#((1->num)->C)->bool)ring) SUBSET IMAGE
        (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) w0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_EQ_SUBRING_GENERATED;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `ring_carrier
          (Kj:(((1->num)->C)#((1->num)->C)->bool)ring)`)) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated Om (ring_carrier
       (Kj:(((1->num)->C)#((1->num)->C)->bool)ring)) = Kj /\
    subfield_generated Om (ring_carrier
        (Kjp:(((1->num)->C)#((1->num)->C)->bool)ring)) = Kjp`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Kj"; "Kjp"] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Om:(((1->num)->C)#((1->num)->C)->bool)ring`; `ring_carrier
      (Kjp:(((1->num)->C)#((1->num)->C)->bool)ring)`;
    `ring_carrier (Kj:(((1->num)->C)#((1->num)->C)->bool)ring)`; `IMAGE
        (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) w0`]
    EXTENSION_DEGREE_SUBFIELD_TOWER) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`kf:C ring`; `p:num`] MODULAR_JQ_RELFINRANK_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions (subring_generated
       (E:(((1->num)->B)#((1->num)->B)->bool)ring) OE,E) I /\
    ring_homomorphism (subring_generated
        (E:(((1->num)->B)#((1->num)->B)->bool)ring)
            OE,K:(((1->num)->B)#((1->num)->B)->bool)ring) I /\
    ~(w0:(((1->num)->B)#((1->num)->B)->bool)->bool = ws) /\ 1 <= p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_FIELD_OF_FRACTIONS;
                 RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ; ARITH_RULE `1 <= p <=> ~(p = 0)`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated (E:(((1->num)->B)#((1->num)->B)->bool)ring)
      OE`; `E:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `K:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `I:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
            bool)`;
                `I:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
                    num)->B)->bool)`;
    `I:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->num)->B)->
        bool)`;
    `{x | x IN ring_carrier (subring_generated
        (E:(((1->num)->B)#((1->num)->B)->bool)ring) OE) /\
          ~ring_unit (subring_generated E OE) x}`;
    `w0:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `ws:(((1->num)->B)#((1->num)->B)->bool)->bool`;
            `Om:(((1->num)->C)#((1->num)->C)->bool)ring`;
    `res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
        bool)`;
    `(res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->C)->
        bool)) o
            (sg:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
                num)->B)->bool))`;
    `IMAGE (\x.
        (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) (I x))
           (ring_carrier (subring_generated
               (E:(((1->num)->B)#((1->num)->B)->bool)ring) OE))`;
    `IMAGE
        (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) w0`;
    `IMAGE (\x.
        ((res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) o
                (sg:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
                    num)->B)->bool))) (I x))
           (ring_carrier (subring_generated
               (E:(((1->num)->B)#((1->num)->B)->bool)ring) OE))`;
    `IMAGE
        ((res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->num)->
            C)->bool)) o
                (sg:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->B)#((1->
                    num)->B)->bool))) ws`]
    DVR_TWO_VALUATION_SUBRINGS_OF_FINRANK_LE_SUM) THEN
  REWRITE_TAC[I_THM; ETA_AX; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `D0 = extension_degree
          (Kj:(((1->num)->C)#((1->num)->C)->bool)ring,
           subring_generated Om (IMAGE
               (res:(((1->num)->B)#((1->num)->B)->bool)->(((1->num)->C)#((1->
                   num)->C)->bool)) w0)) I` THEN
  ABBREV_TAC `n = extension_degree
      (E:(((1->num)->B)#((1->num)->B)->bool)ring,K:(((1->num)->B)#((1->num)->
          B)->bool)ring) I` THEN
  MP_TAC(SPECL [`p:num`; `d:num`] SQUARE_SUB_ONE_MUL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p * ((p - 1) * d) <= p * D0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`n <= (p EXP 2 - 1) * d`; `(p - 1) * d <= D0`;
      `p * ((p - 1) * d) <= p * D0`;
      `(p EXP 2 - 1) * d = (p - 1) * d + p * ((p - 1) * d)`] THEN
    SPEC_TAC(`(p EXP 2 - 1) * d`,`t:num`) THEN
    SPEC_TAC(`p * D0`,`b:num`) THEN
    SPEC_TAC(`p * ((p - 1) * d)`,`y:num`) THEN
    SPEC_TAC(`(p - 1) * d`,`x:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "VV")
    (CONJUNCTS_THEN2 (LABEL_TAC "U0") (LABEL_TAC "U1")))) THEN
  MP_TAC(SPECL [`n:num`; `D0:num`; `(p - 1) * d`; `p:num`]
    ADD_MUL_SQUEEZE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `!vw. vertical_valuation (k:B ring,w) K (modular_jq k) vw
         ==> vw = w0 \/ vw = (ws:(((1->num)->B)#((1->num)->B)->bool)->bool)`
  (LABEL_TAC "cls") THENL
   [X_GEN_TAC `vw:(((1->num)->B)#((1->num)->B)->bool)->bool` THEN DISCH_TAC
       THEN
    USE_THEN "VV" MATCH_MP_TAC THEN
    USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
     `vertical_valuation (k:B ring,w) K (modular_jq k)
        (vw:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
    USE_THEN "ct" (ASSUME_TAC o C MATCH_MP (ASSUME
     `vertical_valuation (k:B ring,w) K (modular_jq k)
        (vw:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
    MP_TAC(ISPECL [`K:(((1->num)->B)#((1->num)->B)->bool)ring`;
      `modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier (k:B ring))`;
      `vw:(((1->num)->B)#((1->num)->B)->bool)->bool`]
          VALUATION_SUBRING_CONTRACTION_OVER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "cls" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`vw:(((1->num)->B)#((1->num)->B)->bool)->bool`;
      `z:((1->num)->B)#((1->num)->B)->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_irreducible (subring_generated
       (E:(((1->num)->B)#((1->num)->B)->bool)ring) OE)
      (laurent_const (k:B ring) u)`
  ASSUME_TAC THENL
   [USE_THEN "irr" MATCH_MP_TAC THEN
    MATCH_MP_TAC VALUATION_NONUNITS_GENERATOR_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vv" (STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k:B ring,w) K (modular_jq k)
      (vw:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THEN
  SUBGOAL_THEN
   `z IN vw /\ ~ring_unit (subring_generated
       (K:(((1->num)->B)#((1->num)->B)->bool)ring) vw)
           (z:((1->num)->B)#((1->num)->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_NONUNITS_RING_UNIT] THEN
    ASM_SMT_TAC[VALUATION_NONUNITS_IN_SUBRING];
    ALL_TAC] THEN
  USE_THEN "cls" (DISJ_CASES_THEN SUBST_ALL_TAC o C MATCH_MP (ASSUME
   `vertical_valuation (k:B ring,w) K (modular_jq k)
      (vw:(((1->num)->B)#((1->num)->B)->bool)->bool)`)) THENL
   [USE_THEN "U0" MATCH_MP_TAC; USE_THEN "U1" MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_ig_valcount_saved_interface;;
type_invention_error := mg_ig_valcount_saved_tie;;
