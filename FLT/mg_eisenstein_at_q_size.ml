(* ========================================================================= *)
(* THE SIZE AT THE DESCENT PRIME q OF THE EISENSTEIN PART OF THE TORSION OF  *)
(* J_0(p), FROM THE MULTIPLICATIVE TYPE OF THE INERTIA DISPLACEMENTS.        *)
(*                                                                           *)
(* Setting: k an algebraically closed field of characteristic 0 that is      *)
(* Galois over its prime field, J = jzero k h p, q a prime other than p,     *)
(* n = q EXP m, W = jzero_eisenstein_part k h p {p,q} n and its partner      *)
(* W' = jzero_eisenstein_dual_part k h p {p,q} n, K0 the group of the        *)
(* inertia displacements at a place (vq,mq) of k over q. The main theorem:   *)
(*  - JZERO_EISENSTEIN_SIZE_AT_Q:                                            *)
(*      CARD (W INTER K0) * CARD (W' INTER K0) <= CARD J[q] * CARD W         *)
(*    (one text for q = 2 and for q odd; for q odd the proof gives the       *)
(*    bound CARD W).                                                         *)
(* It rests on three theorems: the inertia group acts on W INTER K0 and on   *)
(* W' INTER K0 through the exponent of the n-th roots of unity               *)
(* (MG_EISENSTEIN_MULT_TYPE of FLT/mg_eisenstein_at_q_mult.ml), and W,       *)
(* W' are the ends of chains of subgroups of J (JZERO_EISENSTEIN_PART_CHAIN, *)
(* JZERO_EISENSTEIN_DUAL_PART_CHAIN).                                        *)
(*                                                                           *)
(* The proof. Let G be the group of the classes killed by n and e a Weil     *)
(* pairing of the level n on it (JZERO_TORSION_WEIL_PAIRING_FACTS).          *)
(*  1 Isotropy: (e u' u)^2 = 1 for u' in W' INTER K0, u in W INTER K0 when   *)
(*    q = 2 (WEIL_PAIRING_INERTIA_TWO), and e u' u = 1 when q is odd         *)
(*    (PAIRING_SEMILINEAR_ODD_TRIVIAL at an inertia element that squares     *)
(*    the n-th roots of unity).                                              *)
(*  2 The splitting: every class of G is w * y with w in W and y orthogonal  *)
(*    on the right to W' INTER K0 (MODULE_FITTING_PAIRING_SPLIT: Fitting's   *)
(*    lemma for the finite module G over the Hecke algebra and the operators *)
(*    T_s - eisenstein_system p s, s a prime outside {p,q}; one number of    *)
(*    operators serves the finitely many elements of W' INTER K0).           *)
(*  3 The count (JZERO_EISENSTEIN_AT_Q_SETUP holds 1 and 2; then PAIRING_    *)
(*    ORTHOGONAL_SPLIT_CARD_LE, PAIRING_SQUARE_TRIVIAL_SPLIT_CARD_LE): with  *)
(*    X the right orthogonal of h = W' INTER K0, CARD h * CARD X <= CARD G   *)
(*    and CARD G * CARD (W INTER X) = CARD W * CARD X, so a subset of W      *)
(*    INTER X has at most CARD W / CARD h elements: W INTER K0 for q odd,    *)
(*    its squares for q = 2.                                                 *)
(*                                                                           *)
(* General lemmas (no curve enters):                                         *)
(*  - PAIRING_ID, PAIRING_PERFECT_CARD_EQ: a pairing into roots of unity,    *)
(*    multiplicative in each argument, is 1 at the neutral elements; two     *)
(*    finite abelian groups with a perfect pairing have the same order;      *)
(*  - PAIRING_ORTHOGONAL_SPLIT_CARD_LE, PAIRING_SQUARE_TRIVIAL_SPLIT_CARD_LE *)
(*    (step 3 for a perfect pairing of two groups);                          *)
(*  - SUBMODULE_GROUP_TORSION: the elements of a module killed by n form a   *)
(*    submodule; SUBMODULE_ITLIST_SMUL_CLOSED: a submodule is mapped to      *)
(*    itself by the products of operators;                                   *)
(*  - MODULE_FITTING_PAIRING_SPLIT (step 2 for a finite submodule with a     *)
(*    pairing);                                                              *)
(*  - CYCLOTOMIC_CHARACTER_CHAR_ZERO: in an algebraically closed field of    *)
(*    characteristic 0 an automorphism raises the n-th roots of unity to the *)
(*    power given by its cyclotomic character.                               *)
(*                                                                           *)
(* The file needs FLT/mg_eisenstein_at_q_base.ml (with it FLT/               *)
(* mg_eisenstein_at_q_lib.ml, FLT/mg_weil_inertia_two.ml, FLT/               *)
(* mg_eisenstein_kummer_fitting.ml, FLT/mg_eisenstein_part.ml) and the       *)
(* files of the three theorems. Its text is read with num on top, then       *)
(* real, then int; the interface and type_invention_error are restored at    *)
(* the end.                                                                  *)
(* ========================================================================= *)

let mg_eisenstein_at_q_size_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_eisenstein_at_q_mult.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_at_q_base.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_main.ml";;
type_invention_error := false;;
needs "FLT/mg_eisenstein_chain_dual.ml";;
type_invention_error := true;;

let mg_eisenstein_at_q_size_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A pairing of two groups into the roots of unity of a ring,                *)
(* multiplicative in each argument, takes the value 1 at the neutral         *)
(* element of either group.                                                  *)
(* ------------------------------------------------------------------------- *)

let PAIRING_ID = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N.
        ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y'))
        ==> (!y. y IN group_carrier G' ==> e (group_id G) y = ring_1 r) /\
            (!x. x IN group_carrier G ==> e x (group_id G') = ring_1 r)`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP PAIRING_POW) THEN
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`group_id G:A`; `y:B`; `0`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `group_id G':B`; `0`])] THEN
  ASM_REWRITE_TAC[GROUP_ID; group_pow; ring_pow] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two finite abelian groups with a pairing into roots of unity that is      *)
(* nondegenerate on both sides have the same number of elements              *)
(* (PAIRING_ORTHOGONAL_CARD_LE at the trivial subgroup, for e and for e      *)
(* with its arguments exchanged).                                            *)
(* ------------------------------------------------------------------------- *)

let PAIRING_PERFECT_CARD_EQ = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N.
        abelian_group G /\ FINITE(group_carrier G) /\
        abelian_group G' /\ FINITE(group_carrier G') /\
        integral_domain r /\ ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y')) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G' ==> e x y = ring_1 r)
             ==> x = group_id G) /\
        (!y. y IN group_carrier G' /\
             (!x. x IN group_carrier G ==> e x y = ring_1 r)
             ==> y = group_id G')
        ==> CARD(group_carrier G) = CARD(group_carrier G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                 `N:num`] PAIRING_ID) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`G':B group`; `G:A group`; `r:K ring`;
      `\(y:B) (x:A). (e:A->B->K) x y`; `N:num`;
      `{group_id G':B}`; `group_carrier G:A->bool`]
     PAIRING_ORTHOGONAL_CARD_LE) THEN
    REWRITE_TAC[TRIVIAL_SUBGROUP_OF; CARRIER_SUBGROUP_OF; IN_SING;
                CARD_SING; MULT_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL
     [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`; `N:num`;
      `{group_id G:A}`; `group_carrier G':B->bool`]
     PAIRING_ORTHOGONAL_CARD_LE) THEN
    ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; CARRIER_SUBGROUP_OF; IN_SING;
                    CARD_SING; MULT_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A perfect pairing of finite abelian groups G and G', a subgroup h of G    *)
(* with right orthogonal xo in G', and a subgroup w of G' with G' = w *      *)
(* xo. A subset a of w that is orthogonal to h has at most CARD w / CARD h   *)
(* elements: CARD h * CARD xo <= CARD G = CARD G', and CARD G' * CARD (w     *)
(* INTER xo) = CARD w * CARD xo, where a lies in w INTER xo.                 *)
(* ------------------------------------------------------------------------- *)

let PAIRING_ORTHOGONAL_SPLIT_CARD_LE = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N h w a.
        abelian_group G /\ FINITE(group_carrier G) /\
        abelian_group G' /\ FINITE(group_carrier G') /\
        integral_domain r /\ ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y')) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G' ==> e x y = ring_1 r)
             ==> x = group_id G) /\
        (!y. y IN group_carrier G' /\
             (!x. x IN group_carrier G ==> e x y = ring_1 r)
             ==> y = group_id G') /\
        h subgroup_of G /\ w subgroup_of G' /\ a SUBSET w /\
        (!x y. x IN h /\ y IN a ==> e x y = ring_1 r) /\
        (!z. z IN group_carrier G'
             ==> ?x y. x IN w /\ y IN group_carrier G' /\
                       (!u. u IN h ==> e u y = ring_1 r) /\
                       z = group_mul G' x y)
        ==> CARD h * CARD a <= CARD w`,
  let lemma = prove
   (`!a b c d e f:num.
        a * d <= f /\ f * e = c * d /\ b <= e /\ ~(f = 0)
        ==> a * b <= c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a * b) * f <= c * f:num` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[LE_MULT_RCANCEL]] THEN
    TRANS_TAC LE_TRANS `a * (f * e):num` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV
       [ARITH_RULE `(a * b) * f = a * (f * b):num`] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL];
      ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV
       [ARITH_RULE `a * (c * d) = c * (a * d):num`] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                 `N:num`] PAIRING_PERFECT_CARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `xo = {y:B | y IN group_carrier G' /\
                !u:A. u IN h ==> (e:A->B->K) u y = ring_1 r}` THEN
  SUBGOAL_THEN
   `(h:A->bool) SUBSET group_carrier G /\
    (w:B->bool) SUBSET group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(xo:B->bool) subgroup_of G'` ASSUME_TAC THENL
   [EXPAND_TAC "xo" THEN
    MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                   `N:num`; `h:A->bool`]
      PAIRING_RIGHT_ORTHOGONAL_SUBGROUP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(xo:B->bool) SUBSET group_carrier G'` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(w:B->bool) /\ FINITE(xo:B->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier G':B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                 `N:num`; `h:A->bool`; `xo:B->bool`]
    PAIRING_ORTHOGONAL_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "xo" THEN SIMP_TAC[IN_ELIM_THM]; DISCH_TAC] THEN
  SUBGOAL_THEN `group_setmul G' (w:B->bool) xo = group_carrier G'`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SETMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN X_GEN_TAC `z:B` THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check
     (is_exists o snd o dest_imp o snd o dest_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "xo" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G':B group`; `w:B->bool`; `xo:B->bool`]
    CARD_GROUP_SETMUL_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(a:B->bool) <= CARD(w INTER xo:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_INTER; SUBSET_INTER] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    EXPAND_TAC "xo" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(w:B->bool) SUBSET group_carrier G'` THEN
      UNDISCH_TAC `(a:B->bool) SUBSET w` THEN
      UNDISCH_TAC `(y:B) IN a` THEN SET_TAC[];
      X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!x y. x IN h /\ y IN a ==> (e:A->B->K) x y = ring_1 r` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`CARD(xo:B->bool)`; `CARD(w INTER xo:B->bool)`;
    `CARD(group_carrier G':B->bool)`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The same when the pairing has square 1 on h x h' for a subgroup h' of     *)
(* w: the squares of h' are orthogonal to h, and h' has at most CARD G'[2]   *)
(* times as many elements as squares.                                        *)
(* ------------------------------------------------------------------------- *)

let PAIRING_SQUARE_TRIVIAL_SPLIT_CARD_LE = prove
 (`!(G:A group) (G':B group) (r:K ring) (e:A->B->K) N h w h'.
        abelian_group G /\ FINITE(group_carrier G) /\
        abelian_group G' /\ FINITE(group_carrier G') /\
        integral_domain r /\ ~(N = 0) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G'
               ==> e x y IN ring_carrier r /\
                   ring_pow r (e x y) N = ring_1 r) /\
        (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                  y IN group_carrier G'
                  ==> e (group_mul G x x') y =
                      ring_mul r (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier G /\ y IN group_carrier G' /\
                  y' IN group_carrier G'
                  ==> e x (group_mul G' y y') =
                      ring_mul r (e x y) (e x y')) /\
        (!x. x IN group_carrier G /\
             (!y. y IN group_carrier G' ==> e x y = ring_1 r)
             ==> x = group_id G) /\
        (!y. y IN group_carrier G' /\
             (!x. x IN group_carrier G ==> e x y = ring_1 r)
             ==> y = group_id G') /\
        h subgroup_of G /\ w subgroup_of G' /\ h' subgroup_of G' /\
        h' SUBSET w /\
        (!x y. x IN h /\ y IN h' ==> ring_pow r (e x y) 2 = ring_1 r) /\
        (!z. z IN group_carrier G'
             ==> ?x y. x IN w /\ y IN group_carrier G' /\
                       (!u. u IN h ==> e u y = ring_1 r) /\
                       z = group_mul G' x y)
        ==> CARD h * CARD h' <=
            CARD {x | x IN group_carrier G' /\
                      group_pow G' x 2 = group_id G'} *
            CARD w`,
  let lemma = prove
   (`!a b c d t:num. a * d <= c /\ b <= d * t ==> a * b <= t * c`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC LE_TRANS `a * (d * t):num` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN
    GEN_REWRITE_TAC LAND_CONV
     [ARITH_RULE `a * (d * t) = t * (a * d):num`] THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:A. x IN h ==> x IN group_carrier G) /\
    (!y:B. y IN h' ==> y IN w) /\
    (!y:B. y IN h' ==> y IN group_carrier G')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `h:A->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`G':B group`; `h':B->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
    UNDISCH_TAC `(h':B->bool) SUBSET w` THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`; `N:num`;
    `h:A->bool`; `w:B->bool`; `IMAGE (\x:B. group_pow G' x 2) h'`]
   PAIRING_ORTHOGONAL_SPLIT_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:B` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `G':B group`; `r:K ring`; `e:A->B->K`;
                     `N:num`] PAIRING_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:B`; `2`]) THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`G':B group`; `h':B->bool`] GROUP_SQUARES_CARD_LE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC lemma THEN
  EXISTS_TAC `CARD(IMAGE (\x:B. group_pow G' x 2) h')` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The elements of a module that are killed by n (as elements of its group)  *)
(* form a submodule; a submodule is mapped to itself by every product of     *)
(* operators c s, s with P s (the products along lists of                    *)
(* FLT/mg_eisenstein_kummer_fitting.ml).                                     *)
(* ------------------------------------------------------------------------- *)

let SUBMODULE_GROUP_TORSION = prove
 (`!r G (e:A->B->B) n.
        module r (G,e)
        ==> submodule r (G,e)
             {x | x IN group_carrier G /\ group_pow G x n = group_id G}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  REWRITE_TAC[submodule; subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REWRITE_TAC[GROUP_ID; GROUP_POW_ID] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GSYM GROUP_INV_POW; GROUP_INV_ID];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID;
                 GROUP_ID];
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP MODULE_SMUL th;
                   GSYM(MATCH_MP MODULE_SMUL_POW th);
                   MATCH_MP MODULE_SMUL_ID th])]);;

let SUBMODULE_ITLIST_SMUL_CLOSED = prove
 (`!r G (e:A->B->B) (c:C->A) P u.
        module r (G,e) /\ (!s. P s ==> c s IN ring_carrier r) /\
        submodule r (G,e) u
        ==> !l z. ALL P l /\ z IN u
                  ==> ITLIST (\s y. e (c s) y) l z IN u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [submodule]) THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST; ALL] THEN
  MAP_EVERY X_GEN_TAC [`s:C`; `l:C list`] THEN DISCH_TAC THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check
   (is_conj o fst o dest_imp o snd o strip_forall o concl)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fitting's decomposition against a pairing. Let u be a FINITE submodule of *)
(* a module (G,smul), e a pairing of a group H with u into roots of unity,   *)
(* multiplicative in each argument, and v a FINITE subset of H such that     *)
(* every x in v is orthogonal to the images of u under all products of d     *)
(* operators c s (P s), d depending on x. Then every z in u is w * y with w  *)
(* in u killed by all products of some number of operators and y in u        *)
(* orthogonal to v. (One d0 serves v: MODULE_ITLIST_SMUL_IMAGE_UNIFORM;      *)
(* MODULE_FINITE_SUBMODULE_FITTING_SPLIT at d0 puts y into the subgroup      *)
(* generated by the images, which lies in the right orthogonal of v.)        *)
(* ------------------------------------------------------------------------- *)

let MODULE_FITTING_PAIRING_SPLIT = prove
 (`!r (G:B group) (smul:A->B->B) (c:C->A) P (H:D group) (k:K ring)
    (e:D->B->K) N u v.
        module r (G,smul) /\ (!s. P s ==> c s IN ring_carrier r) /\
        submodule r (G,smul) u /\ FINITE u /\ ~(N = 0) /\
        (!x y. x IN group_carrier H /\ y IN u
               ==> e x y IN ring_carrier k /\
                   ring_pow k (e x y) N = ring_1 k) /\
        (!x x' y. x IN group_carrier H /\ x' IN group_carrier H /\ y IN u
                  ==> e (group_mul H x x') y =
                      ring_mul k (e x y) (e x' y)) /\
        (!x y y'. x IN group_carrier H /\ y IN u /\ y' IN u
                  ==> e x (group_mul G y y') =
                      ring_mul k (e x y) (e x y')) /\
        v SUBSET group_carrier H /\ FINITE v /\
        (!x. x IN v
             ==> ?d. !l z. ALL P l /\ LENGTH l = d /\ z IN u
                           ==> e x (ITLIST (\s y. smul (c s) y) l z) =
                               ring_1 k)
        ==> !z. z IN u
                ==> ?w y. w IN u /\
                          (?d. !l. ALL P l /\ LENGTH l = d
                                   ==> ITLIST (\s y. smul (c s) y) l w =
                                       group_id G) /\
                          y IN u /\ (!x. x IN v ==> e x y = ring_1 k) /\
                          z = group_mul G w y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G (u:B->bool)) = u`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `smul:A->B->B`; `c:C->A`; `P:C->bool`;
    `u:B->bool`; `v:D->bool`; `\(x:D) (y:B). (e:D->B->K) x y = ring_1 k`]
   MODULE_ITLIST_SMUL_IMAGE_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:num` (LABEL_TAC "uni")) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `smul:A->B->B`; `c:C->A`; `P:C->bool`;
    `u:B->bool`] SUBMODULE_ITLIST_SMUL_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "clo") THEN
  SUBGOAL_THEN
   `{y:B | y IN u /\ !x:D. x IN v ==> (e:D->B->K) x y = ring_1 k}
    subgroup_of G`
  (LABEL_TAC "xs") THENL
   [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
    EXISTS_TAC `u:B->bool` THEN
    MP_TAC(ISPECL
     [`H:D group`; `subgroup_generated G (u:B->bool)`; `k:K ring`;
      `e:D->B->K`; `N:num`; `v:D->bool`]
     PAIRING_RIGHT_ORTHOGONAL_SUBGROUP) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:B group`; `smul:A->B->B`; `c:C->A`; `P:C->bool`;
    `u:B->bool`; `d0:num`; `z:B`]
   MODULE_FINITE_SUBMODULE_FITTING_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:B` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`G:B group`;
    `{y:B | y IN u /\ !x:D. x IN v ==> (e:D->B->K) x y = ring_1 k}`;
    `{ITLIST (\s y. (smul:A->B->B) ((c:C->A) s) y) l z | l,z |
      ALL (P:C->bool) l /\ LENGTH l = d0 /\ z IN u}`]
   SUBGROUP_GENERATED_MINIMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`l:C list`; `x:B`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "clo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:D` THEN DISCH_TAC THEN
      USE_THEN "uni" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In an algebraically closed field of characteristic 0 an automorphism      *)
(* raises every n-th root of unity to the power given by its cyclotomic      *)
(* character (a primitive n-th root exists there).                           *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_CHARACTER_CHAR_ZERO = prove
 (`!(k:A ring) n f.
        algebraically_closed_field k /\ ring_char k = 0 /\ ~(n = 0) /\
        ring_automorphism k f
        ==> !z. z IN ring_carrier k /\ ring_pow k z n = ring_1 k
                ==> f z = ring_pow k z
                            (num_of_int(cyclotomic_character k n f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z0:A`; `f:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

(* ------------------------------------------------------------------------- *)
(* The Eisenstein part and its partner are subgroups of J: each is the last  *)
(* term of a chain of subgroups (JZERO_EISENSTEIN_PART_CHAIN,                *)
(* JZERO_EISENSTEIN_DUAL_PART_CHAIN).                                        *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_PART_SUBGROUP_OF_CHAIN = prove
 (`!(k:A ring) (h:real->A) p q m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\ q divides p - 1
        ==> jzero_eisenstein_part k h p {p,q} (q EXP m) subgroup_of
            jzero k h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
    JZERO_EISENSTEIN_PART_CHAIN) THEN
  ASM_REWRITE_TAC[jzero_cyclotomic_chain] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CHOOSE_THEN
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
     (MP_TAC o CONJUNCT1))))) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
  SIMP_TAC[]);;

let JZERO_EISENSTEIN_DUAL_PART_SUBGROUP_OF_CHAIN =
 prove
 (`!(k:A ring) (h:real->A) p q m.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ring_homomorphism (rational_field,k) h /\
        prime p /\ prime q /\ ~(q = p) /\ q divides p - 1
        ==> jzero_eisenstein_dual_part k h p {p,q} (q EXP m) subgroup_of
            jzero k h p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
    JZERO_EISENSTEIN_DUAL_PART_CHAIN) THEN
  ASM_REWRITE_TAC[jzero_cyclotomic_chain] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CHOOSE_THEN
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
     (MP_TAC o CONJUNCT1))))) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The set-up at the descent prime: the group G of the classes killed by     *)
(* q EXP m with a Weil pairing e, the Eisenstein part and the two groups of  *)
(* displacements as subgroups of G, the splitting of G against the           *)
(* displacements in the partner, and the isotropy of the pairing on the two  *)
(* groups of displacements (square 1 for q = 2, trivial for q odd).          *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_AT_Q_SETUP = prove
 (`!(k:A ring) (h:real->A) p q vq mq m.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vq,mq) q
    ==> ?G e.
          abelian_group G /\ FINITE(group_carrier G) /\
          group_carrier G =
          {x | x IN group_carrier (jzero k h p) /\
               group_pow (jzero k h p) x (q EXP m) =
               group_id (jzero k h p)} /\
          group_pow G = group_pow (jzero k h p) /\
          group_id G = group_id (jzero k h p) /\
          (!x y. x IN group_carrier G /\ y IN group_carrier G
                 ==> e x y IN ring_carrier k /\
                     ring_pow k (e x y) (q EXP m) = ring_1 k) /\
          (!x x' y. x IN group_carrier G /\ x' IN group_carrier G /\
                    y IN group_carrier G
                    ==> e (group_mul G x x') y =
                        ring_mul k (e x y) (e x' y)) /\
          (!x y y'. x IN group_carrier G /\ y IN group_carrier G /\
                    y' IN group_carrier G
                    ==> e x (group_mul G y y') =
                        ring_mul k (e x y) (e x y')) /\
          (!x. x IN group_carrier G /\
               (!y. y IN group_carrier G ==> e x y = ring_1 k)
               ==> x = group_id G) /\
          (!y. y IN group_carrier G /\
               (!x. x IN group_carrier G ==> e x y = ring_1 k)
               ==> y = group_id G) /\
          jzero_eisenstein_part k h p {p,q} (q EXP m) subgroup_of G /\
          (jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
           jzero_inertia_displacements k h p (vq,mq)) subgroup_of G /\
          (jzero_eisenstein_dual_part k h p {p,q} (q EXP m) INTER
           jzero_inertia_displacements k h p (vq,mq)) subgroup_of G /\
          (!z. z IN group_carrier G
               ==> ?x y. x IN jzero_eisenstein_part k h p {p,q} (q EXP m) /\
                         y IN group_carrier G /\
                         (!u. u IN jzero_eisenstein_dual_part k h p {p,q}
                                    (q EXP m) INTER
                                   jzero_inertia_displacements k h p (vq,mq)
                              ==> e u y = ring_1 k) /\
                         z = group_mul G x y) /\
          (q = 2
           ==> !x y. x IN jzero_eisenstein_dual_part k h p {p,q} (q EXP m)
                          INTER jzero_inertia_displacements k h p (vq,mq) /\
                     y IN jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
                          jzero_inertia_displacements k h p (vq,mq)
                     ==> ring_pow k (e x y) 2 = ring_1 k) /\
          (~(q = 2)
           ==> !x y. x IN jzero_eisenstein_dual_part k h p {p,q} (q EXP m)
                          INTER jzero_inertia_displacements k h p (vq,mq) /\
                     y IN jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
                          jzero_inertia_displacements k h p (vq,mq)
                     ==> e x y = ring_1 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0) /\ ~(q EXP m = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(subfield_generated (k:A ring) {},k) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_IMP_ALGEBRAIC_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
    JZERO_EISENSTEIN_PART_SUBGROUP_OF_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "wj") THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `m:num`]
    JZERO_EISENSTEIN_DUAL_PART_SUBGROUP_OF_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dj") THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`; `vq:A->bool`;
                 `mq:A->bool`] JZERO_INERTIA_DISPLACEMENTS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "i1") (CONJUNCTS_THEN2 (LABEL_TAC "i2")
     (CONJUNCTS_THEN2 (LABEL_TAC "kj") (K ALL_TAC)))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `p:num`]
    MODULE_HECKE_MODULE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `jzero (k:A ring) h p`; `hecke_module_bar (k:A ring) h p`;
    `q EXP m`] SUBMODULE_GROUP_TORSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`hecke_alg`; `jzero (k:A ring) h p`; `hecke_module_bar (k:A ring) h p`;
    `{x | x IN group_carrier (jzero (k:A ring) h p) /\
          group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)}`]
   MODULE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `p:num`; `q EXP m`;
    `subgroup_generated (jzero (k:A ring) h p)
      {x | x IN group_carrier (jzero k h p) /\
           group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)}`]
   JZERO_TORSION_WEIL_PAIRING_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `G = subgroup_generated (jzero (k:A ring) h p)
         {x | x IN group_carrier (jzero k h p) /\
              group_pow (jzero k h p) x (q EXP m) =
              group_id (jzero k h p)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "car" o SYM) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "id")
     (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `e:mg_jzero_class->mg_jzero_class->A`
       (CONJUNCTS_THEN2 (LABEL_TAC "weil")
        (CONJUNCTS_THEN2 (LABEL_TAC "val")
         (CONJUNCTS_THEN2 (LABEL_TAC "ml")
          (CONJUNCTS_THEN2 (LABEL_TAC "mr")
           (CONJUNCTS_THEN2 (LABEL_TAC "nl")
            (CONJUNCTS_THEN2 (LABEL_TAC "nr")
              (LABEL_TAC "equi"))))))))))))))) THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier G
         ==> x IN group_carrier (jzero (k:A ring) h p) /\
             group_pow (jzero k h p) x (q EXP m) =
             group_id (jzero k h p)) /\
    (!x. x IN group_carrier (jzero (k:A ring) h p) /\
         group_pow (jzero k h p) x (q EXP m) = group_id (jzero k h p)
         ==> x IN group_carrier G)`
  (CONJUNCTS_THEN2 (LABEL_TAC "gj") (LABEL_TAC "jg")) THENL
   [USE_THEN "car" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (G:mg_jzero_class group) = group_pow (jzero (k:A ring) h p)`
  (LABEL_TAC "pw") THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GROUP_POW_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule hecke_alg (G,hecke_module_bar (k:A ring) h p)
              (group_carrier G)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBMODULE_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. prime s /\ ~(s IN {p:num,q})
        ==> ring_sub hecke_alg (hecke_gen s)
              (ring_of_int hecke_alg (eisenstein_system p s)) IN
            ring_carrier hecke_alg`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[RING_OF_INT] THEN
    ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s subgroup_of jzero (k:A ring) h p /\ s SUBSET group_carrier G
        ==> s subgroup_of G`
  (LABEL_TAC "sg") THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m)
         ==> x IN group_carrier G) /\
    (!x. x IN jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m)
         ==> x IN group_carrier G)`
  (CONJUNCTS_THEN2 (LABEL_TAC "wsub") (LABEL_TAC "dsub")) THENL
   [REWRITE_TAC[IN_JZERO_EISENSTEIN_PART; IN_JZERO_EISENSTEIN_DUAL_PART] THEN
    CONJ_TAC THEN GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "jg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m) subgroup_of G`
  (LABEL_TAC "wg") THENL
   [USE_THEN "sg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m) INTER
     jzero_inertia_displacements k h p (vq,mq)) subgroup_of G /\
    (jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m) INTER
     jzero_inertia_displacements k h p (vq,mq)) subgroup_of G`
  (CONJUNCTS_THEN2 (LABEL_TAC "hw") (LABEL_TAC "hd")) THENL
   [CONJ_TAC THEN USE_THEN "sg" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBGROUP_OF_INTER] THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (inertia_group (subfield_generated (k:A ring) {},k) I
                             (subring_generated k vq) mq)
        ==> t IN group_carrier(galois_group (subfield_generated k {},k) I)`
  (LABEL_TAC "gal") THENL
   [USE_THEN "i1" MP_TAC THEN USE_THEN "i2" MP_TAC THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?nn. !b z. b IN group_carrier
                     (inertia_group (subfield_generated (k:A ring) {},k) I
                                    (subring_generated k vq) mq) /\
               z IN ring_carrier k /\ ring_pow k z (q EXP m) = ring_1 k
               ==> b z = ring_pow k z (nn b)`
  (X_CHOOSE_THEN `nn:(A->A)->num` (LABEL_TAC "cyc")) THENL
   [EXISTS_TAC
     `\b:A->A. num_of_int(cyclotomic_character (k:A ring) (q EXP m) b)` THEN
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `q EXP m`; `b:A->A`]
      CYCLOTOMIC_CHARACTER_CHAR_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MP_TAC(ISPECL [`I:A->A`; `b:A->A`; `subfield_generated (k:A ring) {}`;
                     `k:A ring`] GALOIS_GROUP_RING_AUTOMORPHISM) THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "gal" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x. a IN group_carrier
                 (inertia_group (subfield_generated (k:A ring) {},k) I
                                (subring_generated k vq) mq) /\
          x IN jzero_inertia_displacements k h p (vq,mq) /\
          (x IN jzero_eisenstein_part k h p {p,q} (q EXP m) \/
           x IN jzero_eisenstein_dual_part k h p {p,q} (q EXP m))
          ==> mg_jzero_act k a x = group_pow (jzero k h p) x (nn a)`
  (LABEL_TAC "mt") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MG_EISENSTEIN_MULT_TYPE THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `vq:A->bool`; `mq:A->bool`; `m:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m) INTER
     jzero_inertia_displacements k h p (vq,mq)) SUBSET group_carrier G /\
    FINITE(jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m) INTER
           jzero_inertia_displacements k h p (vq,mq))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[FINITE_SUBSET]
     `FINITE (t:B->bool) /\ s SUBSET t ==> s SUBSET t /\ FINITE s`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier G
        ==> ?x y. x IN jzero_eisenstein_part (k:A ring) h p {p,q}
                        (q EXP m) /\
                  y IN group_carrier G /\
                  (!u. u IN jzero_eisenstein_dual_part k h p {p,q}
                             (q EXP m) INTER
                            jzero_inertia_displacements k h p (vq,mq)
                       ==> (e:mg_jzero_class->mg_jzero_class->A) u y =
                           ring_1 k) /\
                  z = group_mul G x y`
  (LABEL_TAC "split") THENL
   [MP_TAC(ISPECL
     [`hecke_alg`; `G:mg_jzero_class group`;
      `hecke_module_bar (k:A ring) h p`;
      `\s. ring_sub hecke_alg (hecke_gen s)
             (ring_of_int hecke_alg (eisenstein_system p s))`;
      `\s. prime s /\ ~(s IN {p:num,q})`;
      `G:mg_jzero_class group`; `k:A ring`;
      `e:mg_jzero_class->mg_jzero_class->A`; `q EXP m`;
      `group_carrier (G:mg_jzero_class group)`;
      `jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`]
     MODULE_FITTING_PAIRING_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `u:mg_jzero_class` THEN
      REWRITE_TAC[IN_INTER; IN_JZERO_EISENSTEIN_DUAL_PART] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT1) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [`l:num list`; `z:mg_jzero_class`] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "gj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:mg_jzero_class` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:mg_jzero_class` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:mg_jzero_class` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))) THEN
    ASM_REWRITE_TAC[IN_JZERO_EISENSTEIN_PART] THEN
    USE_THEN "gj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t x y. t IN group_carrier
                  (inertia_group (subfield_generated (k:A ring) {},k) I
                                 (subring_generated k vq) mq) /\
            x IN group_carrier G /\ y IN group_carrier G
            ==> (e:mg_jzero_class->mg_jzero_class->A)
                  (mg_jzero_act k t x) (mg_jzero_act k t y) = t (e x y)`
  (LABEL_TAC "equi2") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "equi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "gal" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `multiplicative_type_nat G (mg_jzero_act (k:A ring))
      (group_carrier
        (inertia_group (subfield_generated k {},k) I
                       (subring_generated k vq) mq)) nn
      (jzero_eisenstein_dual_part k h p {p,q} (q EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)) /\
    multiplicative_type_nat G (mg_jzero_act (k:A ring))
      (group_carrier
        (inertia_group (subfield_generated k {},k) I
                       (subring_generated k vq) mq)) nn
      (jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[multiplicative_type_nat; IN_INTER] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "mt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `q = 2
    ==> !x y. x IN jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m)
                   INTER jzero_inertia_displacements k h p (vq,mq) /\
              y IN jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
                   jzero_inertia_displacements k h p (vq,mq)
              ==> ring_pow k ((e:mg_jzero_class->mg_jzero_class->A) x y) 2 =
                  ring_1 k`
  (LABEL_TAC "iso2") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `vq:A->bool`; `mq:A->bool`; `G:mg_jzero_class group`;
      `G:mg_jzero_class group`; `e:mg_jzero_class->mg_jzero_class->A`;
      `m:num`; `mg_jzero_act (k:A ring)`; `mg_jzero_act (k:A ring)`;
      `nn:(A->A)->num`;
      `jzero_eisenstein_dual_part (k:A ring) h p {p,2} (2 EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`;
      `jzero_eisenstein_part (k:A ring) h p {p,2} (2 EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`]
     WEIL_PAIRING_INERTIA_TWO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(q = 2)
    ==> !x y. x IN jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m)
                   INTER jzero_inertia_displacements k h p (vq,mq) /\
              y IN jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
                   jzero_inertia_displacements k h p (vq,mq)
              ==> (e:mg_jzero_class->mg_jzero_class->A) x y = ring_1 k`
  (LABEL_TAC "isoo") THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ODD(q EXP m)` ASSUME_TAC THENL
     [MP_TAC(SPEC `q:num` PRIME_ODD) THEN ASM_REWRITE_TAC[ODD_EXP] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_RATIONAL_SETTING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `q:num`; `vq:A->bool`;
                   `mq:A->bool`; `m:num`] QBAR_RATIONAL_INERTIA_SQUARE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier k /\ ring_pow k z (q EXP m) = ring_1 k
          ==> (t:A->A) z = ring_pow k z (nn t)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "cyc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:mg_jzero_class`; `y:mg_jzero_class`] THEN
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:mg_jzero_class) IN group_carrier G /\ y IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "dsub" MATCH_MP_TAC; USE_THEN "wsub" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:mg_jzero_class group`; `G:mg_jzero_class group`; `k:A ring`;
      `e:mg_jzero_class->mg_jzero_class->A`; `q EXP m`;
      `mg_jzero_act (k:A ring) t`; `mg_jzero_act (k:A ring) t`; `t:A->A`;
      `(nn:(A->A)->num) t`; `x:mg_jzero_class`; `y:mg_jzero_class`]
     PAIRING_SEMILINEAR_ODD_TRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "equi2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`G:mg_jzero_class group`; `e:mg_jzero_class->mg_jzero_class->A`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE SIZE AT q: the two groups of displacements against the classes killed *)
(* by q and the Eisenstein part. For q = 2 the pairing has square 1 on them  *)
(* (PAIRING_SQUARE_TRIVIAL_SPLIT_CARD_LE; the classes of G killed by 2 are   *)
(* classes of J killed by 2); for q odd it is trivial on them (PAIRING_      *)
(* ORTHOGONAL_SPLIT_CARD_LE) and J[q] holds the neutral class.               *)
(* ------------------------------------------------------------------------- *)

let JZERO_EISENSTEIN_SIZE_AT_Q = prove
 (`!(k:A ring) (h:real->A) p q vq mq m.
    algebraically_closed_field k /\ ring_char k = 0 /\
    galois_extension(subfield_generated k {},k) I /\
    ring_homomorphism (rational_field,k) h /\
    prime p /\ prime q /\ ~(q = p) /\ q divides p - 1 /\
    valuation_lies_over k (vq,mq) q
    ==> CARD(jzero_eisenstein_part k h p {p,q} (q EXP m) INTER
             jzero_inertia_displacements k h p (vq,mq)) *
        CARD(jzero_eisenstein_dual_part k h p {p,q} (q EXP m) INTER
             jzero_inertia_displacements k h p (vq,mq)) <=
        CARD {x | x IN group_carrier (jzero k h p) /\
                  group_pow (jzero k h p) x q = group_id (jzero k h p)} *
        CARD(jzero_eisenstein_part k h p {p,q} (q EXP m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0) /\ ~(q EXP m = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN
    MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`] QBAR_SETTING_RATIONAL_FACTS) THEN
  ASM_REWRITE_TAC[qbar_setting] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE {x | x IN group_carrier (jzero (k:A ring) h p) /\
                group_pow (jzero k h p) x q = group_id (jzero k h p)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC JZERO_TORSION_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `h:real->A`; `p:num`; `q:num`; `vq:A->bool`;
                `mq:A->bool`; `m:num`] JZERO_EISENSTEIN_AT_Q_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:mg_jzero_class group`
   (X_CHOOSE_THEN `e:mg_jzero_class->mg_jzero_class->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "car" o SYM)
         (CONJUNCTS_THEN2 (LABEL_TAC "pw")
           (CONJUNCTS_THEN2 (LABEL_TAC "id") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> x IN group_carrier (jzero (k:A ring) h p)`
  (LABEL_TAC "gj") THENL
   [USE_THEN "car" (fun th -> REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q = 2` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && is_eq(lhand(concl th)))) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:mg_jzero_class group`; `G:mg_jzero_class group`; `k:A ring`;
      `e:mg_jzero_class->mg_jzero_class->A`; `2 EXP m`;
      `jzero_eisenstein_dual_part (k:A ring) h p {p,2} (2 EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`;
      `jzero_eisenstein_part (k:A ring) h p {p,2} (2 EXP m)`;
      `jzero_eisenstein_part (k:A ring) h p {p,2} (2 EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`]
     PAIRING_SQUARE_TRIVIAL_SPLIT_CARD_LE) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] LE_TRANS)) THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && is_neg(lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:mg_jzero_class group`; `G:mg_jzero_class group`; `k:A ring`;
      `e:mg_jzero_class->mg_jzero_class->A`; `q EXP m`;
      `jzero_eisenstein_dual_part (k:A ring) h p {p,q} (q EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`;
      `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m)`;
      `jzero_eisenstein_part (k:A ring) h p {p,q} (q EXP m) INTER
       jzero_inertia_displacements k h p (vq,mq)`]
     PAIRING_ORTHOGONAL_SPLIT_CARD_LE) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] LE_TRANS)) THEN
    GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(n:num) = 1 * n`] THEN
    REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `group_id (jzero (k:A ring) h p)` THEN
    REWRITE_TAC[GROUP_ID; GROUP_POW_ID]]);;

the_interface := mg_eisenstein_at_q_size_saved_interface;;
type_invention_error := mg_eisenstein_at_q_size_saved_tie;;
