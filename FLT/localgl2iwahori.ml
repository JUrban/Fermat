(* ========================================================================= *)
(* The Iwahori Hecke algebra of GL2 over the field of fractions of a         *)
(* discrete valuation ring: the double cosets of the Iwahori subgroup, their *)
(* left cosets, the multiplication of their indicators, the Bruhat           *)
(* decomposition, the normalizing element and the quadratic relation.        *)
(*                                                                           *)
(* Setting (that of FLT/localgl2.ml): a DVR r with field of fractions k      *)
(* through h:A->B (field_of_fractions(r,k) h), an irreducible element p of   *)
(* r, and G = general_linear_group k (2 x 2 matrices). The Iwahori subgroup  *)
(* is I = local_congruence_subgroup_0 r h p 1, the image under h of the      *)
(* matrices of GL2(r) whose lower left entry lies in the maximal ideal; a    *)
(* double coset I g I is group_setmul G (right_coset G I g) I, and the       *)
(* Hecke algebra of the pair (G,I) with coefficients in a commutative ring   *)
(* r0 is hecke_functions G I r0 with hecke_convolution and the indicators    *)
(* hecke_indicator G I r0 g (FLT/localgl2.ml, section D3h). The elements     *)
(*   t n = ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k) (ring_1 k)   *)
(*   w   = ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)             *)
(*   om  = ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)                  *)
(* are diag(p^n,1), the Weyl element and the element normalizing I; q is     *)
(* CARD(ring_carrier(quotient_ring r (ideal_generated r {p}))).              *)
(*                                                                           *)
(* Main results, for GL2 (all in the setting above).                         *)
(*                                                                           *)
(*   GL2_IWAHORI_SUBGROUP: I is the image of the matrices over r with unit   *)
(*     diagonal entries and lower left entry divisible by p.                 *)
(*   GL2_IWAHORI_DOUBLE_COSET_DIAG: I t(n) I is the image of the matrices    *)
(*     y over r with y21 divisible by p, y22 a unit and determinant p^n      *)
(*     times a unit; GL2_IWAHORI_DOUBLE_COSET_DIAG_REGULAR: so for 1 <= n    *)
(*     its elements have lower left entry in the maximal ideal, a unit       *)
(*     trace and determinant p^n times a unit.                               *)
(*   GL2_IWAHORI_DOUBLE_COSET_DIAG_MUL: I t(m) I t(n) I = I t(m + n) I.      *)
(*   GL2_IWAHORI_DIAG_HECKE_COSET_SYSTEM: the matrices [p^n, b; 0, 1], b in  *)
(*     a set of representatives of r modulo p^n, form a coset system of      *)
(*     I t(n) I; GL2_IWAHORI_DIAG_HECKE_COSET_SYSTEM_HAS_SIZE and            *)
(*     GL2_IWAHORI_DIAG_LEFT_COSETS_HAS_SIZE: I t(n) I consists of q^n left  *)
(*     cosets of I, when the residue field is finite.                        *)
(*   GL2_IWAHORI_HECKE_INDICATOR_DIAG_MUL: the convolution of the            *)
(*     indicators of I t(m) I and I t(n) I is the indicator of I t(m+n) I    *)
(*     (no finiteness is needed).                                            *)
(*   GL2_IWAHORI_DOUBLE_COSET_WEYL, GL2_IWAHORI_BRUHAT_DECOMPOSITION:        *)
(*     I w I is the image of the matrices of GL2(r) whose lower left entry   *)
(*     is a unit, and the image of GL2(r) is the disjoint union of I and     *)
(*     I w I; GL2_IWAHORI_WEYL_HECKE_COSET_SYSTEM: the [b, 1; 1, 0], b in    *)
(*     a set of representatives of r modulo p, form a coset system of        *)
(*     I w I (q left cosets).                                                *)
(*   GL2_IWAHORI_HECKE_INDICATOR_WEYL_MUL_SELF: the quadratic relation       *)
(*     S * S = (q - 1) S + q 1 for the indicator S of I w I.                 *)
(*   GL2_IWAHORI_NORMALIZER: om lies in G, om I = I om, om om is the         *)
(*     scalar p, w om = diag(p,1) and om w = diag(1,p) (over any ring:       *)
(*     GL2_IWAHORI_NORMALIZER_CONJUGATION, GL2_IWAHORI_NORMALIZER_MUL);      *)
(*     GL2_IWAHORI_HECKE_INDICATOR_NORMALIZER: the indicator Om of           *)
(*     I om = om I is a Hecke function, Om * Om is the indicator C of the    *)
(*     scalar p, S * Om is the indicator U of I diag(p,1) I and Om * S the   *)
(*     indicator V of I diag(1,p) I.                                         *)
(*   GL2_IWAHORI_HECKE_CENTRAL_ELEMENT: Z = S * Om + Om * S - (q - 1) Om     *)
(*     = U + V - (q - 1) Om commutes with S, Om and U, and                   *)
(*     U * U = Z * U - q C.                                                  *)
(*                                                                           *)
(* General results, for any group G with a subgroup u and any coefficient    *)
(* ring r0 (supplements to section D3h of FLT/localgl2.ml).                  *)
(*                                                                           *)
(*   HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM: the convolution of the        *)
(*     indicator of u g u with a left invariant function f is the sum of     *)
(*     the translates of f by the inverses of a coset system of u g u.       *)
(*   HECKE_INDICATOR_NORMALIZER_MUL, HECKE_CONVOLUTION_INDICATOR_NORMALIZER_ *)
(*     LEFT, _RIGHT: an element z with z u = u z gives a Hecke function      *)
(*     that acts by translation and multiplies indicators by translating     *)
(*     the double coset.                                                     *)
(*   HECKE_CONVOLUTION_QUADRATIC_CENTRAL: the algebra of the last theorem    *)
(*     above, from S * S = a S + b 1 and (Om * Om) * S = S * (Om * Om).      *)
(*   HECKE_CONVOLUTION_ASSOC_GEN, _LADD_GEN, _LMUL_GEN, _LSUB_GEN, _LID_GEN, *)
(*     HECKE_CONVOLUTION_LEFT_INVARIANT: the left invariant functions form   *)
(*     a module over the Hecke algebra under convolution;                    *)
(*     HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM_MUL: the product of two      *)
(*     indicators acts as the iterated sum over their coset systems.         *)
(*   RING_RESIDUE_SYSTEM_EXISTS, _MUL, _POW, _POW_CARD: systems of           *)
(*     representatives modulo an ideal, a product and a power.               *)
(*                                                                           *)
(* Method. Everything is read off from matrices over r: a matrix of the      *)
(* double coset of diag(t,1) is one with y21 in (p), y22 a unit and          *)
(* determinant t times a unit (GL2_IWAHORI_INTEGRAL_CELL_MUL,                *)
(* GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE), so that left cosets are told        *)
(* apart by the residue of y12 / y22, and the convolutions are computed as   *)
(* sums over a coset system of the left factor                               *)
(* (HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM). The first sections are        *)
(* about an arbitrary group G with a subgroup u: double cosets of            *)
(* normalizing elements, coset systems, the difference of Hecke functions,   *)
(* the algebra of the quadratic relation and the module of left invariant    *)
(* functions; then residue systems modulo a product in an integral domain    *)
(* and units of a DVR. The matrix diag(p,1) is written                       *)
(* ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k); it is t 1, and t 0 is   *)
(* the identity of G (GL2_IWAHORI_DIAG_CLAUSES).                             *)
(*                                                                           *)
(* The file sets the numeral priority to num after its needs line and        *)
(* restores the interface at the end; type_invention_error is switched off   *)
(* for the needs line only.                                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 62 of the 75 theorems of this file are kept.  *)

let localgl2iwahori_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localgl2.ml";;
type_invention_error := localgl2iwahori_saved_tie;;

let localgl2iwahori_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Products of explicit 2 x 2 matrices whose entries are ring elements or    *)
(* units among the assumptions (LOCALGL2_MAT2_MUL_TAC with                   *)
(* LOCALGL2_CARRIER_TAC for the side conditions).                            *)
(* ------------------------------------------------------------------------- *)

let LOCALGL2_MAT2_MUL_CARRIER_TAC =
  REPEAT(W(fun (asl,w) ->
    let tm = find_term
      (fun t -> can (PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2) t) w in
    let th0 = PART_MATCH (lhand o rand) RING_MATRIX_MUL_MAT2 tm in
    SUBGOAL_THEN (lhand(concl th0))
      (fun cth -> REWRITE_TAC[MP th0 cth]) THENL
     [LOCALGL2_CARRIER_TAC THEN NO_TAC; ALL_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Double cosets u g u of a subgroup u of a group G: they lie in G, the      *)
(* double coset of the identity is u, and an element z that normalizes u     *)
(* (z u = u z, as in normal_subgroup_of) translates double cosets:           *)
(* z (u g u) = u (z g) u and (u g u) z = u (g z) u.                          *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_COSET_SUBSET = prove
 (`!(G:A group) (u:A->bool) g.
        u subgroup_of G /\ g IN group_carrier G
        ==> group_setmul G (right_coset G u g) u SUBSET group_carrier G`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_SETMUL THEN
  ASM_SIMP_TAC[RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET]);;

let DOUBLE_COSET_ID = prove
 (`!(G:A group) (u:A->bool).
        u subgroup_of G
        ==> group_setmul G (right_coset G u (group_id G)) u = u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[EXTENSION; IN_DOUBLE_COSET] THEN X_GEN_TAC `z:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_ID]]);;

let DOUBLE_COSET_NORMALIZER = prove
 (`!(G:A group) (u:A->bool) z g.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z /\ g IN group_carrier G
        ==> left_coset G z (group_setmul G (right_coset G u g) u) =
            group_setmul G (right_coset G u (group_mul G z g)) u /\
            right_coset G (group_setmul G (right_coset G u g) u) z =
            group_setmul G (right_coset G u (group_mul G g z)) u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_coset; right_coset] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  REWRITE_TAC[GSYM GROUP_SETMUL_SING] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_SETMUL_ASSOC; GROUP_SETMUL; SING_SUBSET];
    ASM_SIMP_TAC[GSYM GROUP_SETMUL_ASSOC; GROUP_SETMUL; SING_SUBSET]]);;

let DOUBLE_COSET_NORMALIZER_TRANSLATE = prove
 (`!(G:A group) (u:A->bool) z.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z
        ==> !g x. g IN group_carrier G /\ x IN group_carrier G
                  ==> (group_mul G (group_inv G z) x IN
                       group_setmul G (right_coset G u g) u <=>
                       x IN group_setmul G
                             (right_coset G u (group_mul G z g)) u) /\
                      (group_mul G x (group_inv G z) IN
                       group_setmul G (right_coset G u g) u <=>
                       x IN group_setmul G
                             (right_coset G u (group_mul G g z)) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`; `g:A`]
    DOUBLE_COSET_NORMALIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  CONJ_TAC THEN CONV_TAC SYM_CONV THENL
   [MATCH_MP_TAC IN_LEFT_COSET; MATCH_MP_TAC IN_RIGHT_COSET] THEN
  ASM_SIMP_TAC[DOUBLE_COSET_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Hecke coset systems: two systems of one double coset have the same size,  *)
(* a system enumerates the left cosets in the double coset, and a finite     *)
(* system makes the indicator a Hecke function.                              *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_LEFT_COSETS = prove
 (`!(G:A group) (u:A->bool) (g:A) (s:K->bool) (reps:K->A).
        hecke_coset_system G u g s reps
        ==> {left_coset G x u | x |
             x IN group_setmul G (right_coset G u g) u} =
            IMAGE (\i. left_coset G (reps i) u) s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let HECKE_INDICATOR_INVARIANT = prove
 (`!(G:A group) u (r0:R ring) g y x.
        u subgroup_of G /\ g IN group_carrier G /\ y IN u /\
        x IN group_carrier G
        ==> hecke_indicator G u r0 g (group_mul G y x) =
            hecke_indicator G u r0 g x /\
            hecke_indicator G u r0 g (group_mul G x y) =
            hecke_indicator G u r0 g x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!z:A. z IN u ==> z IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator; IN_DOUBLE_COSET] THEN BETA_TAC THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(p <=> q) ==> (if p then a:R else b) = (if q then a else b)`) THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))
  THENL
   [MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G y) a:A`; `b:A`] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `group_mul G (group_inv G (y:A))`) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_MUL;
                 GROUP_INV];
    MAP_EVERY EXISTS_TAC [`group_mul G y a:A`; `b:A`] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL];
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b (group_inv G y):A`] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `group_inv G (y:A)` o
                  AP_TERM `group_mul (G:A group)`) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID;
                 GROUP_MUL; GROUP_INV];
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b y:A`] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL]]);;

let HECKE_COSET_SYSTEM_HECKE_INDICATOR = prove
 (`!(G:A group) u (r0:R ring) g (s:K->bool) (reps:K->A).
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\ FINITE s
        ==> hecke_indicator G u r0 g IN hecke_functions G u r0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_INDICATOR_IN_HECKE_FUNCTIONS THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\i. left_coset G ((reps:K->A) i) (u:A->bool)) s` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP HECKE_COSET_SYSTEM_LEFT_COSETS) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `x:A` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:A` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `g:A`] RIGHT_COSET) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL] THEN
  MAP_EVERY EXISTS_TAC [`x:A`; `group_id G:A`] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

let HECKE_INDICATOR_IN_CARRIER = prove
 (`!(G:A group) u (r0:R ring) g x.
        hecke_indicator G u r0 g x IN ring_carrier r0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_indicator] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* The convolution of the indicator of u g u with a function f that is left  *)
(* invariant under u is the sum of the translates of f by the inverses of a  *)
(* coset system of u g u (the local lemma of                                 *)
(* GL2_HECKE_INDICATOR_DIAG_PI_MUL_DIAG_POW in FLT/localgl2.ml, without      *)
(* its finiteness hypothesis).                                               *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM = prove
 (`!(G:A group) u (r0:R ring) g (s:K->bool) (reps:K->A) f x.
        u subgroup_of G /\ g IN group_carrier G /\
        hecke_coset_system G u g s reps /\
        (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
        (!y x. y IN u /\ x IN group_carrier G ==> f(group_mul G y x) = f x) /\
        x IN group_carrier G
        ==> hecke_convolution G u r0 (hecke_indicator G u r0 g) f x =
            ring_sum r0 s (\i. f(group_mul G (group_inv G (reps i)) x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_coset_system] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_setmul G (right_coset G u g) u <=>
          ?a b. a IN u /\ b IN u /\ x = group_mul G (group_mul G a g) b`
  (LABEL_TAC "dc") THENL
   [REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_setmul G (right_coset G u g) u ==> x IN group_carrier G`
  ASSUME_TAC THENL
   [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x v:A. x IN group_setmul G (right_coset G u g) u /\ v IN u
            ==> group_mul G x v IN group_setmul G (right_coset G u g) u`
  ASSUME_TAC THENL
   [USE_THEN "dc" (fun th -> REWRITE_TAC[th]) THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`a:A`; `group_mul G b (v:A)`] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G
          ==> ?b. b IN u /\ (@y. y IN left_coset G z u) = group_mul G z b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@y. y IN IMAGE (group_mul G z) u) IN IMAGE (group_mul G (z:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`z:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z b:A. z IN group_carrier G /\ b IN u
            ==> left_coset G (group_mul G z b) u = left_coset G z u`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV_MUL; GROUP_INV] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_convolution; hecke_indicator] THEN BETA_TAC THEN
  REMOVE_THEN "dc" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 (IMAGE (\i. left_coset G ((reps:K->A) i) u) s)
      (\c. ring_mul r0
            (if (@y. y IN c) IN group_setmul G (right_coset G u g) u
             then ring_1 r0 else ring_0 r0)
            ((f:A->R)(group_mul G (group_inv G (@y:A. y IN c)) x)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `z:A` THEN
    DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THEN
    SUBGOAL_THEN
     `~(group_mul G z (b:A) IN group_setmul G (right_coset G u g) u)`
    (fun th -> REWRITE_TAC[th]) THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `?i. i IN s /\
            left_coset G (group_mul G z b) u = left_coset G ((reps:K->A) i) u`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
      EXISTS_TAC `i:K` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MUL_LZERO THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(reps:K->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  USE_THEN "rep" (MP_TAC o SPEC `(reps:K->A) i`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `group_mul G ((reps:K->A) i) b IN group_setmul G (right_coset G u g) u`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; RING_MUL_LID] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL] THEN
  MATCH_MP_TAC RING_MUL_LID THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A normalizing element z: its double coset is the single left coset z u,   *)
(* its indicator is a Hecke function, convolution with it is translation     *)
(* by the inverse of z, and it multiplies indicators by translating the      *)
(* double coset (HECKE_INDICATOR_CENTRAL_MUL is the case of a central z).    *)
(* ------------------------------------------------------------------------- *)

let HECKE_COSET_SYSTEM_NORMALIZER = prove
 (`!(G:A group) (u:A->bool) z.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z
        ==> hecke_coset_system G u z {z} (\i. i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`]
    DOUBLE_COSET_NORMALIZER_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `group_id G:A`) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID; GROUP_MUL_LID; DOUBLE_COSET_ID] THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(z:A) IN group_setmul G (right_coset G u z) u`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DOUBLE_COSET] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_setmul G (right_coset G u z) u
          ==> left_coset G y u = left_coset G z u`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`]
        DOUBLE_COSET_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`; `y:A`]
      LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[hecke_coset_system; IN_SING] THEN ASM_MESON_TAC[]);;

let HECKE_INDICATOR_NORMALIZER = prove
 (`!(G:A group) u (r0:R ring) z.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z
        ==> hecke_indicator G u r0 z IN hecke_functions G u r0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `z:A`; `{z:A}`;
                 `\i:A. i`] HECKE_COSET_SYSTEM_HECKE_INDICATOR) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_SING] THEN
  MATCH_MP_TAC HECKE_COSET_SYSTEM_NORMALIZER THEN ASM_REWRITE_TAC[]);;

let HECKE_CONVOLUTION_INDICATOR_NORMALIZER_LEFT = prove
 (`!(G:A group) u (r0:R ring) z f x.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z /\
        (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
        (!y x. y IN u /\ x IN group_carrier G ==> f(group_mul G y x) = f x) /\
        x IN group_carrier G
        ==> hecke_convolution G u r0 (hecke_indicator G u r0 z) f x =
            f(group_mul G (group_inv G z) x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `z:A`; `{z:A}`;
                 `\i:A. i`; `f:A->R`; `x:A`]
    HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HECKE_COSET_SYSTEM_NORMALIZER THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let HECKE_CONVOLUTION_INDICATOR_NORMALIZER_RIGHT = prove
 (`!(G:A group) u (r0:R ring) z f x.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z /\
        (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
        (!y x. y IN u /\ x IN group_carrier G ==> f(group_mul G x y) = f x) /\
        x IN group_carrier G
        ==> hecke_convolution G u r0 f (hecke_indicator G u r0 z) x =
            f(group_mul G x (group_inv G z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`]
    DOUBLE_COSET_NORMALIZER_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `group_id G:A`) THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID; GROUP_MUL_LID; DOUBLE_COSET_ID] THEN
  DISCH_THEN(LABEL_TAC "tr") THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> (group_mul G (group_inv G y) x IN
               group_setmul G (right_coset G u z) u <=>
               left_coset G y u =
               left_coset G (group_mul G x (group_inv G z)) u)`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_INV] THEN
    USE_THEN "tr" (MP_TAC o SPEC `group_mul G (group_inv G y) (x:A)`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  ABBREV_TAC `v:A = group_mul G x (group_inv G z)` THEN
  SUBGOAL_THEN `(v:A) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[hecke_convolution; hecke_indicator] THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r0 {left_coset G (v:A) u}
     (\c. ring_mul r0 ((f:A->R)(@y. y IN c))
           (if group_mul G (group_inv G (@y. y IN c)) x IN
               group_setmul G (right_coset G u z) u
            then ring_1 r0 else ring_0 r0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN
      EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:A->bool` THEN REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `c:A->bool`]
      GL2_LEFT_COSET_SELECT) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `y:A = @y:A. y IN c` THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "key" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_SING] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `left_coset G (v:A) u`]
    GL2_LEFT_COSET_SELECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `v:A` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y:A = @y:A. y IN left_coset G v u` THEN STRIP_TAC THEN
  USE_THEN "key" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `v:A`; `y:A`]
    LEFT_COSET_EQ_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[RING_MUL_RID]);;

let HECKE_INDICATOR_NORMALIZER_MUL = prove
 (`!(G:A group) u (r0:R ring) z g.
        u subgroup_of G /\ z IN group_carrier G /\
        left_coset G z u = right_coset G u z /\ g IN group_carrier G
        ==> hecke_convolution G u r0 (hecke_indicator G u r0 z)
              (hecke_indicator G u r0 g) =
            hecke_indicator G u r0 (group_mul G z g) /\
            hecke_convolution G u r0 (hecke_indicator G u r0 g)
              (hecke_indicator G u r0 z) =
            hecke_indicator G u r0 (group_mul G g z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> hecke_indicator G u (r0:R ring) g x IN ring_carrier r0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[hecke_indicator] THEN
    COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `z:A`]
    DOUBLE_COSET_NORMALIZER_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A`) THEN DISCH_THEN(LABEL_TAC "tr") THEN
  CONJ_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  ASM_CASES_TAC `(x:A) IN group_carrier G` THENL
   [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `z:A`;
                   `hecke_indicator G u (r0:R ring) (g:A)`; `x:A`]
      HECKE_CONVOLUTION_INDICATOR_NORMALIZER_LEFT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HECKE_INDICATOR_INVARIANT]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[hecke_indicator] THEN
    USE_THEN "tr" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    SUBGOAL_THEN
     `~((x:A) IN group_setmul G (right_coset G u (group_mul G z g)) u)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_mul G z g:A`]
        DOUBLE_COSET_SUBSET) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[hecke_convolution; hecke_indicator]];
    MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `z:A`;
                   `hecke_indicator G u (r0:R ring) (g:A)`; `x:A`]
      HECKE_CONVOLUTION_INDICATOR_NORMALIZER_RIGHT) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HECKE_INDICATOR_INVARIANT]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[hecke_indicator] THEN
    USE_THEN "tr" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    SUBGOAL_THEN
     `~((x:A) IN group_setmul G (right_coset G u (group_mul G g z)) u)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `group_mul G g z:A`]
        DOUBLE_COSET_SUBSET) THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[hecke_convolution; hecke_indicator]]]);;

(* ------------------------------------------------------------------------- *)
(* The module of left invariant functions. The convolution f * F of a Hecke  *)
(* function f with a function F that is left invariant under u is again      *)
(* left invariant, and these functions form a module over the Hecke algebra: *)
(* the convolution is additive and homogeneous in f, the indicator of u      *)
(* acts as the identity, and f1 * (f2 * F) = (f1 * f2) * F. The indicator    *)
(* of u g u acts as the sum of the translates of F by the inverses of a      *)
(* coset system (HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM), so an identity   *)
(* between convolutions of indicators is an identity between the coset sum   *)
(* operators. The proofs of the first, second and fourth theorem and of the  *)
(* translation lemma are those of HECKE_CONVOLUTION_LADD, _LMUL and _ASSOC   *)
(* of FLT/localgl2.ml, which are the case where F is a Hecke function.       *)
(* ------------------------------------------------------------------------- *)

let HECKE_CONVOLUTION_LADD_GEN =
  let rsadd = prove
   (`!r s (f:K->A) g.
        FINITE {a | a IN s /\ ~(f a = ring_0 r)} /\
        FINITE {a | a IN s /\ ~(g a = ring_0 r)} /\
        (!a. a IN s ==> f a IN ring_carrier r /\ g a IN ring_carrier r)
        ==> ring_sum r s (\x. ring_add r (f x) (g x)) =
            ring_add r (ring_sum r s f) (ring_sum r s g)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `t = {a | a IN s /\ ~((f:K->A) a = ring_0 r)} UNION
                    {a | a IN s /\ ~(g a = ring_0 r)}` THEN
    SUBGOAL_THEN `t SUBSET (s:K->bool) /\ FINITE t /\
                  (!a. a IN s /\ ~(a IN t)
                       ==> (f:K->A) a = ring_0 r /\ g a = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[FINITE_UNION] THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!h:K->A. (!a. a IN s /\ ~(a IN t) ==> h a = ring_0 r)
               ==> ring_sum r s h = ring_sum r t h`
    (LABEL_TAC "sup") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "sup" (fun th -> MAP_EVERY (fun tm -> MP_TAC(SPEC tm th))
     [`\x. ring_add r ((f:K->A) x) (g x)`; `f:K->A`; `g:K->A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_ADD THEN ASM SET_TAC[]) in
  prove
 (`!(G:A group) u (r0:R ring) f1 f2 f3.
        u subgroup_of G /\
        f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0 /\
        (!x. f3 x IN ring_carrier r0)
        ==> hecke_convolution G u r0 (\x. ring_add r0 (f1 x) (f2 x)) f3 =
            (\x. ring_add r0 (hecke_convolution G u r0 f1 f3 x)
                             (hecke_convolution G u r0 f2 f3 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!f (x:A). f IN hecke_functions G u r0 ==> (f x:R) IN ring_carrier r0`
  (LABEL_TAC "val") THENL
   [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (g:(A->bool)->R).
        f IN hecke_functions G u r0 /\ (!c. g c IN ring_carrier r0)
        ==> FINITE {c | c IN {left_coset G y u | y | y IN group_carrier G} /\
                        ~(ring_mul r0 (f(@y. y IN c)) (g c) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G y u | y |
                 y IN group_carrier G /\ ~((f:A->R) y = ring_0 r0)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul r0 ((f:A->R)(group_mul G y b))
                    (g(left_coset G y u)) = ring_0 r0)` THEN
    UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0] THEN
  ASM_SIMP_TAC[RING_ADD_RDISTRIB] THEN MATCH_MP_TAC rsadd THEN
  ASM_SIMP_TAC[RING_MUL]);;

let HECKE_CONVOLUTION_LMUL_GEN =
  let rslmul = prove
   (`!r s (f:K->A) c.
        FINITE {a | a IN s /\ ~(f a = ring_0 r)} /\ c IN ring_carrier r /\
        (!a. a IN s ==> f a IN ring_carrier r)
        ==> ring_sum r s (\x. ring_mul r c (f x)) =
            ring_mul r c (ring_sum r s f)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `\x. ring_mul r c ((f:K->A) x)`;
                   `{a | a IN s /\ ~((f:K->A) a = ring_0 r)}`; `s:K->bool`]
                  RING_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL_RZERO];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `f:K->A`;
                   `{a | a IN s /\ ~((f:K->A) a = ring_0 r)}`; `s:K->bool`]
                  RING_SUM_SUPERSET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[IN_ELIM_THM]) in
  prove
 (`!(G:A group) u (r0:R ring) c f1 f2.
        u subgroup_of G /\ c IN ring_carrier r0 /\
        f1 IN hecke_functions G u r0 /\ (!x. f2 x IN ring_carrier r0)
        ==> hecke_convolution G u r0 (\x. ring_mul r0 c (f1 x)) f2 =
            (\x. ring_mul r0 c (hecke_convolution G u r0 f1 f2 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `!f (x:A). f IN hecke_functions G u r0 ==> (f x:R) IN ring_carrier r0`
  (LABEL_TAC "val") THENL
   [REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (g:(A->bool)->R).
        f IN hecke_functions G u r0 /\ (!c. g c IN ring_carrier r0)
        ==> FINITE {c | c IN {left_coset G y u | y | y IN group_carrier G} /\
                        ~(ring_mul r0 (f(@y. y IN c)) (g c) = ring_0 r0)}`
  (LABEL_TAC "supp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{left_coset G y u | y |
                 y IN group_carrier G /\ ~((f:A->R) y = ring_0 r0)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
      SIMP_TAC[hecke_functions; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)
      MP_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    DISCH_TAC THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul r0 ((f:A->R)(group_mul G y b))
                    (g(left_coset G y u)) = ring_0 r0)` THEN
    UNDISCH_TAC `(f:A->R) IN hecke_functions G u r0` THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; hecke_convolution] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RZERO] THEN
  ASM_SIMP_TAC[GSYM RING_MUL_ASSOC] THEN MATCH_MP_TAC rslmul THEN
  ASM_SIMP_TAC[RING_MUL]);;

let HECKE_CONVOLUTION_LID_GEN = prove
 (`!(G:A group) u (r0:R ring) f x.
        u subgroup_of G /\
        (!x. x IN group_carrier G ==> f x IN ring_carrier r0) /\
        (!y x. y IN u /\ x IN group_carrier G ==> f(group_mul G y x) = f x) /\
        x IN group_carrier G
        ==> hecke_convolution G u r0 (hecke_indicator G u r0 (group_id G)) f
              x =
            f x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `r0:R ring`; `group_id G:A`;
                 `f:A->R`; `x:A`]
    HECKE_CONVOLUTION_INDICATOR_NORMALIZER_LEFT) THEN
  ASM_SIMP_TAC[GROUP_ID; LEFT_COSET_ID; RIGHT_COSET_ID;
               SUBGROUP_OF_IMP_SUBSET; GROUP_INV_ID; GROUP_MUL_LID]);;

let HECKE_CONVOLUTION_LEFT_TRANSLATE = prove
 (`!(G:A group) u (r0:R ring) f1 f2 v w.
        u subgroup_of G /\ f1 IN hecke_functions G u r0 /\
        (!y x. y IN u /\ x IN group_carrier G
               ==> f2(group_mul G y x) = f2 x) /\
        v IN group_carrier G /\ w IN group_carrier G
        ==> hecke_convolution G u r0 f1 f2 (group_mul G (group_inv G v) w) =
            ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
             (\d. ring_mul r0 (f1(group_mul G (group_inv G v) (@y. y IN d)))
                              (f2(group_mul G (group_inv G (@y. y IN d))
                                  w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  SUBGOAL_THEN
   `!y:A. y IN group_carrier G
          ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
  (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
    SUBGOAL_THEN
     `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
    MP_TAC THENL
     [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
      ASM_SIMP_TAC[GROUP_MUL_RID];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `(f1:A->R) IN hecke_functions G u r0` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a z t:A.
      a IN group_carrier G /\ z IN group_carrier G /\ t IN group_carrier G
      ==> ring_mul (r0:R ring)
            ((f1:A->R)(group_mul G a (@y. y IN left_coset G z u)))
            ((f2:A->R)
             (group_mul G (group_inv G (@y. y IN left_coset G z u)) t)) =
          ring_mul r0 (f1(group_mul G a z))
                      (f2(group_mul G (group_inv G z) t))`
  (LABEL_TAC "summandv") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GROUP_RULE
     `group_mul (G:A group) (group_inv G (group_mul G z b)) t =
      group_mul G (group_inv G b) (group_mul G (group_inv G z) t)`;
     GROUP_INV; GROUP_MUL] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z t:A.
      z IN group_carrier G /\ t IN group_carrier G
      ==> ring_mul (r0:R ring) ((f1:A->R)(@y. y IN left_coset G z u))
            ((f2:A->R)
             (group_mul G (group_inv G (@y. y IN left_coset G z u)) t)) =
          ring_mul r0 (f1 z) (f2(group_mul G (group_inv G z) t))`
  (LABEL_TAC "summand0") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[hecke_convolution; GROUP_MUL; GROUP_INV] THEN
  MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`\c:A->bool. left_coset G v c`;
                        `\c:A->bool. left_coset G (group_inv G v) c`] THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  (SUBGOAL_THEN
    `group_mul G v z IN group_carrier G /\
     group_mul G (group_inv G v) z IN group_carrier (G:A group)`
   STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC]) THEN
  ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_INV] THEN
  ASM_SIMP_TAC[GROUP_RULE
    `group_mul (G:A group) (group_inv G v) (group_mul G v z) = z`;
   GROUP_RULE
    `group_mul (G:A group) v (group_mul G (group_inv G v) z) = z`] THEN
  REWRITE_TAC[IN_ELIM_THM] THENL
   [ASM_SMT_TAC[]; CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]] THEN
  USE_THEN "summandv"
   (MP_TAC o SPECL [`group_inv G v:A`; `group_mul G v z:A`; `w:A`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "summand0"
   (MP_TAC o SPECL [`z:A`; `group_mul G (group_inv G v) w:A`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_RULE
    `group_mul (G:A group) (group_inv G v) (group_mul G v z) = z`;
   GROUP_RULE
    `group_mul (G:A group) (group_inv G (group_mul G v z)) w =
     group_mul G (group_inv G z) (group_mul G (group_inv G v) w)`]);;

let HECKE_CONVOLUTION_LEFT_INVARIANT = prove
 (`!(G:A group) u (r0:R ring) f1 f2 y x.
        u subgroup_of G /\ f1 IN hecke_functions G u r0 /\
        (!y x. y IN u /\ x IN group_carrier G
               ==> f2(group_mul G y x) = f2 x) /\
        y IN u /\ x IN group_carrier G
        ==> hecke_convolution G u r0 f1 f2 (group_mul G y x) =
            hecke_convolution G u r0 f1 f2 x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `(y:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `u:A->bool`; `r0:R ring`; `f1:A->R`; `f2:A->R`;
    `group_inv G (y:A)`; `x:A`] HECKE_CONVOLUTION_LEFT_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[hecke_convolution] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `u:A->bool`; `left_coset G (z:A) u`]
    GL2_LEFT_COSET_SELECT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `z:A` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  UNDISCH_TAC `(f1:A->R) IN hecke_functions G u r0` THEN
  REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let HECKE_CONVOLUTION_ASSOC_GEN =
  let fubini = prove
   (`!(r:R ring) (s:K->bool) (t:L->bool) s1 t1 p q w.
       FINITE s1 /\ s1 SUBSET s /\ FINITE t1 /\ t1 SUBSET t /\
       (!i. p i IN ring_carrier r) /\ (!i j. q i j IN ring_carrier r) /\
       (!j. w j IN ring_carrier r) /\
       (!i. i IN s /\ ~(i IN s1) ==> p i = ring_0 r) /\
       (!i j. i IN s1 /\ j IN t /\ ~(j IN t1) ==> q i j = ring_0 r)
       ==> ring_sum r s (\i. ring_mul r (p i)
                          (ring_sum r t (\j. ring_mul r (q i j) (w j)))) =
           ring_sum r t
            (\j. ring_mul r (ring_sum r s (\i. ring_mul r (p i) (q i j)))
                            (w j))`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:K->bool) (\i. ring_mul r ((p:K->R) i)
        (ring_sum r (t1:L->bool)
           (\j. ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum r (s1:K->bool) (\i. ring_mul r ((p:K->R) i)
          (ring_sum r (t:L->bool)
             (\j. ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUM];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
        BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_SIMP_TAC[RING_MUL_LZERO]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s1:K->bool) (\i. ring_sum r (t1:L->bool)
        (\j. ring_mul r ((p:K->R) i)
               (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_sum r (s1:K->bool)
        (\i. ring_mul r ((p:K->R) i)
               (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:R ring`;
        `\i j. ring_mul r ((p:K->R) i)
                 (ring_mul r ((q:K->L->R) i j) ((w:L->R) j))`;
        `s1:K->bool`; `t1:L->bool`] RING_SUM_SWAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o BETA_RULE);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_sum r (s1:K->bool)
        (\i. ring_mul r (ring_mul r ((p:K->R) i) ((q:K->L->R) i j))
                        ((w:L->R) j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:K` THEN
      DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[RING_MUL_ASSOC];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t1:L->bool) (\j. ring_mul r
        (ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)))
        ((w:L->R) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC RING_SUM_RMUL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (t:L->bool) (\j. ring_mul r
        (ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)))
        ((w:L->R) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:L` THEN DISCH_TAC THEN
      BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SIMP_TAC[RING_MUL_LZERO];
      MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:L` THEN STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN
       `ring_sum r (s1:K->bool)
          (\i. ring_mul r ((p:K->R) i) ((q:K->L->R) i j)) = ring_0 r`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ_0 THEN ASM_SIMP_TAC[RING_MUL_RZERO];
        ASM_SIMP_TAC[RING_MUL_LZERO]]]) in
  prove
   (`!(G:A group) u (r0:R ring) f1 f2 f3.
          u subgroup_of G /\
          f1 IN hecke_functions G u r0 /\ f2 IN hecke_functions G u r0 /\
          (!x. f3 x IN ring_carrier r0) /\
          (!y x. y IN u /\ x IN group_carrier G
                 ==> f3(group_mul G y x) = f3 x)
          ==> hecke_convolution G u r0 f1 (hecke_convolution G u r0 f2 f3) =
              hecke_convolution G u r0 (hecke_convolution G u r0 f1 f2) f3`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `x:A` THEN ONCE_REWRITE_TAC[hecke_convolution] THEN
    BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> ?b. b IN u /\ (@z. z IN left_coset G y u) = group_mul G y b`
    (LABEL_TAC "rep") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      SUBGOAL_THEN
       `(@z. z IN IMAGE (group_mul G y) u) IN IMAGE (group_mul G (y:A)) u`
      MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN REWRITE_TAC[IN_IMAGE] THEN
        MAP_EVERY EXISTS_TAC [`y:A`; `group_id G:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_RID];
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> (@z. z IN left_coset G y u) IN group_carrier G`
    (LABEL_TAC "repG") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
     `ring_sum (r0:R ring)
        {left_coset (G:A group) y u | y | y IN group_carrier G}
       (\c. ring_mul r0 ((f1:A->R)(@y. y IN c))
             (ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
               (\d. ring_mul r0
                     ((f2:A->R)(group_mul G (group_inv G (@y. y IN c))
                                            (@y. y IN d)))
                     ((f3:A->R)
                      (group_mul G (group_inv G (@y. y IN d)) x)))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC HECKE_CONVOLUTION_LEFT_TRANSLATE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
     `ring_sum (r0:R ring)
        {left_coset (G:A group) y u | y | y IN group_carrier G}
       (\d. ring_mul r0
             (ring_sum r0 {left_coset G y u | y | y IN group_carrier G}
               (\c. ring_mul r0 ((f1:A->R)(@y. y IN c))
                     ((f2:A->R)(group_mul G (group_inv G (@y. y IN c))
                                            (@y. y IN d)))))
             ((f3:A->R)(group_mul G (group_inv G (@y. y IN d)) x)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN BETA_TAC THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[hecke_convolution] THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
     `(f1:A->R) IN hecke_functions G u r0 /\
      (f2:A->R) IN hecke_functions G u r0`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[hecke_functions; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:A. (f1:A->R) z IN ring_carrier r0 /\ (f2:A->R) z IN ring_carrier r0 /\
            (f3:A->R) z IN ring_carrier r0`
    (LABEL_TAC "car") THENL
     [GEN_TAC THEN ASM_CASES_TAC `(z:A) IN group_carrier G` THEN
      ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:A. y IN group_carrier G
            ==> left_coset G (@z. z IN left_coset G y u) u = left_coset G y u`
    (LABEL_TAC "repco") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[LEFT_COSET_EQ; GROUP_MUL; GROUP_RULE
       `group_mul (G:A group) (group_inv G (group_mul G y b)) y =
        group_inv G b`];
      ALL_TAC] THEN
  MATCH_MP_TAC fubini THEN
    EXISTS_TAC
     `{left_coset G y u | y |
       y IN group_carrier G /\ ~((f1:A->R) y = ring_0 r0)}` THEN
    EXISTS_TAC
     `IMAGE (\(c1,d1). left_coset G (@y. y IN c1) d1)
       ({left_coset G y u | y |
         y IN group_carrier G /\ ~((f1:A->R) y = ring_0 r0)} CROSS
        {left_coset G y u | y |
         y IN group_carrier G /\ ~((f2:A->R) y = ring_0 r0)})` THEN
    BETA_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MESON_TAC[];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_CROSS THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
                                 (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET] THEN
      EXISTS_TAC `group_mul G (@z. z IN left_coset G y1 u) (y2:A)` THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN X_GEN_TAC `z:A` THEN
      DISCH_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[] THEN ONCE_REWRITE_TAC[TAUT `~p ==> q <=> ~q ==> p`] THEN
      DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `z:A` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`c:A->bool`; `d:A->bool`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `y1:A` STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `y2:A` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[TAUT `~p ==> q <=> ~q ==> p`] THEN
      DISCH_TAC THEN REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY EXISTS_TAC
       [`left_coset G y1 u:A->bool`;
        `left_coset G (group_mul G (group_inv G (@z. z IN left_coset G y1 u))
                                   (@z. z IN left_coset G y2 u))
                     u:A->bool`] THEN
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      SUBGOAL_THEN
       `(@z. z IN left_coset G y1 u) IN group_carrier G /\
        (@z. z IN left_coset G y2 u) IN group_carrier (G:A group)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[LEFT_COSET_LEFT_COSET; GROUP_MUL; GROUP_INV;
                     GEN_ALL(GROUP_RULE
          `group_mul (G:A group) a (group_mul G (group_inv G a) b) = b`)];
        REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `y1:A` THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `group_mul G (group_inv G (@z. z IN left_coset G y1 u))
                                (@z. z IN left_coset G y2 u):A` THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]]);;

(* ------------------------------------------------------------------------- *)
(* Sums of indicators.                                                       *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_INDICATOR = prove
 (`!(r:A ring) (s:K->bool) P.
        FINITE s
        ==> ring_sum r s (\x. if P x then ring_1 r else ring_0 r) =
            ring_of_num r (CARD {x | x IN s /\ P x})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  ASM_SIMP_TAC[RING_SUM_CONST; FINITE_RESTRICT; RING_1; RING_MUL_RID;
               RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Systems of representatives of a ring modulo an ideal: they exist, with    *)
(* as many elements as the quotient ring when that is finite; in an          *)
(* integral domain systems modulo a (not zero) and b combine to a system     *)
(* modulo a b, so a system of m elements modulo p gives one of m^n elements  *)
(* modulo p^n.                                                               *)
(* ------------------------------------------------------------------------- *)

let RING_RESIDUE_SYSTEM_EXISTS = prove
 (`!(r:A ring) j.
        ring_ideal r j
        ==> ?c. c SUBSET ring_carrier r /\
                (!x. x IN ring_carrier r
                     ==> ?!b. b IN c /\ ring_sub r x b IN j) /\
                (FINITE(ring_carrier(quotient_ring r j))
                 ==> c HAS_SIZE CARD(ring_carrier(quotient_ring r j)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier r /\ y IN ring_carrier r
            ==> (ring_sub r x y IN j <=>
                 ring_coset r j x = ring_coset r j y)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_COSET_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:(A->bool)->A.
        !a. a IN ring_carrier r
            ==> rep(ring_coset r j a) IN ring_carrier r /\
                ring_coset r j (rep(ring_coset r j a)) = ring_coset r j a`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\t:A->bool. @b:A. b IN ring_carrier r /\ ring_coset r j b = t` THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\a:A. (rep:(A->bool)->A)(ring_coset r j a)) (ring_carrier r)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `(rep:(A->bool)->A)(ring_coset r j x)` THEN
      ASM_MESON_TAC[];
      ASM_SMT_TAC[]];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX] THEN
    SUBGOAL_THEN
     `IMAGE (\a:A. (rep:(A->bool)->A)(ring_coset r j a)) (ring_carrier r) =
      IMAGE rep (IMAGE (ring_coset r j) (ring_carrier r))`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[HAS_SIZE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[]]);;

let RING_RESIDUE_SYSTEM_MUL =
  let inj = prove
   (`!r (a:A) b c d y1 z1 y2 z2.
        integral_domain r /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\ b IN ring_carrier r /\
        c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r a (ring_sub r x y)) /\
        d SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN d /\ ring_divides r b (ring_sub r x y)) /\
        y1 IN c /\ z1 IN d /\ y2 IN c /\ z2 IN d /\
        ring_divides r (ring_mul r a b)
          (ring_sub r (ring_add r y1 (ring_mul r a z1))
                      (ring_add r y2 (ring_mul r a z2)))
        ==> y1 = y2 /\ z1 = z2`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uc")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ud")
       STRIP_ASSUME_TAC)))))))) THEN
    SUBGOAL_THEN
     `(y1:A) IN ring_carrier r /\ z1 IN ring_carrier r /\
      y2 IN ring_carrier r /\ z2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [ring_divides]) THEN
    SUBGOAL_THEN `y1:A = y2` SUBST_ALL_TAC THENL
     [USE_THEN "uc" (MP_TAC o SPEC `y1:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`y1:A`; `y2:A`] o CONJUNCT2 o
        GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0] THEN
      REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_SUB] THEN
      EXISTS_TAC `ring_sub r (ring_mul r b t) (ring_sub r z1 z2):A` THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN RING_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "ud" (MP_TAC o SPEC `z1:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`z1:A`; `z2:A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_SUB] THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `a:A`] THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN RING_TAC) in
  prove
 (`!r (a:A) b c d m n.
        integral_domain r /\
        a IN ring_carrier r /\ ~(a = ring_0 r) /\ b IN ring_carrier r /\
        c SUBSET ring_carrier r /\ c HAS_SIZE m /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r a (ring_sub r x y)) /\
        d SUBSET ring_carrier r /\ d HAS_SIZE n /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN d /\ ring_divides r b (ring_sub r x y))
        ==> ?e. e SUBSET ring_carrier r /\ e HAS_SIZE (m * n) /\
                (!x. x IN ring_carrier r
                     ==> ?!y. y IN e /\
                              ring_divides r (ring_mul r a b)
                                             (ring_sub r x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "uc") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ud")))))))))) THEN
  SUBGOAL_THEN
   `(!y:A. y IN c ==> y IN ring_carrier r) /\
    (!z:A. z IN d ==> z IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  EXISTS_TAC
   `IMAGE (\q:A#A. ring_add r (FST q) (ring_mul r a (SND q)))
          (c CROSS d)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                FST; SND] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_SIMP_TAC[HAS_SIZE_CROSS] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`y1:A`; `z1:A`; `y2:A`; `z2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y1:A) IN ring_carrier r /\ z1 IN ring_carrier r /\
      y2 IN ring_carrier r /\ z2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC inj THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `a:A`; `b:A`; `c:A->bool`; `d:A->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  CONJ_TAC THENL
   [USE_THEN "uc" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [ring_divides]) THEN
    USE_THEN "ud" (MP_TAC o SPEC `t:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [ring_divides]) THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier r /\ z IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_add r y (ring_mul r a z):A` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
      MAP_EVERY EXISTS_TAC [`y:A`; `z:A`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_divides] THEN
      ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL] THEN
      EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                FORALL_PAIR_THM; IN_CROSS; FST; SND] THEN
    X_GEN_TAC `y1:A` THEN DISCH_TAC THEN X_GEN_TAC `z1:A` THEN
    REPEAT DISCH_TAC THEN
    X_GEN_TAC `y2:A` THEN DISCH_TAC THEN X_GEN_TAC `z2:A` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `(y1:A) IN ring_carrier r /\ z1 IN ring_carrier r /\
      y2 IN ring_carrier r /\ z2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `a:A`; `b:A`; `c:A->bool`; `d:A->bool`;
      `y1:A`; `z1:A`; `y2:A`; `z2:A`] inj) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_add r y1 (ring_mul r a z1))
                   (ring_add r y2 (ring_mul r a z2)):A =
        ring_sub r (ring_sub r x (ring_add r y2 (ring_mul r a z2)))
                   (ring_sub r x (ring_add r y1 (ring_mul r a z1)))`
      SUBST1_TAC THENL
       [RING_TAC; MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REFL_TAC]]);;

let RING_RESIDUE_SYSTEM_POW = prove
 (`!r (p:A) c m n.
        integral_domain r /\ p IN ring_carrier r /\ ~(p = ring_0 r) /\
        c SUBSET ring_carrier r /\ c HAS_SIZE m /\
        (!x. x IN ring_carrier r
             ==> ?!y. y IN c /\ ring_divides r p (ring_sub r x y))
        ==> ?d. d SUBSET ring_carrier r /\ d HAS_SIZE (m EXP n) /\
                (!x. x IN ring_carrier r
                     ==> ?!y. y IN d /\
                              ring_divides r (ring_pow r p n)
                                             (ring_sub r x y))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `{ring_0 r:A}` THEN
    REWRITE_TAC[EXP; ring_pow; SING_SUBSET; RING_0; IN_SING] THEN
    REWRITE_TAC[HAS_SIZE; FINITE_SING; CARD_SING] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    EXISTS_TAC `ring_0 r:A` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_DIVIDES_ANY THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_SUB; RING_0];
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_pow r (p:A) (SUC n) = ring_mul r (ring_pow r p n) p /\
      m EXP (SUC n) = m EXP n * m`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_SIMP_TAC[RING_POW];
        REWRITE_TAC[EXP] THEN MATCH_ACCEPT_TAC MULT_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_RESIDUE_SYSTEM_MUL THEN
    MAP_EVERY EXISTS_TAC [`d:A->bool`; `c:A->bool`] THEN
    ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]]);;

let RING_RESIDUE_SYSTEM_POW_CARD = prove
 (`!r (p:A) n.
        integral_domain r /\ p IN ring_carrier r /\ ~(p = ring_0 r) /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
        ==> ?c. c SUBSET ring_carrier r /\
                c HAS_SIZE
                (CARD(ring_carrier(quotient_ring r (ideal_generated r {p})))
                 EXP n) /\
                (!x. x IN ring_carrier r
                     ==> ?!y. y IN c /\
                              ring_divides r (ring_pow r p n)
                                             (ring_sub r x y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {p:A}`]
    RING_RESIDUE_SYSTEM_EXISTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC RING_RESIDUE_SYSTEM_POW THEN
  EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units of a DVR with uniformizer p: the elements not divisible by p; a     *)
(* multiple of p does not change whether an element is a unit.               *)
(* ------------------------------------------------------------------------- *)

let DVR_UNIT_EQ_NOT_DIVIDES = prove
 (`!r (p:A) x.
        DVR r /\ ring_irreducible r p /\ x IN ring_carrier r
        ==> (ring_unit r x <=> ~(ring_divides r p x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit r (p:A)` MP_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_DIVISOR]; ASM_MESON_TAC[ring_irreducible]];
    ASM_MESON_TAC[DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE]]);;

let DVR_UNIT_ADD_DIVISIBLE = prove
 (`!r (p:A) a b.
        DVR r /\ ring_irreducible r p /\ a IN ring_carrier r /\
        ring_divides r p b
        ==> (ring_unit r (ring_add r a b) <=> ring_unit r a) /\
            (ring_unit r (ring_add r b a) <=> ring_unit r a) /\
            (ring_unit r (ring_sub r a b) <=> ring_unit r a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_DIVIDES_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add r b a:A = ring_add r a b` SUBST1_TAC THENL
   [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`] DVR_UNIT_EQ_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB] THEN
  REWRITE_TAC[TAUT `(~p <=> ~q) <=> (p <=> q)`] THEN
  REPEAT CONJ_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `a:A = ring_sub r (ring_add r a b) b` SUBST1_TAC THENL
     [LOCALGL2_RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `a:A = ring_sub r (ring_add r a b) b` SUBST1_TAC THENL
     [LOCALGL2_RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `a:A = ring_add r (ring_sub r a b) b` SUBST1_TAC THENL
     [LOCALGL2_RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Subgroups of GL_N(k) that are images under a ring homomorphism h:r->k of  *)
(* sets s of matrices of GL_N(r): double cosets, left cosets and left        *)
(* translates are computed with matrices over r (RING_MATRIX_MAP_DOUBLE_     *)
(* COSET and RING_MATRIX_MAP_LEFT_COSET_EQ of FLT/localgl2.ml are the case   *)
(* where s is all of GL_N(r)).                                               *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_SUBGROUP_DOUBLE_COSET = prove
 (`!r k (h:A->B) (s:A^N^N->bool) (g:A^N^N) z.
        ring_homomorphism(r,k) h /\ ring_matrix r g /\
        s SUBSET group_carrier(general_linear_group r)
        ==> (z IN group_setmul (general_linear_group k)
                 (right_coset (general_linear_group k)
                   (IMAGE (ring_matrix_map h) s) (ring_matrix_map h g))
                 (IMAGE (ring_matrix_map h) s) <=>
             ?a b. a IN s /\ b IN s /\
                   z = ring_matrix_map h
                        (ring_matrix_mul r (ring_matrix_mul r a g) b))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b:A^N^N.
      a IN s /\ b IN s
      ==> ring_matrix_map (h:A->B)
           (ring_matrix_mul r (ring_matrix_mul r a g) b) =
          group_mul (general_linear_group k)
           (group_mul (general_linear_group k) (ring_matrix_map h a)
                      (ring_matrix_map h g))
           (ring_matrix_map h b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix r (a:A^N^N) /\ ring_matrix r (b:A^N^N)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL;
                 RING_MATRIX_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[IN_DOUBLE_COSET; IN_IMAGE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:B^N^N` (X_CHOOSE_THEN `b:B^N^N`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a':A^N^N` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b':A^N^N` STRIP_ASSUME_TAC)
        ASSUME_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`a':A^N^N`; `b':A^N^N`] THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A^N^N` (X_CHOOSE_THEN `b:A^N^N`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`ring_matrix_map (h:A->B) (a:A^N^N)`;
                          `ring_matrix_map (h:A->B) (b:A^N^N)`] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]]);;

let RING_MATRIX_MAP_SUBGROUP_LEFT_COSET_EQ = prove
 (`!r k (h:A->B) (s:A^N^N->bool) (x:A^N^N) (y:A^N^N).
        ring_monomorphism(r,k) h /\
        s SUBSET group_carrier(general_linear_group r) /\
        IMAGE (ring_matrix_map h) s subgroup_of general_linear_group k /\
        ring_matrix r x /\ ring_matrix r y /\
        ring_matrix_map h x IN group_carrier(general_linear_group k) /\
        ring_matrix_map h y IN group_carrier(general_linear_group k)
        ==> (left_coset (general_linear_group k) (ring_matrix_map h x)
              (IMAGE (ring_matrix_map h) s) =
             left_coset (general_linear_group k) (ring_matrix_map h y)
              (IMAGE (ring_matrix_map h) s) <=>
             ?m. m IN s /\ y = ring_matrix_mul r x m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ_EXISTS] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE; GENERAL_LINEAR_GROUP] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A^N^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m:A^N^N` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix r (m:A^N^N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC;
    ASM_MESON_TAC[SUBSET; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:A^N^N`;
                   `ring_matrix_mul r (x:A^N^N) (m:A^N^N)`]
           RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL;
                 ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL];
    ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL]]);;

let RING_MATRIX_MAP_LEFT_TRANSLATE = prove
 (`!r k (h:A->B) (P:A^N^N->bool) (a:A^N^N) (x:B^N^N).
        ring_homomorphism(r,k) h /\ ring_matrix r a /\
        ring_matrix_map h a IN group_carrier(general_linear_group k) /\
        x IN group_carrier(general_linear_group k) /\
        (!z. P z
             ==> ring_matrix r z /\
                 ring_matrix_map h z IN
                 group_carrier(general_linear_group k))
        ==> ((?z. P z /\
                  group_mul (general_linear_group k)
                   (group_inv (general_linear_group k) (ring_matrix_map h a))
                   x = ring_matrix_map h z) <=>
             (?z. P z /\ x = ring_matrix_map h (ring_matrix_mul r a z)))`,
  REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `z:A^N^N` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(P:A^N^N->bool) z` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:A^N^N`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^N^N)group`;
    `ring_matrix_map (h:A->B) (a:A^N^N)`; `x:B^N^N`;
    `ring_matrix_map (h:A->B) (z:A^N^N)`]
   (GROUP_RULE
     `!G a x z:A.
          a IN group_carrier G /\ x IN group_carrier G /\
          z IN group_carrier G
          ==> (group_mul G (group_inv G a) x = z <=>
               x = group_mul G a z)`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[ISPECL [`r:A ring`; `k:B ring`] RING_MATRIX_MAP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Matrices over a DVR r with uniformizer p. The matrices of GL2(r) with     *)
(* lower left entry in (p) (the integral Iwahori group) are those with unit  *)
(* diagonal entries and y21 divisible by p. For t in r the "cell" of t is    *)
(* the set of matrices y over r with y21 divisible by p, y22 a unit and      *)
(* determinant t times a unit: the cell of 1 is the Iwahori group, the       *)
(* product of the cells of s and t lies in the cell of s t, the cell of t    *)
(* is the double coset of diag(t,1), [s, b; 0, 1] times the cell of t        *)
(* consists of the y in the cell of s t with y12 = b y22 modulo s, and the   *)
(* matrices in the cell of a multiple of p have a unit trace.                *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_INTEGRAL = prove
 (`!r (p:A) (y:A^2^2).
        DVR r /\ ring_irreducible r p
        ==> (y IN group_carrier(general_linear_group r) /\
             y$2$1 IN ideal_generated r {ring_pow r p 1} <=>
             ring_matrix r y /\ ring_unit r (y$1$1) /\
             ring_divides r p (y$2$1) /\ ring_unit r (y$2$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ] THEN
  SPEC_TAC(`y:A^2^2`,`y:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_mul r a d:A`; `ring_mul r b c:A`]
    DVR_UNIT_ADD_DIVISIBLE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_LMUL; RING_UNIT_MUL_EQ] THEN
  SIMP_TAC[]);;

let GL2_IWAHORI_INTEGRAL_CELL_1 = prove
 (`!r (p:A) (y:A^2^2).
        DVR r /\ ring_irreducible r p
        ==> (y IN group_carrier(general_linear_group r) /\
             y$2$1 IN ideal_generated r {ring_pow r p 1} <=>
             ring_matrix r y /\ ring_divides r p (y$2$1) /\
             ring_unit r (y$2$2) /\
             ?u. ring_unit r u /\
                 ring_matrix_det r y = ring_mul r (ring_1 r) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN
   `(?u:A. ring_unit r u /\
           ring_matrix_det r (y:A^2^2) = ring_mul r (ring_1 r) u) <=>
    ring_unit r (ring_matrix_det r y)`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `u:A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_UNIT_IN_CARRIER];
      DISCH_TAC THEN EXISTS_TAC `ring_matrix_det r (y:A^2^2)` THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MATRIX_DET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `y:A^2^2`] GL2_IWAHORI_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  CONV_TAC TAUT);;

let GL2_IWAHORI_INTEGRAL_CELL_REP = prove
 (`!r (p:A) t b.
        p IN ring_carrier r /\ t IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_matrix r (ring_mat2 t b (ring_0 r) (ring_1 r)) /\
            ring_divides r p
              ((ring_mat2 t b (ring_0 r) (ring_1 r):A^2^2)$2$1) /\
            ring_unit r ((ring_mat2 t b (ring_0 r) (ring_1 r):A^2^2)$2$2) /\
            ?u. ring_unit r u /\
                ring_matrix_det r (ring_mat2 t b (ring_0 r) (ring_1 r)) =
                ring_mul r t u`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT; RING_0; RING_1;
                  RING_UNIT_1; RING_DIVIDES_0] THEN
  EXISTS_TAC `ring_1 r:A` THEN
  ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_DET_MAT2; RING_0; RING_1;
               RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL]);;

let GL2_IWAHORI_INTEGRAL_CELL_MUL = prove
 (`!r (p:A) s t (y:A^2^2) (z:A^2^2).
        DVR r /\ ring_irreducible r p /\
        s IN ring_carrier r /\ t IN ring_carrier r /\
        ring_matrix r y /\ ring_divides r p (y$2$1) /\
        ring_unit r (y$2$2) /\
        (?u. ring_unit r u /\ ring_matrix_det r y = ring_mul r s u) /\
        ring_matrix r z /\ ring_divides r p (z$2$1) /\
        ring_unit r (z$2$2) /\
        (?u. ring_unit r u /\ ring_matrix_det r z = ring_mul r t u)
        ==> ring_matrix r (ring_matrix_mul r y z) /\
            ring_divides r p ((ring_matrix_mul r y z)$2$1) /\
            ring_unit r ((ring_matrix_mul r y z)$2$2) /\
            (?u. ring_unit r u /\
                 ring_matrix_det r (ring_matrix_mul r y z) =
                 ring_mul r (ring_mul r s t) u)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[RING_MATRIX_MUL] THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  MP_TAC(ISPECL [`r:A ring`; `z:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (v:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_DET_MUL] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`r:A ring`; `p:A`;
                   `ring_mul r ((y:A^2^2)$2$2) ((z:A^2^2)$2$2)`;
                   `ring_mul r ((y:A^2^2)$2$1) ((z:A^2^2)$1$2)`]
      DVR_UNIT_ADD_DIVISIBLE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_RMUL; RING_UNIT_MUL] THEN
    SIMP_TAC[];
    EXISTS_TAC `ring_mul r u v:A` THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    LOCALGL2_RING_TAC]);;

let GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE = prove
 (`!r (p:A) s t b (y:A^2^2).
        DVR r /\ ring_irreducible r p /\
        s IN ring_carrier r /\ t IN ring_carrier r /\ b IN ring_carrier r
        ==> ((?z. (ring_matrix r z /\ ring_divides r p (z$2$1) /\
                   ring_unit r (z$2$2) /\
                   ?u. ring_unit r u /\
                       ring_matrix_det r z = ring_mul r t u) /\
                  y = ring_matrix_mul r
                        (ring_mat2 s b (ring_0 r) (ring_1 r)) z) <=>
             (ring_matrix r y /\ ring_divides r p (y$2$1) /\
              ring_unit r (y$2$2) /\
              ?u. ring_unit r u /\
                  ring_matrix_det r y = ring_mul r (ring_mul r s t) u) /\
             ring_divides r s
               (ring_sub r (y$1$2) (ring_mul r b (y$2$2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2; RING_MATRIX_MAT2;
                RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`z11:A`; `z12:A`; `z21:A`; `z22:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
    LOCALGL2_MAT2_MUL_CARRIER_TAC THEN
    REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_LID; RING_ADD_LZERO; RING_ADD;
                 RING_MUL; RING_MATRIX_DET_MAT2] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC;
      REWRITE_TAC[ring_divides] THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL] THEN
      EXISTS_TAC `z12:A` THEN ASM_REWRITE_TAC[] THEN LOCALGL2_RING_TAC];
    ALL_TAC] THEN
  SPEC_TAC(`y:A^2^2`,`y:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b':A`; `c:A`; `d:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC))))
   MP_TAC) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
  THEN
  UNDISCH_TAC `ring_unit r (d:A)` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_mul r (ring_add r (ring_mul r t u) (ring_mul r f c)) d':A IN
    ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_ADD]; ALL_TAC] THEN
  EXISTS_TAC
   `ring_mat2 (ring_mul r (ring_add r (ring_mul r t u) (ring_mul r f c)) d')
              f c d:A^2^2` THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN RING_TAC;
    LOCALGL2_MAT2_MUL_CARRIER_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN RING_TAC]);;

let GL2_IWAHORI_INTEGRAL_CELL_DIAG = prove
 (`!r (p:A) t (y:A^2^2).
        DVR r /\ ring_irreducible r p /\ t IN ring_carrier r
        ==> ((?i j. (i IN group_carrier(general_linear_group r) /\
                     i$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                    (j IN group_carrier(general_linear_group r) /\
                     j$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                    y = ring_matrix_mul r
                         (ring_matrix_mul r i
                           (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r)))
                         j) <=>
             ring_matrix r y /\ ring_divides r p (y$2$1) /\
             ring_unit r (y$2$2) /\
             ?u. ring_unit r u /\ ring_matrix_det r y = ring_mul r t u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:A^2^2`; `j:A^2^2`] THEN
    ASM_SIMP_TAC[GL2_IWAHORI_INTEGRAL_CELL_1] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A`; `ring_1 r:A`; `t:A`; `i:A^2^2`;
      `ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`]
      GL2_IWAHORI_INTEGRAL_CELL_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1; RING_MATRIX_MAT2; RING_MAT2_COMPONENT; RING_0;
                      RING_UNIT_1; RING_DIVIDES_0] THEN
      EXISTS_TAC `ring_1 r:A` THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_DET_MAT2; RING_0; RING_1] THEN
      LOCALGL2_RING_TAC;
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A`; `ring_mul r (ring_1 r) t:A`; `ring_1 r:A`;
      `ring_matrix_mul r (i:A^2^2)
         (ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r))`;
      `j:A^2^2`] GL2_IWAHORI_INTEGRAL_CELL_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_1; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_1; RING_MUL];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `b0:A = ring_mul r ((y:A^2^2)$1$2) d'` THEN
  SUBGOAL_THEN `(b0:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `t:A`; `ring_1 r:A`; `b0:A`; `y:A^2^2`]
    GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RID] THEN
    SUBGOAL_THEN
     `ring_sub r ((y:A^2^2)$1$2) (ring_mul r b0 (y$2$2)) = ring_0 r`
    SUBST1_TAC THENL
     [EXPAND_TAC "b0" THEN
      FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN RING_TAC;
      ASM_REWRITE_TAC[RING_DIVIDES_0]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (ring_1 r) b0 (ring_0 r) (ring_1 r):A^2^2`; `z:A^2^2`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GL2_IWAHORI_INTEGRAL; RING_MATRIX_MAT2; RING_MAT2_COMPONENT;
                 RING_0; RING_1; RING_UNIT_1; RING_DIVIDES_0];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GL2_IWAHORI_INTEGRAL_CELL_1]; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  LOCALGL2_MAT2_MUL_CARRIER_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

let GL2_IWAHORI_INTEGRAL_CELL_TRACE = prove
 (`!r (p:A) t (y:A^2^2).
        DVR r /\ ring_irreducible r p /\ t IN ring_carrier r /\
        ring_matrix r y /\ ring_divides r p (y$2$1) /\
        ring_unit r (y$2$2) /\
        (?u. ring_unit r u /\
             ring_matrix_det r y = ring_mul r (ring_mul r p t) u)
        ==> ring_unit r (ring_matrix_trace r y)`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_TRACE_MAT2] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_divides r (p:A) a` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_divides r (p:A) c` THEN REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2) THEN
    UNDISCH_TAC `ring_unit r (d:A)` THEN
    GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_mul r (ring_add r (ring_mul r t u) (ring_mul r b e)) d':A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD] THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `d:A`; `a:A`] DVR_UNIT_ADD_DIVISIBLE) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Weyl element over any commutative ring: left multiplication by        *)
(* [b, 1; 1, 0] (the Weyl element after the unipotent [1, b; 0, 1]) maps     *)
(* GL2(r) to itself and turns the entry z21 into y11 - b y21; and over a     *)
(* DVR the double coset of the Weyl element for the integral Iwahori group   *)
(* is the set of matrices of GL2(r) whose lower left entry is a unit.        *)
(* ------------------------------------------------------------------------- *)

let GL2_WEYL_UNIPOTENT_TRANSLATE = prove
 (`!r (b:A) (P:A->bool) (y:A^2^2).
        b IN ring_carrier r
        ==> ((?z. z IN group_carrier(general_linear_group r) /\
                  P(z$2$1) /\
                  y = ring_matrix_mul r
                       (ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r)) z) <=>
             y IN group_carrier(general_linear_group r) /\
             P(ring_sub r (y$1$1) (ring_mul r b (y$2$1))))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2;
                IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    MAP_EVERY X_GEN_TAC [`z11:A`; `z12:A`; `z21:A`; `z22:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    LOCALGL2_MAT2_MUL_CARRIER_TAC THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_0; RING_1] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_sub r
         (ring_mul r (ring_add r (ring_mul r b z11)
                                 (ring_mul r (ring_1 r) z21))
                     (ring_add r (ring_mul r (ring_1 r) z12)
                                 (ring_mul r (ring_0 r) z22)))
         (ring_mul r (ring_add r (ring_mul r b z12)
                                 (ring_mul r (ring_1 r) z22))
                     (ring_add r (ring_mul r (ring_1 r) z11)
                                 (ring_mul r (ring_0 r) z21))):A =
        ring_neg r (ring_sub r (ring_mul r z11 z22) (ring_mul r z12 z21))`
      SUBST1_TAC THENL
       [LOCALGL2_RING_TAC; ASM_SIMP_TAC[RING_UNIT_NEG]];
      SUBGOAL_THEN
       `ring_sub r
         (ring_add r (ring_mul r b z11) (ring_mul r (ring_1 r) z21))
         (ring_mul r b (ring_add r (ring_mul r (ring_1 r) z11)
                                   (ring_mul r (ring_0 r) z21))):A = z21`
      SUBST1_TAC THENL [LOCALGL2_RING_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SPEC_TAC(`y:A^2^2`,`y:A^2^2`) THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`y11:A`; `y12:A`; `y21:A`; `y22:A`] THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_mat2 y21 y22 (ring_sub r y11 (ring_mul r b y21))
              (ring_sub r y12 (ring_mul r b y22)):A^2^2` THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r (ring_mul r y21 (ring_sub r y12 (ring_mul r b y22)))
                 (ring_mul r y22 (ring_sub r y11 (ring_mul r b y21))):A =
      ring_neg r (ring_sub r (ring_mul r y11 y22) (ring_mul r y12 y21))`
    SUBST1_TAC THENL
     [LOCALGL2_RING_TAC; ASM_SIMP_TAC[RING_UNIT_NEG]];
    LOCALGL2_MAT2_MUL_CARRIER_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC]);;

let GL2_IWAHORI_INTEGRAL_WEYL = prove
 (`!r (p:A) (y:A^2^2).
        DVR r /\ ring_irreducible r p
        ==> ((?i j. (i IN group_carrier(general_linear_group r) /\
                     i$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                    (j IN group_carrier(general_linear_group r) /\
                     j$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                    y = ring_matrix_mul r
                         (ring_matrix_mul r i
                           (ring_mat2 (ring_0 r) (ring_1 r)
                                      (ring_1 r) (ring_0 r)))
                         j) <=>
             y IN group_carrier(general_linear_group r) /\
             ring_unit r (y$2$1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:A^2^2`; `j:A^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th ->
        ASSUME_TAC(CONJUNCT1 th) THEN MP_TAC th)
      (CONJUNCTS_THEN2 (fun th ->
        ASSUME_TAC(CONJUNCT1 th) THEN MP_TAC th) SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GL2_IWAHORI_INTEGRAL] THEN STRIP_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `i:A^2^2`;
        `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`]
        GENERAL_LINEAR_GROUP_RING_MATRIX_MUL) THEN
      ASM_REWRITE_TAC[GL2_SWAP_INVOLUTIONS] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`r:A ring`;
        `ring_matrix_mul r (i:A^2^2)
          (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r))`;
        `j:A^2^2`] GENERAL_LINEAR_GROUP_RING_MATRIX_MUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `i:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_MUL; RING_MATRIX_MAT2;
                 RING_MAT2_COMPONENT; RING_0; RING_1] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_ADD_LZERO;
                 RING_ADD_RZERO] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`;
                   `ring_mul r ((i:A^2^2)$2$2) ((j:A^2^2)$1$1)`;
                   `ring_mul r ((i:A^2^2)$2$1) ((j:A^2^2)$2$1)`]
      DVR_UNIT_ADD_DIVISIBLE) THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_RMUL; RING_UNIT_MUL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    ASSUME_TAC th THEN MP_TAC th)) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; STRIP_TAC] THEN
  ABBREV_TAC `b0:A = ring_mul r ((y:A^2^2)$1$1) v'` THEN
  SUBGOAL_THEN `(b0:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `b0:A`;
    `\x:A. x IN ideal_generated r {ring_pow r (p:A) 1}`; `y:A^2^2`]
    GL2_WEYL_UNIPOTENT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r ((y:A^2^2)$1$1) (ring_mul r b0 (y$2$1)) = ring_0 r`
  SUBST1_TAC THENL
   [EXPAND_TAC "b0" THEN
    FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN RING_TAC;
    ALL_TAC] THEN
  SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))
  THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mat2 (ring_1 r) b0 (ring_0 r) (ring_1 r):A^2^2`; `z:A^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GL2_IWAHORI_INTEGRAL; RING_MATRIX_MAT2; RING_MAT2_COMPONENT;
                 RING_0; RING_1; RING_UNIT_1; RING_DIVIDES_0];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  LOCALGL2_MAT2_MUL_CARRIER_TAC THEN REWRITE_TAC[RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Iwahori subgroup I = local_congruence_subgroup_0 r h p 1 of GL2(k):   *)
(* standard elements of GL2(k) as images of matrices over r, and double      *)
(* cosets and left cosets of I computed over r.                              *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_SETUP_TAC =
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IRREDUCIBLE_IN_CARRIER);;

let GL2_IWAHORI_MATRIX_MAP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        ring_homomorphism(r,k) h /\ p IN ring_carrier r
        ==> (!n. ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                           (ring_1 k) =
                 ring_matrix_map h
                  (ring_mat2 (ring_pow r p n) (ring_0 r) (ring_0 r)
                             (ring_1 r))) /\
            (!n b. ring_mat2 (ring_pow k (h p) n) (h b) (ring_0 k)
                             (ring_1 k) =
                   ring_matrix_map h
                    (ring_mat2 (ring_pow r p n) b (ring_0 r) (ring_1 r))) /\
            ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) =
            ring_matrix_map h
             (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)) /\
            (!b. ring_mat2 (h b) (ring_1 k) (ring_1 k) (ring_0 k) =
                 ring_matrix_map h
                  (ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r))) /\
            ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k) =
            ring_matrix_map h
             (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r)) /\
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p) =
            ring_matrix_map h (ring_mat2 p (ring_0 r) (ring_0 r) p) /\
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k) =
            ring_matrix_map h
             (ring_mat2 p (ring_0 r) (ring_0 r) (ring_1 r)) /\
            ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) =
            ring_matrix_map h
             (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:A` o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN SIMP_TAC[]);;

let GL2_IWAHORI_MATRIX_MAP_TAC =
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_MATRIX_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]);;

let GL2_IWAHORI_DIAG_CLAUSES = prove
 (`!(k:B ring) a.
        a IN ring_carrier k
        ==> ring_mat2 (ring_pow k a 0) (ring_0 k) (ring_0 k) (ring_1 k) =
            group_id(general_linear_group k) /\
            ring_mat2 (ring_pow k a 1) (ring_0 k) (ring_0 k) (ring_1 k) =
            ring_mat2 a (ring_0 k) (ring_0 k) (ring_1 k)`,
  SIMP_TAC[RING_POW_1] THEN
  REWRITE_TAC[ring_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1_MAT2]);;

let GL2_IWAHORI_ELEMENTS = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> local_congruence_subgroup_0 r h p 1 subgroup_of
            general_linear_group k /\
            (!n. ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                           (ring_1 k) IN
                 group_carrier(general_linear_group k)) /\
            (!n b. b IN ring_carrier r
                   ==> ring_mat2 (ring_pow k (h p) n) (h b) (ring_0 k)
                                 (ring_1 k) IN
                       group_carrier(general_linear_group k)) /\
            ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k) IN
            group_carrier(general_linear_group k) /\
            (!b. b IN ring_carrier r
                 ==> ring_mat2 (h b) (ring_1 k) (ring_1 k) (ring_0 k) IN
                     group_carrier(general_linear_group k)) /\
            ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k) IN
            group_carrier(general_linear_group k) /\
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p) IN
            group_carrier(general_linear_group k) /\
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k) IN
            group_carrier(general_linear_group k) /\
            ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p) IN
            group_carrier(general_linear_group k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k /\ ring_unit k (h p)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; ring_irreducible];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_POW; RING_MUL; RING_MUL_RID;
               RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_SUB_RZERO; RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1;
               RING_UNIT_POW; RING_UNIT_MUL]);;

let GL2_IWAHORI_SUBGROUP = prove
 (`!(r:A ring) (h:A->B) (p:A) (g:B^2^2).
        DVR r /\ ring_irreducible r p
        ==> (g IN local_congruence_subgroup_0 r h p 1 <=>
             ?y. (ring_matrix r y /\ ring_unit r (y$1$1) /\
                  ring_divides r p (y$2$1) /\ ring_unit r (y$2$2)) /\
                 g = ring_matrix_map h y)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[local_congruence_subgroup_0; IN_IMAGE; IN_ELIM_THM] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `y:A^2^2` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `y:A^2^2`] GL2_IWAHORI_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJ_ACI]);;

let GL2_IWAHORI_DOUBLE_COSET_MAP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (y:A^2^2) (g:B^2^2).
        ring_homomorphism(r,k) h /\ ring_matrix r y
        ==> (g IN group_setmul (general_linear_group k)
                   (right_coset (general_linear_group k)
                     (local_congruence_subgroup_0 r h p 1)
                     (ring_matrix_map h y))
                   (local_congruence_subgroup_0 r h p 1) <=>
             ?i j. (i IN group_carrier(general_linear_group r) /\
                    i$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                   (j IN group_carrier(general_linear_group r) /\
                    j$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                   g = ring_matrix_map h
                        (ring_matrix_mul r (ring_matrix_mul r i y) j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[local_congruence_subgroup_0] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`;
    `{z:A^2^2 | z IN group_carrier(general_linear_group r) /\
                z$2$1 IN ideal_generated r {ring_pow r p 1}}`;
    `y:A^2^2`; `g:B^2^2`] RING_MATRIX_MAP_SUBGROUP_DOUBLE_COSET) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM]);;

let GL2_IWAHORI_LEFT_COSET_MAP = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (x:A^2^2) (y:A^2^2).
        ring_monomorphism(r,k) h /\ ring_matrix r x /\ ring_matrix r y /\
        ring_matrix_map h x IN group_carrier(general_linear_group k) /\
        ring_matrix_map h y IN group_carrier(general_linear_group k)
        ==> (left_coset (general_linear_group k) (ring_matrix_map h x)
              (local_congruence_subgroup_0 r h p 1) =
             left_coset (general_linear_group k) (ring_matrix_map h y)
              (local_congruence_subgroup_0 r h p 1) <=>
             ?m. (m IN group_carrier(general_linear_group r) /\
                  m$2$1 IN ideal_generated r {ring_pow r p 1}) /\
                 y = ring_matrix_mul r x m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `1`]
    LOCAL_CONGRUENCE_SUBGROUP_0) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[local_congruence_subgroup_0] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`;
    `{z:A^2^2 | z IN group_carrier(general_linear_group r) /\
                z$2$1 IN ideal_generated r {ring_pow r p 1}}`;
    `x:A^2^2`; `y:A^2^2`] RING_MATRIX_MAP_SUBGROUP_LEFT_COSET_EQ) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[SUBSET; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The double cosets I t(n) I, t(n) = diag(p^n,1): their elements (I2) and   *)
(* their products.                                                           *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_DOUBLE_COSET_DIAG = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) n (g:B^2^2).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> (g IN group_setmul (general_linear_group k)
                   (right_coset (general_linear_group k)
                     (local_congruence_subgroup_0 r h p 1)
                     (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                                (ring_1 k)))
                   (local_congruence_subgroup_0 r h p 1) <=>
             ?y. (ring_matrix r y /\ ring_divides r p (y$2$1) /\
                  ring_unit r (y$2$2) /\
                  ?u. ring_unit r u /\
                      ring_matrix_det r y =
                      ring_mul r (ring_pow r p n) u) /\
                 g = ring_matrix_map h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  GL2_IWAHORI_MATRIX_MAP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
    `ring_mat2 (ring_pow r (p:A) n) (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`;
    `g:B^2^2`] GL2_IWAHORI_DOUBLE_COSET_MAP) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_POW; RING_0; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_pow r (p:A) n`]
    GL2_IWAHORI_INTEGRAL_CELL_DIAG) THEN
  ASM_SIMP_TAC[RING_POW] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN SMT_TAC[]);;

let GL2_IWAHORI_CELL_IN_GL = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) n (y:A^2^2).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        ring_matrix r y /\ ring_divides r p (y$2$1) /\
        ring_unit r (y$2$2) /\
        (?u. ring_unit r u /\
             ring_matrix_det r y = ring_mul r (ring_pow r p n) u)
        ==> ring_matrix_map h y IN group_carrier(general_linear_group k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`;
    `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
    `ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
               (ring_1 k):B^2^2`] DOUBLE_COSET_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_DIAG] THEN
  EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[]);;

let GL2_IWAHORI_DOUBLE_COSET_DIAG_REGULAR = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) n (g:B^2^2).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        1 <= n /\
        g IN group_setmul (general_linear_group k)
              (right_coset (general_linear_group k)
                (local_congruence_subgroup_0 r h p 1)
                (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                           (ring_1 k)))
              (local_congruence_subgroup_0 r h p 1)
        ==> (?c. c IN ring_carrier r /\ g$2$1 = h(ring_mul r p c)) /\
            (?v. ring_unit r v /\ ring_matrix_trace k g = h v) /\
            (?u. ring_unit r u /\
                 ring_matrix_det k g =
                 ring_mul k (ring_pow k (h p) n) (h u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `n:num`;
                 `g:B^2^2`] GL2_IWAHORI_DOUBLE_COSET_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `ring_divides r (p:A) ((y:A^2^2)$2$1)` THEN
    GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2 o
      CONJUNCT2) THEN
    EXISTS_TAC `e:A` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `ring_matrix_trace r (y:A^2^2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GL2_IWAHORI_INTEGRAL_CELL_TRACE THEN
      MAP_EVERY EXISTS_TAC [`p:A`; `ring_pow r (p:A) (n - 1)`] THEN
      ASM_SIMP_TAC[RING_POW] THEN EXISTS_TAC `u:A` THEN
      ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `n = SUC(n - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
      THENL [ASM_ARITH_TAC; REWRITE_TAC[ring_pow]];
      MATCH_MP_TAC RING_MATRIX_TRACE_MAP THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `y:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW]]);;

let GL2_IWAHORI_DOUBLE_COSET_DIAG_MUL = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) m n.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> group_setmul (general_linear_group k)
             (group_setmul (general_linear_group k)
               (right_coset (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1)
                 (ring_mat2 (ring_pow k (h p) m) (ring_0 k) (ring_0 k)
                            (ring_1 k)))
               (local_congruence_subgroup_0 r h p 1))
             (group_setmul (general_linear_group k)
               (right_coset (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1)
                 (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                            (ring_1 k)))
               (local_congruence_subgroup_0 r h p 1)) =
            group_setmul (general_linear_group k)
              (right_coset (general_linear_group k)
                (local_congruence_subgroup_0 r h p 1)
                (ring_mat2 (ring_pow k (h p) (m + n)) (ring_0 k) (ring_0 k)
                           (ring_1 k)))
              (local_congruence_subgroup_0 r h p 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `g:B^2^2` THEN
  GEN_REWRITE_TAC LAND_CONV [IN_GROUP_SETMUL] THEN
  ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_DIAG] THEN
  ASM_SIMP_TAC[RING_POW_ADD] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` (X_CHOOSE_THEN `z:B^2^2`
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `y1:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `y2:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
         SUBST1_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_matrix_mul r (y1:A^2^2) (y2:A^2^2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC GL2_IWAHORI_INTEGRAL_CELL_MUL THEN
      ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
    (CONJUNCTS_THEN2 (fun th ->
        ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))
      SUBST1_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `b0:A = ring_mul r ((y:A^2^2)$1$2) d'` THEN
  SUBGOAL_THEN `(b0:A) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_pow r (p:A) m`;
                 `ring_pow r (p:A) n`; `b0:A`; `y:A^2^2`]
    GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub r ((y:A^2^2)$1$2) (ring_mul r b0 (y$2$2)) = ring_0 r`
    SUBST1_TAC THENL
     [EXPAND_TAC "b0" THEN
      FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN RING_TAC;
      ASM_SIMP_TAC[RING_DIVIDES_0; RING_POW]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_map (h:A->B)
      (ring_mat2 (ring_pow r p m) b0 (ring_0 r) (ring_1 r))`;
    `ring_matrix_map (h:A->B) (z:A^2^2)`] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC
     `ring_mat2 (ring_pow r (p:A) m) b0 (ring_0 r) (ring_1 r):A^2^2` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GL2_IWAHORI_INTEGRAL_CELL_REP THEN
    ASM_SIMP_TAC[RING_POW];
    EXISTS_TAC `z:A^2^2` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_POW; RING_0; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The left cosets of I in I t(n) I (I1): the matrices [p^n, b; 0, 1], b in  *)
(* a set of representatives of r modulo p^n, form a coset system; there are  *)
(* q^n left cosets when the residue field has q elements.                    *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_DIAG_HECKE_COSET_SYSTEM =
  let ida = RING_RULE
   `!r a b d d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r
        ==> ring_sub r a (ring_mul r b d) =
            ring_mul r (ring_sub r (ring_mul r a d') b) d` in
  prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) n (c:A->bool).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!b. b IN c /\
                      ring_divides r (ring_pow r p n) (ring_sub r x b))
        ==> hecke_coset_system (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1)
              (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                         (ring_1 k))
              c
              (\b. ring_mat2 (ring_pow k (h p) n) (h b) (ring_0 k)
                             (ring_1 k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "uc"))))) THEN
  GL2_IWAHORI_SETUP_TAC THEN
  SUBGOAL_THEN `!b:A. b IN c ==> b IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r
          ==> ring_matrix r
               (ring_mat2 (ring_pow r p n) b (ring_0 r) (ring_1 r):A^2^2) /\
              ring_matrix_map (h:A->B)
               (ring_mat2 (ring_pow r p n) b (ring_0 r) (ring_1 r)) IN
              group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_pow r (p:A) n`; `b:A`]
      GL2_IWAHORI_INTEGRAL_CELL_REP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN MP_TAC th) THEN
    DISCH_TAC THEN MATCH_MP_TAC GL2_IWAHORI_CELL_IN_GL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`; `n:num`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_coset_system] THEN
  ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_DIAG] THEN
  GL2_IWAHORI_MATRIX_MAP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    EXISTS_TAC
     `ring_mat2 (ring_pow r (p:A) n) b (ring_0 r) (ring_1 r):A^2^2` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GL2_IWAHORI_INTEGRAL_CELL_REP THEN
    ASM_SIMP_TAC[RING_POW];
    X_GEN_TAC `x:B^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
      (CONJUNCTS_THEN2 (fun th ->
          ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th) THEN
          MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))
        SUBST1_TAC)) THEN
    GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "uc" (MP_TAC o SPEC `ring_mul r ((y:A^2^2)$1$2) d'`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
      `ring_mat2 (ring_pow r (p:A) n) b (ring_0 r) (ring_1 r):A^2^2`;
      `y:A^2^2`] GL2_IWAHORI_LEFT_COSET_MAP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC GL2_IWAHORI_CELL_IN_GL THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`; `n:num`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_pow r (p:A) n`; `ring_1 r:A`;
                   `b:A`; `y:A^2^2`]
      GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GL2_IWAHORI_INTEGRAL_CELL_1] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_POW] THEN
    MP_TAC(ISPECL [`r:A ring`; `(y:A^2^2)$1$2`; `b:A`; `(y:A^2^2)$2$2`;
                   `d':A`] ida) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b1:A) IN ring_carrier r /\ b2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
      `ring_mat2 (ring_pow r (p:A) n) b1 (ring_0 r) (ring_1 r):A^2^2`;
      `ring_mat2 (ring_pow r (p:A) n) b2 (ring_0 r) (ring_1 r):A^2^2`]
      GL2_IWAHORI_LEFT_COSET_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `p:A`; `ring_pow r (p:A) n`; `ring_1 r:A`; `b1:A`;
      `ring_mat2 (ring_pow r (p:A) n) b2 (ring_0 r) (ring_1 r):A^2^2`]
      GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_1]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GL2_IWAHORI_INTEGRAL_CELL_1] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN STRIP_TAC THEN
    USE_THEN "uc" (MP_TAC o SPEC `b2:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`b1:A`; `b2:A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0; RING_POW]]);;

let GL2_IWAHORI_HECKE_INDICATOR_DIAG = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) n.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
        ==> hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                         (ring_1 k)) IN
            hecke_functions (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`; `n:num`]
    RING_RESIDUE_SYSTEM_POW_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`;
    `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
    `r0:R ring`;
    `ring_mat2 (ring_pow k ((h:A->B) p) n) (ring_0 k) (ring_0 k)
               (ring_1 k):B^2^2`;
    `c:A->bool`;
    `\b:A. ring_mat2 (ring_pow k ((h:A->B) p) n) (h b) (ring_0 k)
                     (ring_1 k):B^2^2`]
   HECKE_COSET_SYSTEM_HECKE_INDICATOR) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GL2_IWAHORI_DIAG_HECKE_COSET_SYSTEM THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HAS_SIZE]]);;

(* ------------------------------------------------------------------------- *)
(* The multiplication of the indicators (I3): 1_(I t(m) I) * 1_(I t(n) I) =  *)
(* 1_(I t(m+n) I). For x in I t(m+n) I, the image of a matrix y, exactly     *)
(* one left coset [p^m, b; 0, 1] I of I t(m) I contributes: the one with     *)
(* b = y12 / y22 modulo p^m. No finiteness of the residue field is used.     *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_HECKE_INDICATOR_DIAG_MUL =
  let ida = RING_RULE
   `!r a b d d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r
        ==> ring_sub r a (ring_mul r b d) =
            ring_mul r (ring_sub r (ring_mul r a d') b) d`
  and idb = RING_RULE
   `!r a b d d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r
        ==> ring_sub r (ring_mul r a d') b =
            ring_mul r (ring_sub r a (ring_mul r b d)) d'` in
  prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring) m n.
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> hecke_convolution (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_pow k (h p) m) (ring_0 k) (ring_0 k)
                            (ring_1 k)))
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                            (ring_1 k))) =
            hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (ring_pow k (h p) (m + n)) (ring_0 k) (ring_0 k)
                         (ring_1 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* A system of representatives modulo p^m and its coset system. *)
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {ring_pow r (p:A) m}`]
    RING_RESIDUE_SYSTEM_EXISTS) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "uc") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `!b:A. b IN c ==> b IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `m:num`;
                 `c:A->bool`] GL2_IWAHORI_DIAG_HECKE_COSET_SYSTEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cs")] THEN
  (* When a left coset contributes. *)
  SUBGOAL_THEN
   `!b x. b IN c /\ x IN group_carrier(general_linear_group k)
          ==> (group_mul (general_linear_group k)
                 (group_inv (general_linear_group k)
                   (ring_mat2 (ring_pow k ((h:A->B) p) m) (h b) (ring_0 k)
                              (ring_1 k))) x IN
               group_setmul (general_linear_group k)
                 (right_coset (general_linear_group k)
                   (local_congruence_subgroup_0 r h p 1)
                   (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k)
                              (ring_1 k)))
                 (local_congruence_subgroup_0 r h p 1) <=>
               ?y. ((ring_matrix r y /\ ring_divides r p (y$2$1) /\
                     ring_unit r (y$2$2) /\
                     ?u. ring_unit r u /\
                         ring_matrix_det r y =
                         ring_mul r (ring_pow r p (m + n)) u) /\
                    ring_divides r (ring_pow r p m)
                      (ring_sub r (y$1$2) (ring_mul r b (y$2$2)))) /\
                   x = ring_matrix_map h y)`
  (LABEL_TAC "crit") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_DIAG] THEN
    GL2_IWAHORI_MATRIX_MAP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`;
      `\z:A^2^2. ring_matrix r z /\ ring_divides r p (z$2$1) /\
                 ring_unit r (z$2$2) /\
                 ?u. ring_unit r u /\
                     ring_matrix_det r z = ring_mul r (ring_pow r p n) u`;
      `ring_mat2 (ring_pow r (p:A) m) b (ring_0 r) (ring_1 r):A^2^2`;
      `x:B^2^2`] RING_MATRIX_MAP_LEFT_TRANSLATE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_pow r (p:A) m`; `b:A`]
        GL2_IWAHORI_INTEGRAL_CELL_REP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th] THEN ASSUME_TAC th) THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GL2_IWAHORI_CELL_IN_GL THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`; `m:num`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `z:A^2^2` THEN DISCH_TAC THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
        MATCH_MP_TAC GL2_IWAHORI_CELL_IN_GL THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `p:A`; `n:num`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`; `ring_pow r (p:A) m`;
                   `ring_pow r (p:A) n`; `b:A`]
      GL2_IWAHORI_INTEGRAL_CELL_TRANSLATE) THEN
    ASM_SIMP_TAC[RING_POW; GSYM RING_POW_ADD] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:A^2^2`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC
       `ring_matrix_mul r
         (ring_mat2 (ring_pow r (p:A) m) b (ring_0 r) (ring_1 r))
         (z:A^2^2)` THEN
      REWRITE_TAC[] THEN EXISTS_TAC `z:A^2^2` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `z:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
        SUBST1_TAC)) THEN
      EXISTS_TAC `z:A^2^2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B^2^2` THEN
  ASM_CASES_TAC `(x:B^2^2) IN group_carrier(general_linear_group k)` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `~((x:B^2^2) IN
        group_setmul (general_linear_group k)
          (right_coset (general_linear_group k)
            (local_congruence_subgroup_0 r h p 1)
            (ring_mat2 (ring_pow k ((h:A->B) p) (m + n)) (ring_0 k)
                       (ring_0 k) (ring_1 k)))
          (local_congruence_subgroup_0 r h p 1))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`general_linear_group (k:B ring):(B^2^2)group`;
        `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
        `ring_mat2 (ring_pow k ((h:A->B) p) (m + n)) (ring_0 k) (ring_0 k)
                   (ring_1 k):B^2^2`] DOUBLE_COSET_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[hecke_convolution; hecke_indicator]]] THEN
  MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`;
    `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
    `r0:R ring`;
    `ring_mat2 (ring_pow k ((h:A->B) p) m) (ring_0 k) (ring_0 k)
               (ring_1 k):B^2^2`;
    `c:A->bool`;
    `\b:A. ring_mat2 (ring_pow k ((h:A->B) p) m) (h b) (ring_0 k)
                     (ring_1 k):B^2^2`;
    `hecke_indicator (general_linear_group k)
       (local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1) (r0:R ring)
       (ring_mat2 (ring_pow k (h p) n) (ring_0 k) (ring_0 k) (ring_1 k))`;
    `x:B^2^2`] HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HECKE_INDICATOR_INVARIANT; HECKE_INDICATOR_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[hecke_indicator] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r0:R ring) (c:A->bool)
      (\b. if ?y. ((ring_matrix r y /\ ring_divides r p (y$2$1) /\
                    ring_unit r (y$2$2) /\
                    ?u. ring_unit r u /\
                        ring_matrix_det r y =
                        ring_mul r (ring_pow r p (m + n)) u) /\
                   ring_divides r (ring_pow r p m)
                     (ring_sub r (y$1$2) (ring_mul r b (y$2$2)))) /\
                  (x:B^2^2) = ring_matrix_map (h:A->B) y
           then ring_1 r0 else ring_0 r0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "crit" (MP_TAC o SPECL [`b:A`; `x:B^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_DIAG] THEN
  ASM_CASES_TAC
   `?y:A^2^2.
        (ring_matrix r y /\ ring_divides r p (y$2$1) /\
         ring_unit r (y$2$2) /\
         ?u. ring_unit r u /\
             ring_matrix_det r y = ring_mul r (ring_pow r p (m + n)) u) /\
        (x:B^2^2) = ring_matrix_map (h:A->B) y` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `b:A` THEN
    REWRITE_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y0:A^2^2`
    (CONJUNCTS_THEN2 (fun th ->
        ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th) THEN
        MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))
      SUBST_ALL_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `d':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `y0:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "uc" (MP_TAC o SPEC `ring_mul r ((y0:A^2^2)$1$2) d'`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `bs:A` STRIP_ASSUME_TAC) (LABEL_TAC "uniq")) THEN
  SUBGOAL_THEN `(bs:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (r0:R ring) (c:A->bool)
      (\b. if b = bs then ring_1 r0 else ring_0 r0)` THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[RING_SUM_DELTA; RING_1]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(p <=> q) ==> (if p then a:R else b) = (if q then a else b)`) THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) ASSUME_TAC)) THEN
    SUBGOAL_THEN `y:A^2^2 = y0` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `k:B ring`; `h:A->B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(y0:A^2^2)$1$2`; `b:A`; `(y0:A^2^2)$2$2`;
                   `d':A`] idb) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `y0:A^2^2` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `(y0:A^2^2)$1$2`; `bs:A`; `(y0:A^2^2)$2$2`;
                   `d':A`] ida) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Bruhat decomposition (I4): GL2(r) = I u I w I, disjointly, for the    *)
(* Weyl element w = [0, 1; 1, 0]; I w I consists of the matrices of GL2(r)   *)
(* whose lower left entry is a unit, and of the q left cosets [b, 1; 1, 0] I *)
(* with b in a set of representatives of r modulo p.                         *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_DOUBLE_COSET_WEYL = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (g:B^2^2).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> (g IN group_setmul (general_linear_group k)
                   (right_coset (general_linear_group k)
                     (local_congruence_subgroup_0 r h p 1)
                     (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
                   (local_congruence_subgroup_0 r h p 1) <=>
             ?y. (y IN group_carrier(general_linear_group r) /\
                  ring_unit r (y$2$1)) /\
                 g = ring_matrix_map h y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  GL2_IWAHORI_MATRIX_MAP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
    `ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`;
    `g:B^2^2`] GL2_IWAHORI_DOUBLE_COSET_MAP) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A`] GL2_IWAHORI_INTEGRAL_WEYL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN MESON_TAC[]);;

let GL2_IWAHORI_BRUHAT_DECOMPOSITION = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> IMAGE (ring_matrix_map h)
                  (group_carrier(general_linear_group r)) =
            local_congruence_subgroup_0 r h p 1 UNION
            group_setmul (general_linear_group k)
              (right_coset (general_linear_group k)
                (local_congruence_subgroup_0 r h p 1)
                (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
              (local_congruence_subgroup_0 r h p 1) /\
            DISJOINT (local_congruence_subgroup_0 r h p 1)
             (group_setmul (general_linear_group k)
               (right_coset (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1)
                 (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
               (local_congruence_subgroup_0 r h p 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  REWRITE_TAC[EXTENSION; DISJOINT; IN_UNION; IN_INTER; NOT_IN_EMPTY] THEN
  ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_WEYL] THEN
  REWRITE_TAC[local_congruence_subgroup_0; IN_IMAGE; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ] THEN
  CONJ_TAC THEN X_GEN_TAC `g:B^2^2` THENL
   [EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `ring_divides r (p:A) ((y:A^2^2)$2$1)` THENL
       [DISJ1_TAC; DISJ2_TAC] THEN
      EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[DVR_UNIT_EQ_NOT_DIVIDES; RING_MATRIX_2_ENTRIES;
                    GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      DISCH_THEN(DISJ_CASES_THEN
        (X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y:A^2^2` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `z:A^2^2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `y:A^2^2 = z` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`r:A ring`; `k:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX] THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[DVR_UNIT_EQ_NOT_DIVIDES; RING_DIVIDES_IN_CARRIER]]]);;

let GL2_IWAHORI_WEYL_HECKE_COSET_SYSTEM =
  let ida = RING_RULE
   `!r a b d d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r
        ==> ring_sub r a (ring_mul r b d) =
            ring_mul r (ring_sub r (ring_mul r a d') b) d` in
  prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (c:A->bool).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        c SUBSET ring_carrier r /\
        (!x. x IN ring_carrier r
             ==> ?!b. b IN c /\ ring_divides r p (ring_sub r x b))
        ==> hecke_coset_system (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1)
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))
              c
              (\b. ring_mat2 (h b) (ring_1 k) (ring_1 k) (ring_0 k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "uc"))))) THEN
  GL2_IWAHORI_SETUP_TAC THEN
  SUBGOAL_THEN `!b:A. b IN c ==> b IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r
          ==> ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r):A^2^2 IN
              group_carrier(general_linear_group r)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID; RING_SUB_LZERO;
             RING_UNIT_NEG; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN group_carrier(general_linear_group r)
              ==> ring_matrix r y /\
                  ring_matrix_map (h:A->B) y IN
                  group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_GL_SUBGROUP)) THEN
    ASM_REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_coset_system] THEN
  ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_WEYL] THEN
  GL2_IWAHORI_MATRIX_MAP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r):A^2^2` THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT; RING_UNIT_1];
    X_GEN_TAC `x:B^2^2` THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A^2^2`
      (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:A^2^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `y:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_unit r ((y:A^2^2)$2$1)` THEN
    GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
    DISCH_THEN(X_CHOOSE_THEN `v':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    USE_THEN "uc" (MP_TAC o SPEC `ring_mul r ((y:A^2^2)$1$1) v'`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
      `ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`; `y:A^2^2`]
      GL2_IWAHORI_LEFT_COSET_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `b:A`;
      `\x:A. x IN ideal_generated r {ring_pow r (p:A) 1}`; `y:A^2^2`]
      GL2_WEYL_UNIPOTENT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ] THEN
    MP_TAC(ISPECL [`r:A ring`; `(y:A^2^2)$1$1`; `b:A`; `(y:A^2^2)$2$1`;
                   `v':A`] ida) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(b1:A) IN ring_carrier r /\ b2 IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`;
      `ring_mat2 b1 (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`;
      `ring_mat2 b2 (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`]
      GL2_IWAHORI_LEFT_COSET_MAP) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM CONJ_ASSOC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `b1:A`;
      `\x:A. x IN ideal_generated r {ring_pow r (p:A) 1}`;
      `ring_mat2 b2 (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`]
      GL2_WEYL_UNIPOTENT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ; RING_MUL_RID] THEN
    STRIP_TAC THEN
    USE_THEN "uc" (MP_TAC o SPEC `b2:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`b1:A`; `b2:A`] o CONJUNCT2 o
      GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0]]);;

let GL2_IWAHORI_HECKE_INDICATOR_WEYL = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
        ==> hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)) IN
            hecke_functions (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {p:A}`]
    RING_RESIDUE_SYSTEM_EXISTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`;
    `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
    `r0:R ring`;
    `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`;
    `c:A->bool`;
    `\b:A. ring_mat2 ((h:A->B) b) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`]
   HECKE_COSET_SYSTEM_HECKE_INDICATOR) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GL2_IWAHORI_WEYL_HECKE_COSET_SYSTEM THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[HAS_SIZE]]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic relation S * S = (q - 1) S + q 1 for the indicator S of     *)
(* I w I. The value of S * S at x is the number of b modulo p with           *)
(* [b, 1; 1, 0]^-1 x in I w I: for x the image of y in GL2(r) these are the  *)
(* b with y11 - b y21 a unit, that is all q of them when x is in I and all   *)
(* but one when x is in I w I.                                               *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_HECKE_INDICATOR_WEYL_MUL_SELF =
  let ida = RING_RULE
   `!r a b d d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r
        ==> ring_sub r a (ring_mul r b d) =
            ring_mul r (ring_sub r (ring_mul r a d') b) d`
  and idb = RING_RULE
   `!r a b d d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ d IN ring_carrier r /\
        d' IN ring_carrier r /\ ring_mul r d d' = ring_1 r
        ==> ring_sub r (ring_mul r a d') b =
            ring_mul r (ring_sub r a (ring_mul r b d)) d'` in
  prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p /\
        FINITE(ring_carrier(quotient_ring r (ideal_generated r {p})))
        ==> hecke_convolution (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))) =
            (\x:B^2^2.
               ring_add r0
                (ring_mul r0
                  (ring_of_num r0
                    (CARD(ring_carrier
                           (quotient_ring r (ideal_generated r {p}))) - 1))
                  (hecke_indicator (general_linear_group k)
                     (local_congruence_subgroup_0 r h p 1) r0
                     (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))
                     x))
                (ring_mul r0
                  (ring_of_num r0
                    (CARD(ring_carrier
                           (quotient_ring r (ideal_generated r {p})))))
                  (hecke_indicator (general_linear_group k)
                     (local_congruence_subgroup_0 r h p 1) r0
                     (group_id(general_linear_group k)) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `q = CARD(ring_carrier(quotient_ring r (ideal_generated r {p:A})))` THEN
  (* Representatives modulo p and the coset system of I w I. *)
  MP_TAC(ISPECL [`r:A ring`; `ideal_generated r {p:A}`]
    RING_RESIDUE_SYSTEM_EXISTS) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "uc") ASSUME_TAC))) THEN
  SUBGOAL_THEN `!b:A. b IN c ==> b IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(c:A->bool) /\ CARD c = q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`; `c:A->bool`]
    GL2_IWAHORI_WEYL_HECKE_COSET_SYSTEM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "cs")] THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN group_carrier(general_linear_group r)
              ==> ring_matrix r y /\
                  ring_matrix_map (h:A->B) y IN
                  group_carrier(general_linear_group k)`
  (LABEL_TAC "gl") THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_GL_SUBGROUP)) THEN
    ASM_REWRITE_TAC[subgroup_of; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  (* When a left coset contributes. *)
  SUBGOAL_THEN
   `!b x. b IN c /\ x IN group_carrier(general_linear_group k)
          ==> (group_mul (general_linear_group k)
                 (group_inv (general_linear_group k)
                   (ring_mat2 ((h:A->B) b) (ring_1 k) (ring_1 k) (ring_0 k)))
                 x IN
               group_setmul (general_linear_group k)
                 (right_coset (general_linear_group k)
                   (local_congruence_subgroup_0 r h p 1)
                   (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
                 (local_congruence_subgroup_0 r h p 1) <=>
               ?y. (y IN group_carrier(general_linear_group r) /\
                    ring_unit r
                      (ring_sub r (y$1$1) (ring_mul r b (y$2$1)))) /\
                   x = ring_matrix_map h y)`
  (LABEL_TAC "crit") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r):A^2^2 IN
      group_carrier(general_linear_group r)`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_MUL_LID;
                   RING_SUB_LZERO; RING_UNIT_NEG; RING_UNIT_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_WEYL] THEN
    GL2_IWAHORI_MATRIX_MAP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `h:A->B`;
      `\z:A^2^2. z IN group_carrier(general_linear_group r) /\
                 ring_unit r (z$2$1)`;
      `ring_mat2 b (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`;
      `x:B^2^2`] RING_MATRIX_MAP_LEFT_TRANSLATE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `b:A`; `ring_unit (r:A ring)`]
      GL2_WEYL_UNIPOTENT_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN MESON_TAC[];
    ALL_TAC] THEN
  (* Bruhat. *)
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_BRUHAT_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; DISJOINT; IN_UNION; IN_INTER; NOT_IN_EMPTY] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bru") (LABEL_TAC "dis")) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:B^2^2` THEN
  ASM_SIMP_TAC[hecke_indicator; DOUBLE_COSET_ID] THEN
  ASM_CASES_TAC `(x:B^2^2) IN group_carrier(general_linear_group k)` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `~((x:B^2^2) IN local_congruence_subgroup_0 r (h:A->B) p 1) /\
      ~(x IN
        group_setmul (general_linear_group k)
          (right_coset (general_linear_group k)
            (local_congruence_subgroup_0 r h p 1)
            (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
          (local_congruence_subgroup_0 r h p 1))`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "bru" (MP_TAC o SPEC `x:B^2^2`) THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ASM_REWRITE_TAC[hecke_convolution] THEN
      SIMP_TAC[RING_MUL_RZERO; RING_OF_NUM; RING_ADD_LZERO; RING_0]]] THEN
  MP_TAC(ISPECL
   [`general_linear_group (k:B ring):(B^2^2)group`;
    `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
    `r0:R ring`;
    `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`;
    `c:A->bool`;
    `\b:A. ring_mat2 ((h:A->B) b) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`;
    `hecke_indicator (general_linear_group k)
       (local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1) (r0:R ring)
       (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))`;
    `x:B^2^2`] HECKE_CONVOLUTION_INDICATOR_COSET_SYSTEM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HECKE_INDICATOR_INVARIANT; HECKE_INDICATOR_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[hecke_indicator] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_of_num (r0:R ring)
     (CARD {b:A | b IN c /\
                  ?y. (y IN group_carrier(general_linear_group r) /\
                       ring_unit r
                         (ring_sub r (y$1$1) (ring_mul r b (y$2$1)))) /\
                      (x:B^2^2) = ring_matrix_map (h:A->B) y})` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_INDICATOR] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "crit" (MP_TAC o SPECL [`b:A`; `x:B^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC
   `?y0:A^2^2. y0 IN group_carrier(general_linear_group r) /\
               (x:B^2^2) = ring_matrix_map (h:A->B) y0`
  THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `~((x:B^2^2) IN local_congruence_subgroup_0 r (h:A->B) p 1) /\
      ~(x IN
        group_setmul (general_linear_group k)
          (right_coset (general_linear_group k)
            (local_congruence_subgroup_0 r h p 1)
            (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
          (local_congruence_subgroup_0 r h p 1))`
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "bru" (MP_TAC o SPEC `x:B^2^2`) THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{b:A | b IN c /\
             ?y. (y IN group_carrier(general_linear_group r) /\
                  ring_unit r
                    (ring_sub r (y$1$1) (ring_mul r b (y$2$1)))) /\
                 (x:B^2^2) = ring_matrix_map (h:A->B) y} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[];
      SIMP_TAC[CARD_CLAUSES; RING_OF_NUM_0; RING_MUL_RZERO; RING_OF_NUM;
               RING_ADD_LZERO; RING_0]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `y0:A^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  USE_THEN "gl" (MP_TAC o SPEC `y0:A^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `y0:A^2^2`] RING_MATRIX_2_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b:A. (?y. (y IN group_carrier(general_linear_group r) /\
                ring_unit r (ring_sub r (y$1$1) (ring_mul r b (y$2$1)))) /\
               ring_matrix_map (h:A->B) (y0:A^2^2) = ring_matrix_map h y) <=>
          ring_unit r (ring_sub r (y0$1$1) (ring_mul r b (y0$2$1)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `b:A` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `y:A^2^2 = y0` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `k:B ring`; `h:A->B`] THEN
        ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN EXISTS_TAC `y0:A^2^2` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_divides r (p:A) ((y0:A^2^2)$2$1)` THENL
   [(* x in I: all b contribute *)
    SUBGOAL_THEN
     `ring_matrix_map (h:A->B) (y0:A^2^2) IN
      local_congruence_subgroup_0 r h p 1`
    ASSUME_TAC THENL
     [REWRITE_TAC[local_congruence_subgroup_0; IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `y0:A^2^2` THEN
      ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_matrix_map (h:A->B) (y0:A^2^2) IN
        group_setmul (general_linear_group k)
          (right_coset (general_linear_group k)
            (local_congruence_subgroup_0 r h p 1)
            (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
          (local_congruence_subgroup_0 r h p 1))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{b:A | b IN c /\
             ring_unit r
              (ring_sub r ((y0:A^2^2)$1$1) (ring_mul r b (y0$2$1)))} = c`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `b:A` THEN
      MATCH_MP_TAC(TAUT `(a ==> b) ==> (a /\ b <=> a)`) THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `y0:A^2^2`]
        GL2_IWAHORI_INTEGRAL) THEN
      ASM_SIMP_TAC[RING_POW_1; IN_IDEAL_GENERATED_SING_EQ] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `p:A`; `(y0:A^2^2)$1$1`;
                     `ring_mul r b ((y0:A^2^2)$2$1)`]
        DVR_UNIT_ADD_DIVISIBLE) THEN
      ASM_SIMP_TAC[RING_DIVIDES_LMUL];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_RID; RING_OF_NUM; RING_ADD_LZERO;
                   RING_0]];
    ALL_TAC] THEN
  (* x in I w I: all b but one contribute *)
  SUBGOAL_THEN `ring_unit r ((y0:A^2^2)$2$1)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_UNIT_EQ_NOT_DIVIDES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:A->B) (y0:A^2^2) IN
    group_setmul (general_linear_group k)
      (right_coset (general_linear_group k)
        (local_congruence_subgroup_0 r h p 1)
        (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
      (local_congruence_subgroup_0 r h p 1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GL2_IWAHORI_DOUBLE_COSET_WEYL] THEN
    EXISTS_TAC `y0:A^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_map (h:A->B) (y0:A^2^2) IN
      local_congruence_subgroup_0 r h p 1)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_unit r ((y0:A^2^2)$2$1)` THEN
  GEN_REWRITE_TAC LAND_CONV [ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `v':A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "uc" (MP_TAC o SPEC `ring_mul r ((y0:A^2^2)$1$1) v'`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `bs:A` STRIP_ASSUME_TAC) (LABEL_TAC "uniq")) THEN
  SUBGOAL_THEN `(bs:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{b:A | b IN c /\
           ring_unit r
            (ring_sub r ((y0:A^2^2)$1$1) (ring_mul r b (y0$2$1)))} =
    c DELETE bs`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE] THEN X_GEN_TAC `b:A` THEN
    ASM_CASES_TAC `(b:A) IN c` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `p:A`;
                   `ring_sub r ((y0:A^2^2)$1$1) (ring_mul r b (y0$2$1))`]
      DVR_UNIT_EQ_NOT_DIVIDES) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `(y0:A^2^2)$1$1`; `b:A`; `(y0:A^2^2)$2$1`;
                     `v':A`] idb) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `(y0:A^2^2)$1$1`; `bs:A`; `(y0:A^2^2)$2$1`;
                     `v':A`] ida) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARD_DELETE; RING_MUL_RZERO; RING_MUL_RID; RING_OF_NUM;
                 RING_ADD_RZERO; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* The normalizing element (I5). Over any commutative ring the matrix        *)
(* [0, 1; t, 0] conjugates [a, b; t c, d] to [d, c; t b, a], its square is   *)
(* the scalar t, and its products with the Weyl element are diag(t,1) and    *)
(* diag(1,t). Hence om = [0, 1; p, 0] normalizes the Iwahori subgroup,       *)
(* om I = I om, with om om the scalar p, w om = diag(p,1) = t(1) and         *)
(* om w = diag(1,p).                                                         *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_NORMALIZER_CONJUGATION = prove
 (`!r (t:A) a b c d.
        t IN ring_carrier r /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r))
              (ring_mat2 a b (ring_mul r t c) d) =
            ring_matrix_mul r
              (ring_mat2 d c (ring_mul r t b) a)
              (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r))`,
  REPEAT STRIP_TAC THEN LOCALGL2_MAT2_MUL_CARRIER_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

let GL2_IWAHORI_NORMALIZER_MUL = prove
 (`!r (t:A).
        t IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r))
              (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r)) =
            ring_mat2 t (ring_0 r) (ring_0 r) t /\
            ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r))
              (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r)) =
            ring_mat2 t (ring_0 r) (ring_0 r) (ring_1 r) /\
            ring_matrix_mul r
              (ring_mat2 (ring_0 r) (ring_1 r) t (ring_0 r))
              (ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)) =
            ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) t`,
  REPEAT STRIP_TAC THEN LOCALGL2_MAT2_MUL_CARRIER_TAC THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN LOCALGL2_RING_TAC);;

let GL2_IWAHORI_INTEGRAL_NORMALIZER = prove
 (`!r (p:A) (y:A^2^2).
        p IN ring_carrier r
        ==> ((?z. (ring_matrix r z /\ ring_unit r (z$1$1) /\
                   ring_divides r p (z$2$1) /\ ring_unit r (z$2$2)) /\
                  y = ring_matrix_mul r
                       (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r)) z) <=>
             (?z. (ring_matrix r z /\ ring_unit r (z$1$1) /\
                   ring_divides r p (z$2$1) /\ ring_unit r (z$2$2)) /\
                  y = ring_matrix_mul r z
                       (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; FORALL_RING_MAT2; RING_MATRIX_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `d:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2 o
    CONJUNCT2 o GEN_REWRITE_RULE I [ring_divides]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  EXISTS_TAC `ring_mat2 d e (ring_mul r p b) a:A^2^2` THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_RMUL; RING_DIVIDES_REFL] THEN
  (MATCH_MP_TAC GL2_IWAHORI_NORMALIZER_CONJUGATION ORELSE
   (CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GL2_IWAHORI_NORMALIZER_CONJUGATION)) THEN
  ASM_REWRITE_TAC[]);;

let GL2_IWAHORI_NORMALIZER = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k) IN
            group_carrier(general_linear_group k) /\
            left_coset (general_linear_group k)
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k))
              (local_congruence_subgroup_0 r h p 1) =
            right_coset (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1)
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)) /\
            group_mul (general_linear_group k)
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k))
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)) =
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p) /\
            group_mul (general_linear_group k)
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)) =
            ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k) /\
            group_mul (general_linear_group k)
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k))
              (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)) =
            ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GL2_IWAHORI_SETUP_TAC THEN
  SUBGOAL_THEN `(h:A->B) p IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    ASM_SIMP_TAC[GL2_IWAHORI_NORMALIZER_MUL]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `g:B^2^2` THEN
  REWRITE_TAC[left_coset; right_coset; IN_GROUP_SETMUL; IN_SING] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM2] THEN
  ASM_SIMP_TAC[GL2_IWAHORI_SUBGROUP] THEN GL2_IWAHORI_MATRIX_MAP_TAC THEN
  SUBGOAL_THEN
   `!z:A^2^2.
        ring_matrix r z
        ==> group_mul (general_linear_group k)
              (ring_matrix_map (h:A->B)
                (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r)))
              (ring_matrix_map h z) =
            ring_matrix_map h
              (ring_matrix_mul r
                (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r)) z) /\
            group_mul (general_linear_group k)
              (ring_matrix_map h z)
              (ring_matrix_map h
                (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r))) =
            ring_matrix_map h
              (ring_matrix_mul r z
                (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r)))`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_0; RING_1];
    ALL_TAC] THEN
  EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B^2^2` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `z:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
    SUBST1_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `p:A`;
      `ring_matrix_mul r (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r))
                         (z:A^2^2)`] GL2_IWAHORI_INTEGRAL_NORMALIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [EXISTS_TAC `z:A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `ring_matrix_map (h:A->B) (z':A^2^2)` THEN CONJ_TAC THENL
     [EXISTS_TAC `z':A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPEC `z:A^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    USE_THEN "mul" (MP_TAC o SPEC `z':A^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(ISPECL
     [`r:A ring`; `p:A`;
      `ring_matrix_mul r (z:A^2^2)
         (ring_mat2 (ring_0 r) (ring_1 r) p (ring_0 r))`]
      GL2_IWAHORI_INTEGRAL_NORMALIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [EXISTS_TAC `z:A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `ring_matrix_map (h:A->B) (z':A^2^2)` THEN CONJ_TAC THENL
     [EXISTS_TAC `z':A^2^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (MP_TAC o SPEC `z:A^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    USE_THEN "mul" (MP_TAC o SPEC `z':A^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The indicator Om of I om = om I is a Hecke function (convolution with it  *)
(* is translation by the inverse of om, HECKE_CONVOLUTION_INDICATOR_         *)
(* NORMALIZER_LEFT and _RIGHT); Om * Om is the indicator of the scalar p,    *)
(* and with the indicator S of I w I: S * Om is the indicator of             *)
(* I diag(p,1) I and Om * S that of I diag(1,p) I.                           *)
(* ------------------------------------------------------------------------- *)

let GL2_IWAHORI_HECKE_INDICATOR_NORMALIZER = prove
 (`!(r:A ring) (k:B ring) (h:A->B) (p:A) (r0:R ring).
        DVR r /\ field_of_fractions(r,k) h /\ ring_irreducible r p
        ==> hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)) IN
            hecke_functions (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0 /\
            hecke_convolution (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)))
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k))) =
            hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (h p) (ring_0 k) (ring_0 k) (h p)) /\
            hecke_convolution (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k)))
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k))) =
            hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (h p) (ring_0 k) (ring_0 k) (ring_1 k)) /\
            hecke_convolution (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (h p) (ring_0 k)))
              (hecke_indicator (general_linear_group k)
                 (local_congruence_subgroup_0 r h p 1) r0
                 (ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k))) =
            hecke_indicator (general_linear_group k)
              (local_congruence_subgroup_0 r h p 1) r0
              (ring_mat2 (ring_1 k) (ring_0 k) (ring_0 k) (h p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_ELEMENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `p:A`]
    GL2_IWAHORI_NORMALIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_INDICATOR_NORMALIZER THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group (k:B ring):(B^2^2)group`;
      `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
      `r0:R ring`;
      `ring_mat2 (ring_0 k) (ring_1 k) ((h:A->B) p) (ring_0 k):B^2^2`;
      `ring_mat2 (ring_0 k) (ring_1 k) ((h:A->B) p) (ring_0 k):B^2^2`]
      HECKE_INDICATOR_NORMALIZER_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group (k:B ring):(B^2^2)group`;
      `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
      `r0:R ring`;
      `ring_mat2 (ring_0 k) (ring_1 k) ((h:A->B) p) (ring_0 k):B^2^2`;
      `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`]
      HECKE_INDICATOR_NORMALIZER_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`general_linear_group (k:B ring):(B^2^2)group`;
      `local_congruence_subgroup_0 (r:A ring) (h:A->B) p 1`;
      `r0:R ring`;
      `ring_mat2 (ring_0 k) (ring_1 k) ((h:A->B) p) (ring_0 k):B^2^2`;
      `ring_mat2 (ring_0 k) (ring_1 k) (ring_1 k) (ring_0 k):B^2^2`]
      HECKE_INDICATOR_NORMALIZER_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := localgl2iwahori_saved_interface;;
