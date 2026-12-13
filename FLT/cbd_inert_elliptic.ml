(* ========================================================================= *)
(* cbd_inert_elliptic.ml -- elliptic elements of GL2 over a complete         *)
(* discrete valuation field and their fixed vertices on the tree, plain and  *)
(* twisted (Langlands-Tunnell: matching at inert unramified places; lemmas   *)
(* E0 to E5).                                                                *)
(*                                                                           *)
(* Setting: a discrete valuation ring R with field of fractions K through    *)
(* h, an irreducible p, finite residue field, R complete for (p); an         *)
(* element g of GL2(K) is "elliptic" if trace(g)^2 - 4 det(g) is not a       *)
(* square in K. For the twisted statements: the setting                      *)
(* unramified_cyclic_dvr_extension of cbd_inert_defs.ml (a second such       *)
(* datum (R',K',h',j' p) over the first, with an automorphism (s,s') of      *)
(* order dividing n and fixed ring R).                                       *)
(*                                                                           *)
(* Main theorems:                                                            *)
(*  GL2_ELLIPTIC_NORMAL_FORM (E1): an elliptic g is conjugate in GL2(K) to   *)
(*    (h p)^k (h c) with c over R of one of three shapes: c = u + p^e Y in   *)
(*    GL2(R), u a unit, and Y without eigenvector modulo p (a), or det Y =   *)
(*    p w (w a unit) and p | trace Y (b); or det c = p w, p | trace c (c).   *)
(*  GL2_ELLIPTIC_FIXED_OR_SWAP (E3): if det g = (h u) (h p)^k with u a unit  *)
(*    then for k even the set of fixed vertices of g is finite and not       *)
(*    empty, and for k odd g exchanges the ends of an edge.                  *)
(*  UNRAMIFIED_NORM_DET_VALUATION (E0): if the twisted norm of d is the      *)
(*    image of c, the valuation of det c is n times that of det d.           *)
(*  UNRAMIFIED_TWISTED_FIXED_COUNT (E4, the unit): for d with norm EQUAL to  *)
(*    the image of an elliptic c and even valuation k of det d, the twisted  *)
(*    fixed set of d is finite and not empty and                             *)
(*    twisted_unit_orbital_count (R',K') h' d s = unit_orbital_count (R,K)   *)
(*    h c.                                                                   *)
(*  UNRAMIFIED_TWISTED_SWAP (E5): the same for k odd: the twisted action of  *)
(*    d exchanges the ends of an edge of the tree of K'.                     *)
(*                                                                           *)
(* Proofs.                                                                   *)
(*  E1. Two matrices over a field with the same trace and determinant and    *)
(*    nonsquare discriminant are conjugate (both are conjugate to the        *)
(*    companion matrix: CBDE_MAT2_CONJUGATE_TRACE_DET). So it is enough to   *)
(*    find k and c of one of the shapes with (h p)^k (h c) of trace t =      *)
(*    trace g and determinant d = det g; no conjugation is ever computed.    *)
(*    Scaling (CBDE_ELLIPTIC_SCALE): t = (h p)^k (h t0), d = (h p)^(2k)      *)
(*    (h e0) with t0, e0 in R and e0 a unit or p w; otherwise t^2 - 4 d      *)
(*    is a square by Hensel (CBDE_LOCAL_SQUARE_DISCRIMINANT, from            *)
(*    RING_QUADRATIC_HENSEL: s^2 - 4 m is a square for s a unit and m in the *)
(*    maximal ideal; every residue characteristic). If e0 = p w, then p      *)
(*    divides t0 (again by Hensel) and c is the companion matrix: shape (c). *)
(*    If e0 is a unit: the loop (CBDE_ELLIPTIC_LOOP) on states (e,u,sg,nu)   *)
(*    with X^2 - t0 X + e0 = p^(2e) (Z^2 - sg Z + nu) for X = u + p^e Z;     *)
(*    it stops with Z^2 - sg Z + nu without root modulo p (shape (a), by     *)
(*    CBDE_ANISOTROPIC_OF_NO_ROOT) or Eisenstein (shape (b)); c = u + p^e Y  *)
(*    with Y the companion matrix of Z^2 - sg Z + nu. It stops because       *)
(*    p^(2e) divides the discriminant, which is not 0.                       *)
(*    CBDE_ELLIPTIC_NORMAL_FORM is E1 with the valuation of det g in each    *)
(*    case (2k, 2k, 2k + 1).                                                 *)
(*  E3. Even valuation: the count of fixed vertices is invariant under       *)
(*    conjugation and scalars, and is not 0 at h c by                        *)
(*    UNIT_ORBITAL_COUNT_NONZERO_ANISOTROPIC, _EISENSTEIN. Odd valuation:    *)
(*    the square of g is scalar (trace 0) or elliptic of even valuation, so  *)
(*    it fixes a vertex; by LATTICE_VERTEX_ACTION_FIXED_OR_SWAP g fixes a    *)
(*    vertex or exchanges the ends of an edge, and a fixed vertex would      *)
(*    make the valuation even (LATTICE_VERTEX_ORBITAL_PARITY).               *)
(*  E0. By induction the determinant of the twisted norm of d is a unit      *)
(*    times (h' p')^(n k) (CBDE_SIGMA_NORM_POW_DET); uniqueness of the       *)
(*    valuation (DVR_UNIT_MUL_UNIFORMIZER_ZPOW).                             *)
(*  E4. c is conjugate by x to (h p)^(n k2) (h c0) with k = 2 k2 (E1, E0);   *)
(*    e = (h' p')^(-k2) (j x)^-1 d (j x) has norm EQUAL to the image of      *)
(*    h c0 and the same twisted count as d (CBDE_TWISTED_COUNT_TRANSPORT:    *)
(*    SIGMA_NORM_POW_SIGMA_CONJ, TWISTED_UNIT_ORBITAL_COUNT_SIGMA_CONJ,      *)
(*    scalars); then TWISTED_UNIT_ORBITAL_COUNT_ANISOTROPIC, _EISENSTEIN.    *)
(*  E5. The n-th iterate of the twisted action of d is the action of the     *)
(*    image of c (TWISTED_ACTION_ITER); by E3 the square of c fixes a        *)
(*    vertex y of the tree of K, so the 2n-th iterate fixes the base change  *)
(*    of y (VERTEX_BASE_CHANGE_ACTION); then                                 *)
(*    LATTICE_VERTEX_TWISTED_ACTION_FIXED_OR_SWAP and                        *)
(*    LATTICE_VERTEX_TWISTED_ORBITAL_PARITY. (No injectivity of the base     *)
(*    change and no comparison of distances is needed.)                      *)
(*                                                                           *)
(* General lemmas (first sections): parity of integers, conjugacy in         *)
(* groups, the Hensel square lemma for complete local rings, integer         *)
(* powers of a uniformizer, two by two matrices (trace of a + c m,           *)
(* scalars, squares, companion matrices, conjugacy by trace and              *)
(* determinant), the anisotropy clause from the characteristic polynomial,   *)
(* counts of fixed vertices under scalars and conjugation.                   *)
(*                                                                           *)
(* Loading: Algebra/completelocal.ml, FLT/lattice_twisted_count.ml and       *)
(* FLT/cbd_inert_defs.ml (in this order).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 48 of the 49 theorems of this file are kept.  *)

let cbd_inert_elliptic_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Algebra/completelocal.ml";;
type_invention_error := false;;
needs "FLT/lattice_twisted_count.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;
type_invention_error := true;;

let cbd_inert_elliptic_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Two local tools.                                                          *)
(* ------------------------------------------------------------------------- *)

(* A goal that is a ring identity, or an implication from ring equations to  *)
(* a ring equation, by RING_RULE; the carrier conditions of its atoms by     *)
(* simplification with the assumptions and the given theorems.               *)
let cbde_ring_tac ths : tactic =
  W(fun (asl,w) ->
    let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE
    (MATCH_MP_TAC th THEN
     ASM_SIMP_TAC(ths @ [RING_0; RING_1; RING_NEG; RING_ADD; RING_SUB;
                         RING_MUL; RING_POW; RING_OF_NUM; RING_INV])));;

(* The clauses of GENERAL_LINEAR_GROUP for the identity, the inverse and the *)
(* product (rewriting with the whole theorem also unfolds the carrier).      *)
let cbde_gl_id,cbde_gl_inv,cbde_gl_mul =
  let ths = CONJUNCTS GENERAL_LINEAR_GROUP in
  el 1 ths,el 2 ths,el 3 ths;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Integers: parity. (int.ml)                                                *)
(* ------------------------------------------------------------------------- *)

let CBDE_INT_PARITY_CASES = prove
 (`!m:int. ?k. m = k + k \/ m = (k + k) + &1`,
  GEN_TAC THEN EXISTS_TAC `m div &2:int` THEN
  MP_TAC(SPECL [`m:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPEC `m:int` INT_REM_2_CASES) THEN INT_ARITH_TAC);;

let CBDE_INT_NOT_2_DIVIDES_DOUBLE_SUC = prove
 (`!k:int. ~(&2 divides (k + k) + &1)`,
  GEN_TAC THEN REWRITE_TAC[INT_2_DIVIDES_ADD] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 INT_REM_2_DIVIDES)] THEN
  CONV_TAC INT_REDUCE_CONV);;

let CBDE_INT_2_DIVIDES_DOUBLE = prove
 (`!k:int. &2 divides k <=> ?l. k = l + l`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[int_divides] THEN MATCH_MP_TAC MONO_EXISTS THEN
    INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `l:int` SUBST1_TAC) THEN
    REWRITE_TAC[INT_2_DIVIDES_ADD]]);;

let CBDE_INT_LE_CASES_NUM = prove
 (`!k l:int. (?j. l = k + &j) \/ (?j. k = (l + &1) + &j)`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_TAC(INT_ARITH `&0 <= l - k \/ &0 <= k - (l + &1):int`) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EXISTS]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Groups: two elements conjugate to the same element are conjugate.         *)
(* (Library/grouptheory.ml)                                                  *)
(* ------------------------------------------------------------------------- *)

let CBDE_GROUP_CONJUGATE_VIA = prove
 (`!(G:A group) g m x y c.
        g IN group_carrier G /\ m IN group_carrier G /\
        x IN group_carrier G /\ y IN group_carrier G /\
        c IN group_carrier G /\
        group_mul G g x = group_mul G x c /\
        group_mul G m y = group_mul G y c
        ==> group_mul G (group_inv G (group_mul G x (group_inv G y)))
              (group_mul G g (group_mul G x (group_inv G y))) = m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `c:A = group_mul G (group_inv G x) (group_mul G g x)`
  SUBST_ALL_TAC THENL
   [UNDISCH_TAC `group_mul G (g:A) x = group_mul G x c` THEN GROUP_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `group_mul G (m:A) y =
    group_mul G y (group_mul G (group_inv G x) (group_mul G g x))` THEN
  GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Complete local rings: the discriminant s^2 - 4 n of X^2 - s X + n is a    *)
(* square when s is a unit and n lies in the maximal ideal (the polynomial   *)
(* has the two distinct roots 0 and s modulo the maximal ideal).             *)
(* (Algebra/completelocal.ml, after RING_QUADRATIC_HENSEL)                   *)
(* ------------------------------------------------------------------------- *)

let CBDE_LOCAL_SQUARE_DISCRIMINANT = prove
 (`!(r:A ring) m s n.
        local_ring r /\ maximal_ideal r m /\ adically_complete r m /\
        ring_unit r s /\ n IN m
        ==> ?z. z IN ring_carrier r /\
                ring_sub r (ring_mul r s s)
                           (ring_mul r (ring_of_num r 4) n) =
                ring_mul r z z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:A) IN ring_carrier r /\ (n:A) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `s:A`; `n:A`; `s:A`; `ring_0 r:A`]
    RING_QUADRATIC_HENSEL) THEN
  ASM_SIMP_TAC[RING_0; RING_ADD_RZERO; RING_SUB_REFL; RING_MUL_RZERO;
               RING_SUB_RZERO; IN_RING_IDEAL_0] THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_NOT_IN_PRIME_IDEAL; MAXIMAL_IMP_PRIME_IDEAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `al:A` (X_CHOOSE_THEN `be:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sum") (CONJUNCTS_THEN2 (LABEL_TAC "prod")
      (K ALL_TAC))))))) THEN
  EXISTS_TAC `ring_sub r al be:A` THEN ASM_SIMP_TAC[RING_SUB] THEN
  USE_THEN "prod" MP_TAC THEN USE_THEN "sum" MP_TAC THEN cbde_ring_tac[]);;

(* ------------------------------------------------------------------------- *)
(* Discrete valuation rings. (ANT/dedekind_struct.ml)                        *)
(* ------------------------------------------------------------------------- *)

(* The same for a complete discrete valuation ring with uniformizer p.       *)
let CBDE_DVR_SQUARE_DISCRIMINANT = prove
 (`!(R:B ring) (p:B) (s:B) (n:B).
        DVR R /\ ring_irreducible R p /\
        adically_complete R (ideal_generated R {p}) /\
        ring_unit R s /\ ring_divides R p n
        ==> ?z. z IN ring_carrier R /\
                ring_sub R (ring_mul R s s)
                           (ring_mul R (ring_of_num R 4) n) =
                ring_mul R z z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDE_LOCAL_SQUARE_DISCRIMINANT THEN
  EXISTS_TAC `ideal_generated R {p:B}` THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[DVR];
    ASM_MESON_TAC[RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL; DVR]]);;

(* A nonzero element is not divisible by all powers of the uniformizer.      *)
let CBDE_DVR_POW_NOT_DIVIDES = prove
 (`!(R:B ring) (p:B) (x:B).
        DVR R /\ ring_irreducible R p /\
        x IN ring_carrier R /\ ~(x = ring_0 R)
        ==> ?n. ~ring_divides R (ring_pow R p n) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `x:B`] DVR_IRREDUCIBLE_UNIT_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  EXISTS_TAC `1 + n` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R) /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (R:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `1`; `n:num`; `u:B`]
    RING_DIVIDES_POW_REGULAR_CANCEL) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; RING_UNIT_IN_CARRIER; RING_POW_1;
               RING_DIVIDES_UNIT]);;

(* ------------------------------------------------------------------------- *)
(* Integer powers of a uniformizer in the field of fractions.                *)
(* (ANT/dedekind_valuation.ml or FLT/bruhat_tits_local.ml)                   *)
(* ------------------------------------------------------------------------- *)

let CBDE_UNIFORMIZER_IN_UNIT_GROUP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> h p IN group_carrier(unit_group K)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER]);;

let CBDE_ZPOW_CARRIER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> !k. group_zpow (unit_group K) (h p) k IN ring_carrier K /\
                ~(group_zpow (unit_group K) (h p) k = ring_0 K) /\
                ring_unit K (group_zpow (unit_group K) (h p) k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `k:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

let CBDE_ZPOW_ADD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> !k l. group_zpow (unit_group K) (h p) (k + l) =
                  ring_mul K (group_zpow (unit_group K) (h p) k)
                             (group_zpow (unit_group K) (h p) l)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group K:A group`; `(h:B->A) p`; `k:int`; `l:int`]
    GROUP_ZPOW_ADD) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CBDE_UNIFORMIZER_IN_UNIT_GROUP THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[UNIT_GROUP]]);;

let CBDE_ZPOW_NUM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> !m. group_zpow (unit_group K) (h p) (&m) = h(ring_pow R p m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  REWRITE_TAC[GROUP_NPOW; UNIT_GROUP_POW] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_POW; RING_IRREDUCIBLE_IN_CARRIER]);;

let CBDE_ZPOW_POW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> !k n. ring_pow K (group_zpow (unit_group K) (h p) k) n =
                  group_zpow (unit_group K) (h p) (&n * k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ring_pow; INT_MUL_LZERO; GROUP_ZPOW_0; UNIT_GROUP];
    SUBGOAL_THEN `&(SUC n) * k:int = k + &n * k` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[ring_pow]]]);;

(* The valuation: a unit times a power of the uniformizer determines the     *)
(* exponent.                                                                 *)
let CBDE_UNIT_ZPOW_UNIQUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (v:B) (k:int) (l:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_unit R u /\ ring_unit R v /\
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) =
        ring_mul K (h v) (group_zpow (unit_group K) (h p) l)
        ==> k = l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `k:int`]
    DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `v:B`; `l:int`]
    DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* A ring homomorphism of fields commutes with integer powers of units.      *)
let CBDE_RING_HOMOMORPHISM_ZPOW = prove
 (`!(K:A ring) (K':C ring) (f:A->C) x k.
        ring_homomorphism(K,K') f /\ x IN group_carrier(unit_group K)
        ==> f(group_zpow (unit_group K) x k) =
            group_zpow (unit_group K') (f x) k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `k:int`] o
    MATCH_MP GROUP_HOMOMORPHISM_ZPOW o
    MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two by two matrices. (Library/matrix_groups.ml)                           *)
(* ------------------------------------------------------------------------- *)

(* The trace of a + c m (the determinant is                                  *)
(* RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2 of lattice_unit_orbital.ml).      *)
let CBDE_MATRIX_TRACE_SCALAR_ADD_SCALAR_MUL_2 = prove
 (`!(k:A ring) (a:A) (c:A) (m:A^2^2).
        a IN ring_carrier k /\ c IN ring_carrier k /\ ring_matrix k m
        ==> ring_matrix_trace k
              (ring_matrix_add k (ring_matrix_scalar k a)
                 (ring_matrix_mul k (ring_matrix_scalar k c) m)) =
            ring_add k (ring_add k a a)
                       (ring_mul k c (ring_matrix_trace k m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN
   `ring_matrix k (ring_matrix_scalar k (c:A):A^2^2) /\
    ring_matrix k (ring_matrix_scalar k (a:A):A^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_ADD; RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_2;
               RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  cbde_ring_tac[]);;

(* (a d) (b m) = (a b) (d m) for scalars a, b.                               *)
let CBDE_MATRIX_SCALAR_MUL_MUL_2 = prove
 (`!(k:A ring) (a:A) (b:A) (d:A^2^2) (m:A^2^2).
        a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_matrix k d /\ ring_matrix k m
        ==> ring_matrix_mul k
              (ring_matrix_mul k (ring_matrix_scalar k a) d)
              (ring_matrix_mul k (ring_matrix_scalar k b) m) =
            ring_matrix_mul k (ring_matrix_scalar k (ring_mul k a b))
                              (ring_matrix_mul k d m)`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_MATRIX_2_COMPONENTS))
   [`d:A^2^2`; `m:A^2^2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix k (ring_matrix_scalar k (a:A):A^2^2) /\
    ring_matrix k (ring_matrix_scalar k (b:A):A^2^2) /\
    ring_matrix k (ring_matrix_scalar k (ring_mul k a b:A):A^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
  REPEAT CONJ_TAC THEN cbde_ring_tac[]);;

(* The square of a matrix of trace 0 is a scalar.                            *)
let CBDE_MATRIX_SQUARE_TRACE_ZERO_2 = prove
 (`!(k:A ring) (m:A^2^2).
        ring_matrix k m /\ ring_matrix_trace k m = ring_0 k
        ==> ring_matrix_mul k m m =
            ring_matrix_scalar k (ring_neg k (ring_matrix_det k m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  DISCH_THEN(LABEL_TAC "tr0") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2;
               ARITH] THEN
  REPEAT CONJ_TAC THEN USE_THEN "tr0" MP_TAC THEN cbde_ring_tac[]);;

(* The trace of the square of a matrix.                                      *)
let CBDE_MATRIX_TRACE_SQUARE_2 = prove
 (`!(k:A ring) (m:A^2^2).
        ring_matrix k m
        ==> ring_matrix_trace k (ring_matrix_mul k m m) =
            ring_sub k
              (ring_mul k (ring_matrix_trace k m) (ring_matrix_trace k m))
              (ring_add k (ring_matrix_det k m) (ring_matrix_det k m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN cbde_ring_tac[]);;

(* A matrix is conjugate to the companion matrix of its characteristic       *)
(* polynomial unless its discriminant is a square (matrices over a field).   *)
let CBDE_MAT2_COMPANION_EXPLICIT = prove
 (`!(K:A ring) a b c d.
        field K /\
        a IN ring_carrier K /\ b IN ring_carrier K /\
        c IN ring_carrier K /\ d IN ring_carrier K /\
        ~(?z. z IN ring_carrier K /\
              ring_sub K (ring_pow K (ring_add K a d) 2)
                (ring_mul K (ring_of_num K 4)
                   (ring_sub K (ring_mul K a d) (ring_mul K b c))) =
              ring_mul K z z)
        ==> ?x. x IN group_carrier(general_linear_group K) /\
                ring_matrix_mul K (ring_mat2 a b c d) x =
                ring_matrix_mul K x
                  (ring_mat2 (ring_0 K)
                     (ring_neg K
                        (ring_sub K (ring_mul K a d) (ring_mul K b c)))
                     (ring_1 K) (ring_add K a d))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_neg K (ring_sub K (ring_mul K a d) (ring_mul K b c)):A IN
    ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_MUL]; ALL_TAC] THEN
  ASM_CASES_TAC `c:A = ring_0 K` THENL
   [ASM_CASES_TAC `b:A = ring_0 K` THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      EXISTS_TAC `ring_sub K a d:A` THEN ASM_SIMP_TAC[RING_SUB] THEN
      cbde_ring_tac[];
      EXISTS_TAC `ring_mat2 (ring_0 K) b (ring_1 K) (d:A)` THEN
      SUBGOAL_THEN
       `ring_unit K
         (ring_sub K (ring_mul K (ring_0 K) d) (ring_mul K b (ring_1 K)):A)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL; RING_0; RING_1] THEN
        UNDISCH_TAC `~(b:A = ring_0 K)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
        cbde_ring_tac[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1];
        ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                     RING_SUB; RING_ADD; RING_MUL] THEN
        REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
        cbde_ring_tac[]]];
    EXISTS_TAC `ring_mat2 (ring_1 K) a (ring_0 K) (c:A)` THEN
    SUBGOAL_THEN
     `ring_unit K
       (ring_sub K (ring_mul K (ring_1 K) c) (ring_mul K a (ring_0 K)):A)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL; RING_0; RING_1] THEN
      UNDISCH_TAC `~(c:A = ring_0 K)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
      cbde_ring_tac[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1];
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                   RING_SUB; RING_ADD; RING_MUL] THEN
      REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN
      cbde_ring_tac[]]]);;

let CBDE_MAT2_COMPANION = prove
 (`!(K:A ring) (g:A^2^2).
        field K /\ ring_matrix K g /\
        ~(?z. z IN ring_carrier K /\
              ring_sub K (ring_pow K (ring_matrix_trace K g) 2)
                (ring_mul K (ring_of_num K 4) (ring_matrix_det K g)) =
              ring_mul K z z)
        ==> ?x. x IN group_carrier(general_linear_group K) /\
                ring_matrix_mul K g x =
                ring_matrix_mul K x
                  (ring_mat2 (ring_0 K) (ring_neg K (ring_matrix_det K g))
                             (ring_1 K) (ring_matrix_trace K g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(ISPECL [`K:A ring`; `g:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  GEN_REWRITE_TAC (BINDER_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
   [RING_MAT2_EXPAND] THEN
  MATCH_MP_TAC CBDE_MAT2_COMPANION_EXPLICIT THEN ASM_REWRITE_TAC[]);;

(* Two matrices with the same trace and determinant are conjugate unless     *)
(* the discriminant is a square (matrices over a field).                     *)
let CBDE_MAT2_CONJUGATE_TRACE_DET = prove
 (`!(K:A ring) (g:A^2^2) (m:A^2^2).
        field K /\
        g IN group_carrier(general_linear_group K) /\
        m IN group_carrier(general_linear_group K) /\
        ring_matrix_trace K m = ring_matrix_trace K g /\
        ring_matrix_det K m = ring_matrix_det K g /\
        ~(?z. z IN ring_carrier K /\
              ring_sub K (ring_pow K (ring_matrix_trace K g) 2)
                (ring_mul K (ring_of_num K 4) (ring_matrix_det K g)) =
              ring_mul K z z)
        ==> ?x. x IN group_carrier(general_linear_group K) /\
                group_mul (general_linear_group K)
                  (group_inv (general_linear_group K) x)
                  (group_mul (general_linear_group K) g x) = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix K (g:A^2^2) /\ ring_matrix K (m:A^2^2) /\
    ring_unit K (ring_matrix_det K g)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `g:A^2^2`] CBDE_MAT2_COMPANION) THEN
  MP_TAC(ISPECL [`K:A ring`; `m:A^2^2`] CBDE_MAT2_COMPANION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A^2^2` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `cm:A^2^2 =
    ring_mat2 (ring_0 K) (ring_neg K (ring_matrix_det K (g:A^2^2)))
              (ring_1 K) (ring_matrix_trace K g)` THEN
  SUBGOAL_THEN `(cm:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                RING_MATRIX_TRACE_CARRIER] THEN
    SIMP_TAC[RING_NEG; RING_MATRIX_DET] THEN
    SUBGOAL_THEN
     `ring_sub K (ring_mul K (ring_0 K) (ring_matrix_trace K (g:A^2^2)))
                 (ring_mul K (ring_neg K (ring_matrix_det K g)) (ring_1 K)) =
      ring_matrix_det K g`
    SUBST1_TAC THENL
     [cbde_ring_tac[RING_MATRIX_DET; RING_MATRIX_TRACE_CARRIER];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `group_mul (general_linear_group K) (x:A^2^2)
              (group_inv (general_linear_group K) y)` THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
  MATCH_MP_TAC CBDE_GROUP_CONJUGATE_VIA THEN
  EXISTS_TAC `cm:A^2^2` THEN ASM_REWRITE_TAC[cbde_gl_mul]);;

(* ------------------------------------------------------------------------- *)
(* The anisotropy clause of the count theorems: a matrix over a discrete     *)
(* valuation ring whose characteristic polynomial has no root modulo p has   *)
(* no eigenvector modulo p. (FLT/lattice_unit_orbital.ml)                    *)
(* ------------------------------------------------------------------------- *)

let CBDE_ANISOTROPIC_OF_NO_ROOT = prove
 (`!(R:B ring) (p:B) (Y0:B^2^2).
        DVR R /\ ring_irreducible R p /\ ring_matrix R Y0 /\
        (!x. x IN ring_carrier R
             ==> ~ring_divides R p
                   (ring_add R
                     (ring_sub R (ring_mul R x x)
                                 (ring_mul R (ring_matrix_trace R Y0) x))
                     (ring_matrix_det R Y0)))
        ==> !(t:B->bool) (v:(B->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
              ring_vector (quotient_ring R (ideal_generated R {p})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y0) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {p}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "noroot")))) THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[DVR];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN
      EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_ring R (ideal_generated R {p:B})` THEN
  ABBREV_TAC `cs = ring_coset R (ideal_generated R {p:B})` THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun ex -> MP_TAC(MATCH_MP ex th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`Q:(B->bool)ring`; `ring_matrix_map (cs:B->B->bool) (Y0:B^2^2)`;
    `(cs:B->B->bool) x`] RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q) ==> F`) THEN CONJ_TAC THENL
   [EXISTS_TAC `v:(B->bool)^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `Q:(B->bool)ring`; `cs:B->B->bool`; `Y0:B^2^2`]
    RING_MATRIX_TRACE_MAP) THEN
  MP_TAC(ISPECL [`R:B ring`; `Q:(B->bool)ring`; `cs:B->B->bool`; `Y0:B^2^2`]
    RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_add Q
      (ring_sub Q (ring_mul Q ((cs:B->B->bool) x) (cs x))
                  (ring_mul Q (cs(ring_matrix_trace R (Y0:B^2^2))) (cs x)))
      (cs(ring_matrix_det R Y0)) =
    cs(ring_add R
        (ring_sub R (ring_mul R x x) (ring_mul R (ring_matrix_trace R Y0) x))
        (ring_matrix_det R Y0))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC
     [ISPECL [`R:B ring`; `Q:(B->bool)ring`; `cs:B->B->bool`]
        RING_HOMOMORPHISM_ADD;
      ISPECL [`R:B ring`; `Q:(B->bool)ring`; `cs:B->B->bool`]
        RING_HOMOMORPHISM_SUB;
      ISPECL [`R:B ring`; `Q:(B->bool)ring`; `cs:B->B->bool`]
        RING_HOMOMORPHISM_MUL;
      RING_ADD; RING_SUB; RING_MUL; RING_MATRIX_DET;
      RING_MATRIX_TRACE_CARRIER];
    ALL_TAC] THEN
  DISCH_TAC THEN REMOVE_THEN "noroot" (MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_MATRIX_DET;
               RING_MATRIX_TRACE_CARRIER]);;

(* ========================================================================= *)
(* E1: the normal form of an elliptic element.                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The loop. For a monic quadratic X^2 - t0 X + e0 over a complete discrete  *)
(* valuation ring, with e0 a unit and nonsquare discriminant, a state        *)
(* (e,u,sg,nu) records the substitution X = u + p^e Z:                       *)
(*   t0 = 2 u + p^e sg,  e0 = u^2 + u p^e sg + p^(2e) nu,                    *)
(* so that the quadratic becomes p^(2e) (Z^2 - sg Z + nu), and the           *)
(* discriminant p^(2e) (sg^2 - 4 nu). One step: if Z^2 - sg Z + nu has no    *)
(* root modulo p, stop (anisotropic); if a is a root, shift u by p^e a; then *)
(* p divides the new sg (else the discriminant is a square, by Hensel), and  *)
(* either the new nu is p times a unit (Eisenstein: stop) or it is divisible *)
(* by p^2 and e can be increased. The discriminant bounds e.                 *)
(* ------------------------------------------------------------------------- *)

let CBDE_ELLIPTIC_LOOP_STEP = prove
 (`!(R:B ring) (p:B) (t0:B) (e0:B) (e:num) (u:B) (sg:B) (nu:B).
        DVR R /\ ring_irreducible R p /\
        adically_complete R (ideal_generated R {p}) /\
        t0 IN ring_carrier R /\ ring_unit R e0 /\
        ~(?z. z IN ring_carrier R /\
              ring_sub R (ring_mul R t0 t0)
                         (ring_mul R (ring_of_num R 4) e0) =
              ring_mul R z z) /\
        ring_unit R u /\ sg IN ring_carrier R /\ nu IN ring_carrier R /\
        ring_add R (ring_add R u u) (ring_mul R (ring_pow R p e) sg) = t0 /\
        ring_add R (ring_mul R u u)
          (ring_add R (ring_mul R (ring_mul R u (ring_pow R p e)) sg)
             (ring_mul R (ring_mul R (ring_pow R p e) (ring_pow R p e)) nu)) =
        e0
        ==> (?u e sg nu.
               ring_unit R u /\ sg IN ring_carrier R /\
               nu IN ring_carrier R /\
               ring_add R (ring_add R u u)
                          (ring_mul R (ring_pow R p e) sg) = t0 /\
               ring_add R (ring_mul R u u)
                 (ring_add R (ring_mul R (ring_mul R u (ring_pow R p e)) sg)
                    (ring_mul R
                       (ring_mul R (ring_pow R p e) (ring_pow R p e)) nu)) =
               e0 /\
               ((!x. x IN ring_carrier R
                     ==> ~ring_divides R p
                           (ring_add R
                              (ring_sub R (ring_mul R x x) (ring_mul R sg x))
                              nu)) \/
                ring_divides R p sg /\
                (?w. ring_unit R w /\ nu = ring_mul R p w))) \/
            (?u sg nu.
               ring_unit R u /\ sg IN ring_carrier R /\
               nu IN ring_carrier R /\
               ring_add R (ring_add R u u)
                          (ring_mul R (ring_pow R p (e + 1)) sg) = t0 /\
               ring_add R (ring_mul R u u)
                 (ring_add R
                    (ring_mul R (ring_mul R u (ring_pow R p (e + 1))) sg)
                    (ring_mul R
                       (ring_mul R (ring_pow R p (e + 1))
                                   (ring_pow R p (e + 1))) nu)) =
               e0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nsq")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eq1")
        (LABEL_TAC "eq2"))))))))))) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R /\ (e0:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC `q:B = ring_pow R p e` THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier R` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ASM_CASES_TAC
   `!x:B. x IN ring_carrier R
          ==> ~ring_divides R p
                (ring_add R (ring_sub R (ring_mul R x x) (ring_mul R sg x))
                            nu)`
  THENL
   [DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`u:B`; `e:num`; `sg:B`; `nu:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `u1:B = ring_add R u (ring_mul R q a)` THEN
  ABBREV_TAC `sg1:B = ring_sub R sg (ring_add R a a)` THEN
  ABBREV_TAC
   `nu1:B = ring_add R (ring_sub R (ring_mul R a a) (ring_mul R sg a)) nu` THEN
  SUBGOAL_THEN
   `(u1:B) IN ring_carrier R /\ (sg1:B) IN ring_carrier R /\
    (nu1:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u1"; "sg1"; "nu1"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_add R u1 u1) (ring_mul R q sg1) = (t0:B)`
  (LABEL_TAC "eq1n") THENL
   [MAP_EVERY EXPAND_TAC ["u1"; "sg1"] THEN
    USE_THEN "eq1" MP_TAC THEN cbde_ring_tac[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add R (ring_mul R u1 u1)
      (ring_add R (ring_mul R (ring_mul R u1 q) sg1)
                  (ring_mul R (ring_mul R q q) nu1)) = (e0:B)`
  (LABEL_TAC "eq2n") THENL
   [MAP_EVERY EXPAND_TAC ["u1"; "sg1"; "nu1"] THEN
    USE_THEN "eq2" MP_TAC THEN cbde_ring_tac[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit R (u1:B)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `u1:B`]
      DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_divides R (p:B) e0` MP_TAC THENL
     [USE_THEN "eq2n" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_SIMP_TAC[RING_MUL]]];
      ASM_SIMP_TAC[RING_DIVIDES_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R (p:B) sg1` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit R (sg1:B)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `p:B`; `sg1:B`]
        DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `sg1:B`; `nu1:B`]
      CBDE_DVR_SQUARE_DISCRIMINANT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sq"))) THEN
    REMOVE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mul R q z:B` THEN ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "sq" MP_TAC THEN USE_THEN "eq2n" MP_TAC THEN
    USE_THEN "eq1n" MP_TAC THEN cbde_ring_tac[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n2:B. n2 IN ring_carrier R /\ ring_mul R p n2 = nu1`
  (X_CHOOSE_THEN `n2:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nu1eq")))
  THENL
   [UNDISCH_TAC `ring_divides R (p:B) nu1` THEN
    REWRITE_TAC[ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_unit R (n2:B)` THENL
   [DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`u1:B`; `e:num`; `sg1:B`; `nu1:B`] THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `n2:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n3:B. n3 IN ring_carrier R /\ ring_mul R p n3 = n2`
  (X_CHOOSE_THEN `n3:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "n2eq")))
  THENL
   [MP_TAC(ISPECL [`R:B ring`; `p:B`; `n2:B`]
      DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?s2:B. s2 IN ring_carrier R /\ ring_mul R p s2 = sg1`
  (X_CHOOSE_THEN `s2:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sg1eq")))
  THENL
   [UNDISCH_TAC `ring_divides R (p:B) sg1` THEN
    REWRITE_TAC[ring_divides] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`u1:B`; `s2:B`; `n3:B`] THEN
  ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN CONJ_TAC THENL
   [USE_THEN "sg1eq" MP_TAC THEN USE_THEN "eq1n" MP_TAC THEN
    cbde_ring_tac[];
    USE_THEN "n2eq" MP_TAC THEN USE_THEN "nu1eq" MP_TAC THEN
    USE_THEN "sg1eq" MP_TAC THEN USE_THEN "eq2n" MP_TAC THEN
    cbde_ring_tac[]]);;

let CBDE_ELLIPTIC_LOOP = prove
 (`!(R:B ring) (p:B) (t0:B) (e0:B).
        DVR R /\ ring_irreducible R p /\
        adically_complete R (ideal_generated R {p}) /\
        t0 IN ring_carrier R /\ ring_unit R e0 /\
        ~(?z. z IN ring_carrier R /\
              ring_sub R (ring_mul R t0 t0)
                         (ring_mul R (ring_of_num R 4) e0) =
              ring_mul R z z)
        ==> ?u e sg nu.
               ring_unit R u /\ sg IN ring_carrier R /\
               nu IN ring_carrier R /\
               ring_add R (ring_add R u u)
                          (ring_mul R (ring_pow R p e) sg) = t0 /\
               ring_add R (ring_mul R u u)
                 (ring_add R (ring_mul R (ring_mul R u (ring_pow R p e)) sg)
                    (ring_mul R
                       (ring_mul R (ring_pow R p e) (ring_pow R p e)) nu)) =
               e0 /\
               ((!x. x IN ring_carrier R
                     ==> ~ring_divides R p
                           (ring_add R
                              (ring_sub R (ring_mul R x x) (ring_mul R sg x))
                              nu)) \/
                ring_divides R p sg /\
                (?w. ring_unit R w /\ nu = ring_mul R p w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nsq")))))) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ (e0:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* The discriminant is not zero, so some power of p does not divide it.   *)
  SUBGOAL_THEN
   `~(ring_sub R (ring_mul R t0 t0) (ring_mul R (ring_of_num R 4) e0) =
      ring_0 R:B)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_0 R:B` THEN ASM_SIMP_TAC[RING_0; RING_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `p:B`;
    `ring_sub R (ring_mul R t0 t0) (ring_mul R (ring_of_num R 4) e0):B`]
   CBDE_DVR_POW_NOT_DIVIDES) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "ndiv")) THEN
  (* Every stage is reached, or the loop has stopped before.                 *)
  SUBGOAL_THEN
   `!e. (?u e sg nu.
               ring_unit R u /\ sg IN ring_carrier R /\
               nu IN ring_carrier R /\
               ring_add R (ring_add R u u)
                          (ring_mul R (ring_pow R p e) sg) = (t0:B) /\
               ring_add R (ring_mul R u u)
                 (ring_add R (ring_mul R (ring_mul R u (ring_pow R p e)) sg)
                    (ring_mul R
                       (ring_mul R (ring_pow R p e) (ring_pow R p e)) nu)) =
               e0 /\
               ((!x. x IN ring_carrier R
                     ==> ~ring_divides R p
                           (ring_add R
                              (ring_sub R (ring_mul R x x) (ring_mul R sg x))
                              nu)) \/
                ring_divides R p sg /\
                (?w. ring_unit R w /\ nu = ring_mul R p w))) \/
        (?u sg nu.
               ring_unit R u /\ sg IN ring_carrier R /\
               nu IN ring_carrier R /\
               ring_add R (ring_add R u u)
                          (ring_mul R (ring_pow R p e) sg) = t0 /\
               ring_add R (ring_mul R u u)
                 (ring_add R (ring_mul R (ring_mul R u (ring_pow R p e)) sg)
                    (ring_mul R
                       (ring_mul R (ring_pow R p e) (ring_pow R p e)) nu)) =
               e0)`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`ring_1 R:B`; `ring_sub R t0 (ring_add R (ring_1 R) (ring_1 R)):B`;
        `ring_add R (ring_sub R (ring_1 R) t0) e0:B`] THEN
      ASM_SIMP_TAC[RING_UNIT_1; RING_SUB; RING_ADD; RING_1; RING_POW_0] THEN
      CONJ_TAC THEN cbde_ring_tac[];
      FIRST_X_ASSUM(DISJ_CASES_THEN2
       (fun th -> DISJ1_TAC THEN ACCEPT_TAC th) MP_TAC) THEN
      DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `sg:B`
       (X_CHOOSE_THEN `nu:B` STRIP_ASSUME_TAC))) THEN
      REWRITE_TAC[ADD1] THEN MATCH_MP_TAC CBDE_ELLIPTIC_LOOP_STEP THEN
      MAP_EVERY EXISTS_TAC [`u:B`; `sg:B`; `nu:B`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `sg:B` (X_CHOOSE_THEN `nu:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eq1")
      (LABEL_TAC "eq2")))))))) THEN
  REMOVE_THEN "ndiv" MP_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  ABBREV_TAC `q:B = ring_pow R p n` THEN
  SUBGOAL_THEN `(q:B) IN ring_carrier R /\ (u:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_POW; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM] THEN
  EXISTS_TAC
   `ring_mul R q
     (ring_sub R (ring_mul R sg sg) (ring_mul R (ring_of_num R 4) nu)):B` THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM] THEN
  USE_THEN "eq2" MP_TAC THEN USE_THEN "eq1" MP_TAC THEN cbde_ring_tac[]);;

(* ------------------------------------------------------------------------- *)
(* Scaling: trace t and determinant d of an elliptic element are             *)
(* (h p)^k (h t0) and (h p)^(2k) (h e0) with t0, e0 in R and e0 a unit, or   *)
(* e0 = p w, w a unit, and p | t0; and t0^2 - 4 e0 is not a square in R.     *)
(* ------------------------------------------------------------------------- *)

let CBDE_ELLIPTIC_SCALE =
  let zadd = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDE_ZPOW_ADD
  and znum = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDE_ZPOW_NUM
  and h0 = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_0
  and hmul = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_MUL
  and hsub = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_SUB
  and hnum = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
               RING_HOMOMORPHISM_RING_OF_NUM in
  prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (t:A) (d:A).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        adically_complete R (ideal_generated R {p}) /\
        t IN ring_carrier K /\ d IN ring_carrier K /\ ~(d = ring_0 K) /\
        ~(?z. z IN ring_carrier K /\
              ring_sub K (ring_pow K t 2) (ring_mul K (ring_of_num K 4) d) =
              ring_mul K z z)
        ==> ?k t0 e0.
              t0 IN ring_carrier R /\ e0 IN ring_carrier R /\
              ring_mul K (group_zpow (unit_group K) (h p) k) (h t0) = t /\
              ring_mul K (ring_pow K (group_zpow (unit_group K) (h p) k) 2)
                         (h e0) = d /\
              ~(?z. z IN ring_carrier R /\
                    ring_sub R (ring_mul R t0 t0)
                               (ring_mul R (ring_of_num R 4) e0) =
                    ring_mul R z z) /\
              (ring_unit R e0 \/
               ring_divides R p t0 /\
               (?w. ring_unit R w /\ e0 = ring_mul R p w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nsq")))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~ring_unit R p`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* The determinant. *)
  SUBGOAL_THEN
   `?k e0. e0 IN ring_carrier R /\
           ring_mul K
             (ring_pow K (group_zpow (unit_group K) ((h:B->A) p) k) 2)
             (h e0) = d /\
           (ring_unit R e0 \/ ?w. ring_unit R w /\ ring_mul R p w = e0)`
  (X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `e0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "deq")
      (LABEL_TAC "shape"))))) THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `d:A`]
      DVR_UNIT_ZPOW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:B` (X_CHOOSE_THEN `m:int`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    MP_TAC(SPEC `m:int` CBDE_INT_PARITY_CASES) THEN
    DISCH_THEN(X_CHOOSE_THEN `k:int` (DISJ_CASES_THEN SUBST1_TAC)) THEN
    EXISTS_TAC `k:int` THENL
     [EXISTS_TAC `u0:B` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[zadd] THEN cbde_ring_tac[];
      EXISTS_TAC `ring_mul R p u0:B` THEN ASM_SIMP_TAC[RING_MUL] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[zadd; znum; RING_POW_1; hmul] THEN cbde_ring_tac[];
        DISJ2_TAC THEN EXISTS_TAC `u0:B` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  (* The trace. *)
  SUBGOAL_THEN
   `?t0:B. t0 IN ring_carrier R /\
           ring_mul K (group_zpow (unit_group K) ((h:B->A) p) k) (h t0) = t`
  (X_CHOOSE_THEN `t0:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "teq")))
  THENL
   [ASM_CASES_TAC `t:A = ring_0 K` THENL
     [EXISTS_TAC `ring_0 R:B` THEN ASM_REWRITE_TAC[RING_0] THEN
      ASM_SIMP_TAC[h0; RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `t:A`]
      DVR_UNIT_ZPOW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `l:int`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tval")))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    DISJ_CASES_TAC(SPECL [`k:int`; `l:int`] CBDE_INT_LE_CASES_NUM) THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
      EXISTS_TAC `ring_mul R u1 (ring_pow R p j):B` THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      ASM_SIMP_TAC[zadd; znum; hmul; RING_POW] THEN cbde_ring_tac[];
      FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
      REMOVE_THEN "nsq" MP_TAC THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
      ABBREV_TAC `q:B = ring_pow R p j` THEN
      SUBGOAL_THEN `(q:B) IN ring_carrier R` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      (* carriers of the nested products, for the simplifier *)
      SUBGOAL_THEN
       `ring_mul R (ring_mul R q q) e0:B IN ring_carrier R`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul R p (ring_mul R p (ring_mul R (ring_mul R q q) e0)):B IN
        ring_carrier R`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`R:B ring`; `p:B`; `u1:B`;
        `ring_mul R p (ring_mul R p (ring_mul R (ring_mul R q q) e0)):B`]
       CBDE_DVR_SQUARE_DISCRIMINANT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
        ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_MUL];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sq"))) THEN
      EXISTS_TAC
       `ring_mul K (group_zpow (unit_group K) ((h:B->A) p) l) (h(r:B))` THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      REMOVE_THEN "deq" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "sq" (MP_TAC o AP_TERM `h:B->A`) THEN
      ASM_SIMP_TAC[zadd; znum; RING_POW_1; hsub; hmul; hnum; RING_MUL;
                   RING_OF_NUM] THEN
      cbde_ring_tac[]];
    ALL_TAC] THEN
  (* The discriminant is not a square in R. *)
  SUBGOAL_THEN
   `~(?z:B. z IN ring_carrier R /\
            ring_sub R (ring_mul R t0 t0) (ring_mul R (ring_of_num R 4) e0) =
            ring_mul R z z)`
  (LABEL_TAC "nsqR") THENL
   [DISCH_THEN(X_CHOOSE_THEN `r:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o AP_TERM `h:B->A`))) THEN
    ASM_SIMP_TAC[hsub; hmul; hnum; RING_MUL; RING_OF_NUM] THEN
    DISCH_THEN(LABEL_TAC "img") THEN
    REMOVE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_mul K (group_zpow (unit_group K) ((h:B->A) p) k) (h(r:B))` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    REMOVE_THEN "teq" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "deq" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "img" MP_TAC THEN cbde_ring_tac[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `t0:B`; `e0:B`] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "shape"
   (DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th]) MP_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0eq"))) THEN
  DISJ2_TAC THEN CONJ_TAC THENL
   [ALL_TAC; EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit R (t0:B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `p:B`; `t0:B`]
      DVR_NONUNIT_DIVISIBLE_IRREDUCIBLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `p:B`; `t0:B`; `e0:B`]
    CBDE_DVR_SQUARE_DISCRIMINANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "e0eq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_UNIT_IN_CARRIER];
    REMOVE_THEN "nsqR" (fun th -> REWRITE_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* An elliptic element is conjugate to (h p)^k (h c) for every matrix c over *)
(* R with the right trace and determinant.                                   *)
(* ------------------------------------------------------------------------- *)

let CBDE_NORMAL_FORM_CONJUGATE =
  let tracemap = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
                   RING_MATRIX_TRACE_MAP
  and detmap = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
                 RING_MATRIX_DET_MAP in
  prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (g:A^2^2) (k:int) (c:B^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        g IN group_carrier(general_linear_group K) /\
        ~(?a. a IN ring_carrier K /\
              ring_sub K (ring_pow K (ring_matrix_trace K g) 2)
                (ring_mul K (ring_of_num K 4) (ring_matrix_det K g)) =
              ring_mul K a a) /\
        ring_matrix R c /\
        ring_mul K (group_zpow (unit_group K) (h p) k)
                   (h(ring_matrix_trace R c)) =
        ring_matrix_trace K g /\
        ring_mul K (ring_pow K (group_zpow (unit_group K) (h p) k) 2)
                   (h(ring_matrix_det R c)) =
        ring_matrix_det K g
        ==> ?x. x IN group_carrier(general_linear_group K) /\
                group_mul (general_linear_group K)
                  (group_inv (general_linear_group K) x)
                  (group_mul (general_linear_group K) g x) =
                ring_matrix_mul K
                  (ring_matrix_scalar K (group_zpow (unit_group K) (h p) k))
                  (ring_matrix_map h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix K (ring_matrix_map (h:B->A) (c:B^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix K (g:A^2^2) /\ ring_unit K (ring_matrix_det K g)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC CBDE_MAT2_CONJUGATE_TRACE_DET THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_MUL] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_SCALAR_MUL; RING_MATRIX_DET_SCALAR_MUL;
               DIMINDEX_2; tracemap; detmap]);;

(* ------------------------------------------------------------------------- *)
(* E1 with the valuation of the determinant in each case.                    *)
(* ------------------------------------------------------------------------- *)

let CBDE_ELLIPTIC_NORMAL_FORM =
  let zadd = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDE_ZPOW_ADD
  and znum = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDE_ZPOW_NUM
  and hmul = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
               RING_HOMOMORPHISM_MUL in
  prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (g:A^2^2).
     DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
     FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
     adically_complete R (ideal_generated R {p}) /\
     g IN group_carrier(general_linear_group K) /\
     ~(?a. a IN ring_carrier K /\
           ring_sub K (ring_pow K (ring_matrix_trace K g) 2)
             (ring_mul K (ring_of_num K 4) (ring_matrix_det K g)) =
           ring_mul K a a)
     ==> ?x k (c:B^2^2).
           x IN group_carrier(general_linear_group K) /\
           group_mul (general_linear_group K)
             (group_inv (general_linear_group K) x)
             (group_mul (general_linear_group K) g x) =
           ring_matrix_mul K
             (ring_matrix_scalar K (group_zpow (unit_group K) (h p) k))
             (ring_matrix_map h c) /\
           ((?u Y e. c IN group_carrier(general_linear_group R) /\
                     ring_unit R u /\ ring_matrix R Y /\
                     c = ring_matrix_add R (ring_matrix_scalar R u)
                           (ring_matrix_mul R
                              (ring_matrix_scalar R (ring_pow R p e)) Y) /\
                     (!(t:B->bool) (v:(B->bool)^2).
                         t IN ring_carrier
                               (quotient_ring R (ideal_generated R {p})) /\
                         ring_vector
                           (quotient_ring R (ideal_generated R {p})) v /\
                         ring_matrix_vector_mul
                           (quotient_ring R (ideal_generated R {p}))
                           (ring_matrix_map
                              (ring_coset R (ideal_generated R {p})) Y) v =
                         (lambda i. ring_mul
                                      (quotient_ring R
                                         (ideal_generated R {p})) t (v$i))
                         ==> v = lambda i.
                                   ring_0 (quotient_ring R
                                             (ideal_generated R {p})))) /\
            (?v. ring_unit R v /\
                 ring_matrix_det K g =
                 ring_mul K (h v)
                   (group_zpow (unit_group K) (h p) (k + k))) \/
            (?u Y e w. c IN group_carrier(general_linear_group R) /\
                       ring_unit R u /\ ring_matrix R Y /\
                       c = ring_matrix_add R (ring_matrix_scalar R u)
                             (ring_matrix_mul R
                                (ring_matrix_scalar R (ring_pow R p e)) Y) /\
                       ring_unit R w /\
                       ring_matrix_det R Y = ring_mul R p w /\
                       ring_divides R p (ring_matrix_trace R Y)) /\
            (?v. ring_unit R v /\
                 ring_matrix_det K g =
                 ring_mul K (h v)
                   (group_zpow (unit_group K) (h p) (k + k))) \/
            (?w. ring_matrix R c /\ ring_unit R w /\
                 ring_matrix_det R c = ring_mul R p w /\
                 ring_divides R p (ring_matrix_trace R c)) /\
            (?v. ring_unit R v /\
                 ring_matrix_det K g =
                 ring_mul K (h v)
                   (group_zpow (unit_group K) (h p) ((k + k) + &1))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "nsq"))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IRREDUCIBLE_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix K (g:A^2^2) /\ ring_unit K (ring_matrix_det K g)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det K (g:A^2^2) = ring_0 K)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit K (ring_matrix_det K (g:A^2^2))` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_matrix_trace K (g:A^2^2)`; `ring_matrix_det K (g:A^2^2)`]
   CBDE_ELLIPTIC_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:int` (X_CHOOSE_THEN `t0:B`
   (X_CHOOSE_THEN `e0:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 (LABEL_TAC "dt")
      (CONJUNCTS_THEN2 (LABEL_TAC "nsqR") (LABEL_TAC "shape"))))))))) THEN
  REMOVE_THEN "shape" (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
   [(* e0 a unit: the loop *)
    MP_TAC(ISPECL [`R:B ring`; `p:B`; `t0:B`; `e0:B`] CBDE_ELLIPTIC_LOOP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `e:num`
     (X_CHOOSE_THEN `sg:B` (X_CHOOSE_THEN `nu:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eq1")
        (CONJUNCTS_THEN2 (LABEL_TAC "eq2") (LABEL_TAC "alt")))))))))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ABBREV_TAC
     `Y0:B^2^2 = ring_mat2 (ring_0 R) (ring_neg R nu) (ring_1 R) (sg:B)` THEN
    SUBGOAL_THEN `ring_matrix R (Y0:B^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "Y0" THEN
      ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_trace R (Y0:B^2^2) = sg` ASSUME_TAC THENL
     [EXPAND_TAC "Y0" THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_0; RING_ADD_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det R (Y0:B^2^2) = nu` ASSUME_TAC THENL
     [EXPAND_TAC "Y0" THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG] THEN
      cbde_ring_tac[];
      ALL_TAC] THEN
    ABBREV_TAC
     `c:B^2^2 =
      ring_matrix_add R (ring_matrix_scalar R u)
        (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p e))
                           (Y0:B^2^2))` THEN
    SUBGOAL_THEN `ring_matrix R (c:B^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_trace R (c:B^2^2) = t0` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[CBDE_MATRIX_TRACE_SCALAR_ADD_SCALAR_MUL_2; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det R (c:B^2^2) = e0` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2; RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:B^2^2) IN group_carrier(general_linear_group R)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`; `k:int`;
      `c:B^2^2`] CBDE_NORMAL_FORM_CONJUGATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`x:A^2^2`; `k:int`; `c:B^2^2`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `?v:B. ring_unit R v /\
            ring_matrix_det K (g:A^2^2) =
            ring_mul K ((h:B->A) v)
              (group_zpow (unit_group K) (h p) (k + k))`
    ASSUME_TAC THENL
     [EXISTS_TAC `e0:B` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "dt" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[zadd] THEN cbde_ring_tac[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    REMOVE_THEN "alt" (DISJ_CASES_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THENL
     [DISJ1_TAC THEN CONJ_TAC THENL
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MAP_EVERY EXISTS_TAC [`u:B`; `Y0:B^2^2`; `e:num`] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDE_ANISOTROPIC_OF_NO_ROOT THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN DISJ1_TAC THEN CONJ_TAC THENL
       [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
      MAP_EVERY EXISTS_TAC [`u:B`; `Y0:B^2^2`; `e:num`; `w:B`] THEN
      ASM_REWRITE_TAC[]];
    (* e0 = p w with w a unit, and p divides t0: the companion matrix *)
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `w:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0eq" o SYM)))) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ABBREV_TAC
     `c:B^2^2 = ring_mat2 (ring_0 R) (ring_neg R e0) (ring_1 R) (t0:B)` THEN
    SUBGOAL_THEN `ring_matrix R (c:B^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1; RING_NEG];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_trace R (c:B^2^2) = t0` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_0; RING_ADD_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det R (c:B^2^2) = e0` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_NEG] THEN
      cbde_ring_tac[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `g:A^2^2`; `k:int`;
      `c:B^2^2`] CBDE_NORMAL_FORM_CONJUGATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`x:A^2^2`; `k:int`; `c:B^2^2`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
     [EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "dt" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "e0eq" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[zadd; znum; RING_POW_1; hmul] THEN cbde_ring_tac[]]]);;

(* ========================================================================= *)
(* The tree: counts of fixed vertices under scalars and conjugation.         *)
(* (FLT/lattice_orbital.ml, lattice_twisted_count.ml)                        *)
(* ========================================================================= *)

(* The second iterate (ITER_2 of 4CT/general.ml, a file not loaded here).    *)
let CBDE_ITER_2 = prove
 (`!(f:A->A) x. ITER 2 f x = f(f x)`,
  REWRITE_TAC[TWO; ONE; ITER]);;

(* A map that is the identity on K acts trivially on the vertices.           *)
let CBDE_LATTICE_VERTEX_GAL_ACTION_FIXING = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) x.
        (!y. y IN ring_carrier K ==> f y = y) /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_gal_action f x = x`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LATTICE_VERTEX_GAL_ACTION_I] THEN
  REWRITE_TAC[lattice_vertex_gal_action] THEN
  MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      FULL_LATTICE_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `x:(A^2->bool)->bool`] LATTICE_VERTICES_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
  DISCH_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `v:A^2` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; I_THM]);;

(* Scalars do not change the twisted fixed set.                              *)
let CBDE_TWISTED_FIXED_VERTEX_SET_SCALAR_MUL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (a:A) (d:A^2^2).
        ring_homomorphism(R,K) h /\ lattice_integral_aut ((R,K),h) (f,g) /\
        ring_unit K a /\ d IN group_carrier(general_linear_group K)
        ==> twisted_fixed_vertex_set (R,K) h
              (ring_matrix_mul K (ring_matrix_scalar K a) d) f =
            twisted_fixed_vertex_set (R,K) h d f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_TWISTED_FIXED_VERTEX_SET] THEN
  X_GEN_TAC `x:(A^2->bool)->bool` THEN
  ASM_CASES_TAC `(x:(A^2->bool)->bool) IN lattice_vertices (R,K) (h:B->A)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[lattice_vertex_twisted_action] THEN
  SUBGOAL_THEN
   `lattice_vertex_gal_action (f:A->A) x IN lattice_vertices (R,K) (h:B->A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y = lattice_vertex_gal_action (f:A->A) x` THEN
  SUBGOAL_THEN
   `lattice_vertex_action K (ring_matrix_mul K (ring_matrix_scalar K a) d) y =
    lattice_vertex_action K (d:A^2^2) (y:(A^2->bool)->bool)`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `ring_matrix_scalar K (a:A):A^2^2`;
    `d:A^2^2`; `y:(A^2->bool)->bool`] LATTICE_VERTEX_ACTION_MUL) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `a:A`;
    `lattice_vertex_action K (d:A^2^2) (y:(A^2->bool)->bool)`]
   LATTICE_VERTEX_ACTION_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

let CBDE_TWISTED_UNIT_ORBITAL_COUNT_SCALAR_MUL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (a:A) (d:A^2^2).
        ring_homomorphism(R,K) h /\ lattice_integral_aut ((R,K),h) (f,g) /\
        ring_unit K a /\ d IN group_carrier(general_linear_group K)
        ==> twisted_unit_orbital_count (R,K) h
              (ring_matrix_mul K (ring_matrix_scalar K a) d) f =
            twisted_unit_orbital_count (R,K) h d f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[twisted_unit_orbital_count] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`; `a:A`; `d:A^2^2`]
   CBDE_TWISTED_FIXED_VERTEX_SET_SCALAR_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let CBDE_UNIT_ORBITAL_COUNT_SCALAR_MUL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (a:A) (c:A^2^2).
        ring_homomorphism(R,K) h /\ ring_unit K a /\
        c IN group_carrier(general_linear_group K)
        ==> unit_orbital_count (R,K) h
              (ring_matrix_mul K (ring_matrix_scalar K a) c) =
            unit_orbital_count (R,K) h c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `I:A->A`; `I:B->B`; `a:A`; `c:A^2^2`]
   CBDE_TWISTED_UNIT_ORBITAL_COUNT_SCALAR_MUL) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; TWISTED_UNIT_ORBITAL_COUNT_I]);;

(* Twisted conjugation, in the form with the operations of the group.        *)
let CBDE_TWISTED_UNIT_ORBITAL_COUNT_CONJ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (x:A^2^2) (d:A^2^2).
        ring_homomorphism(R,K) h /\ lattice_integral_aut ((R,K),h) (f,g) /\
        x IN group_carrier(general_linear_group K) /\
        d IN group_carrier(general_linear_group K)
        ==> twisted_unit_orbital_count (R,K) h
              (group_mul (general_linear_group K)
                 (group_inv (general_linear_group K) x)
                 (group_mul (general_linear_group K) d
                    (ring_matrix_map f x))) f =
            twisted_unit_orbital_count (R,K) h d f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(K,K) (f:A->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A))
                   (f:A->A,g:B->B)` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`; `x:A^2^2`;
    `d:A^2^2`] TWISTED_UNIT_ORBITAL_COUNT_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[cbde_gl_mul; cbde_gl_inv] THEN
  MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
  REWRITE_TAC[RING_MATRIX_INV] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP];
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `K:A ring` THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]]);;

let CBDE_UNIT_ORBITAL_COUNT_CONJ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (x:A^2^2) (c:A^2^2).
        ring_homomorphism(R,K) h /\
        x IN group_carrier(general_linear_group K) /\
        c IN group_carrier(general_linear_group K)
        ==> unit_orbital_count (R,K) h
              (group_mul (general_linear_group K)
                 (group_inv (general_linear_group K) x)
                 (group_mul (general_linear_group K) c x)) =
            unit_orbital_count (R,K) h c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `I:A->A`; `I:B->B`; `x:A^2^2`;
    `c:A^2^2`] CBDE_TWISTED_UNIT_ORBITAL_COUNT_CONJ) THEN
  ASM_REWRITE_TAC[LATTICE_INTEGRAL_AUT_I; TWISTED_UNIT_ORBITAL_COUNT_I] THEN
  SUBGOAL_THEN `ring_matrix_map (I:A->A) (x:A^2^2) = x` SUBST1_TAC THENL
   [REWRITE_TAC[I_DEF; RING_MATRIX_MAP_ID]; REWRITE_TAC[]]);;

(* A count that is not zero: the fixed set is finite and not empty.          *)
let CBDE_UNIT_ORBITAL_COUNT_NONZERO = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (c:A^2^2).
        ~(unit_orbital_count (R,K) h c = 0)
        ==> FINITE(fixed_vertex_set (R,K) h c) /\
            ~(fixed_vertex_set (R,K) h c = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unit_orbital_count] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[CARD_EQ_0]);;

let CBDE_TWISTED_UNIT_ORBITAL_COUNT_NONZERO = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (d:A^2^2) (f:A->A).
        ~(twisted_unit_orbital_count (R,K) h d f = 0)
        ==> FINITE(twisted_fixed_vertex_set (R,K) h d f) /\
            ~(twisted_fixed_vertex_set (R,K) h d f = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_unit_orbital_count] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[CARD_EQ_0]);;

(* ========================================================================= *)
(* E3: an elliptic element fixes a finite nonempty set of vertices or        *)
(* exchanges the ends of an edge, according to the parity of the valuation   *)
(* of its determinant.                                                       *)
(* ========================================================================= *)

(* Even valuation: the count of fixed vertices is not zero.                  *)
let CBDE_ELLIPTIC_COUNT_NONZERO_EVEN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (c:A^2^2) u k.
     DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
     FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
     adically_complete R (ideal_generated R {p}) /\
     c IN group_carrier(general_linear_group K) /\
     ~(?a. a IN ring_carrier K /\
           ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
             (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) =
           ring_mul K a a) /\
     ring_unit R u /\
     ring_matrix_det K c =
     ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
     (&2:int) divides k
     ==> ~(unit_orbital_count (R,K) h c = 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "vdet" o SYM)
        (LABEL_TAC "even")))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`]
    CBDE_ELLIPTIC_NORMAL_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` (X_CHOOSE_THEN `k1:int`
   (X_CHOOSE_THEN `c0:B^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "conj")
      MP_TAC))))) THEN
  (* The count of c is that of h c0 as soon as c0 is in GL2(R). *)
  SUBGOAL_THEN
   `(c0:B^2^2) IN group_carrier(general_linear_group R)
    ==> unit_orbital_count (R,K) (h:B->A) (c:A^2^2) =
        unit_orbital_count (R,K) h (ring_matrix_map h c0)`
  (LABEL_TAC "count") THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:A^2^2`; `c:A^2^2`]
      CBDE_UNIT_ORBITAL_COUNT_CONJ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC CBDE_UNIT_ORBITAL_COUNT_SCALAR_MUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `c0:B^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (MP_TAC o CONJUNCT1)
   (DISJ_CASES_THEN2 (MP_TAC o CONJUNCT1) (MP_TAC o CONJUNCT2))) THENL
   [(* anisotropic *)
    DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `Y0:B^2^2`
     (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) THEN
    REMOVE_THEN "count" (fun th ->
      SUBST1_TAC(MATCH_MP th
        (ASSUME `(c0:B^2^2) IN group_carrier(general_linear_group R)`))) THEN
    MATCH_MP_TAC UNIT_ORBITAL_COUNT_NONZERO_ANISOTROPIC THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `e:num`; `u1:B`; `Y0:B^2^2`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* Eisenstein *)
    DISCH_THEN(X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `Y0:B^2^2`
     (X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))) THEN
    REMOVE_THEN "count" (fun th ->
      SUBST1_TAC(MATCH_MP th
        (ASSUME `(c0:B^2^2) IN group_carrier(general_linear_group R)`))) THEN
    MATCH_MP_TAC UNIT_ORBITAL_COUNT_NONZERO_EISENSTEIN THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `e:num`; `u1:B`; `Y0:B^2^2`; `w:B`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    (* odd valuation: excluded *)
    DISCH_THEN(X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REMOVE_THEN "vdet" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `v:B`; `k:int`;
      `(k1 + k1) + &1:int`] CBDE_UNIT_ZPOW_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    REMOVE_THEN "even" MP_TAC THEN
    REWRITE_TAC[CBDE_INT_NOT_2_DIVIDES_DOUBLE_SUC]]);;

(* Odd valuation: the square is scalar, or elliptic of even valuation; so    *)
(* it fixes a vertex, and the element fixes a vertex or exchanges the ends   *)
(* of an edge; a fixed vertex would make the valuation even.                 *)
let CBDE_ELLIPTIC_SWAP_ODD =
  let zadd = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDE_ZPOW_ADD
  and hmul = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
               RING_HOMOMORPHISM_MUL in
  prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (c:A^2^2) u k.
     DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
     FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
     adically_complete R (ideal_generated R {p}) /\
     c IN group_carrier(general_linear_group K) /\
     ~(?a. a IN ring_carrier K /\
           ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
             (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) =
           ring_mul K a a) /\
     ring_unit R u /\
     ring_matrix_det K c =
     ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
     ~((&2:int) divides k)
     ==> ?x0 x1. x0 IN lattice_vertices (R,K) h /\
                 x1 IN lattice_vertices (R,K) h /\
                 lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                 ~(x0 = x1) /\
                 lattice_vertex_action K c x0 = x1 /\
                 lattice_vertex_action K c x1 = x0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "vdet" o SYM)
        (LABEL_TAC "odd")))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix K (c:A^2^2) /\ ring_unit K (ring_matrix_det K c)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det K (c:A^2^2) = ring_0 K)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit K (ring_matrix_det K (c:A^2^2))` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (c:A^2^2) c IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group K:(A^2^2)group`; `c:A^2^2`;
                   `c:A^2^2`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[cbde_gl_mul];
    ALL_TAC] THEN
  (* A vertex fixed by the square. *)
  SUBGOAL_THEN
   `?y. y IN lattice_vertices (R,K) (h:B->A) /\
        lattice_vertex_action K (ring_matrix_mul K (c:A^2^2) c) y = y`
  (X_CHOOSE_THEN `y:(A^2->bool)->bool` STRIP_ASSUME_TAC) THENL
   [ASM_CASES_TAC `ring_matrix_trace K (c:A^2^2) = ring_0 K` THENL
     [EXISTS_TAC `standard_lattice_vertex (R:B ring,K:A ring) (h:B->A)` THEN
      ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      MP_TAC(ISPECL [`K:A ring`; `c:A^2^2`]
        CBDE_MATRIX_SQUARE_TRACE_ZERO_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`;
        `ring_neg K (ring_matrix_det K (c:A^2^2))`;
        `standard_lattice_vertex (R:B ring,K:A ring) (h:B->A)`]
       LATTICE_VERTEX_ACTION_SCALAR) THEN
      ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                   FIELD_UNIT; RING_NEG; RING_NEG_EQ_0; RING_MATRIX_DET];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `ring_matrix_mul K (c:A^2^2) c`; `ring_mul R u u:B`; `k + k:int`]
     CBDE_ELLIPTIC_COUNT_NONZERO_EVEN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_MUL; RING_MATRIX_DET_MUL;
                   CBDE_MATRIX_TRACE_SQUARE_2] THEN
      REWRITE_TAC[CBDE_INT_2_DIVIDES_DOUBLE] THEN
      REPEAT CONJ_TAC THENL
       [(* the discriminant of the square *)
        DISCH_THEN(X_CHOOSE_THEN `b:A`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sq"))) THEN
        REMOVE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
        EXISTS_TAC
         `ring_mul K b (ring_inv K (ring_matrix_trace K (c:A^2^2))):A` THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MATRIX_TRACE_CARRIER] THEN
        MP_TAC(ISPECL [`K:A ring`; `ring_matrix_trace K (c:A^2^2)`]
          FIELD_MUL_RINV) THEN
        ASM_REWRITE_TAC[RING_MATRIX_TRACE_CARRIER] THEN
        REMOVE_THEN "sq" MP_TAC THEN
        cbde_ring_tac[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET];
        (* the determinant of the square *)
        REMOVE_THEN "vdet" (SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[zadd; hmul] THEN cbde_ring_tac[];
        EXISTS_TAC `k:int` THEN REFL_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CBDE_UNIT_ORBITAL_COUNT_NONZERO) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_FIXED_VERTEX_SET] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`; `2`]
    LATTICE_VERTEX_ACTION_FIXED_OR_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH; CBDE_ITER_2] THEN DISJ1_TAC THEN
    EXISTS_TAC `y:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `c:A^2^2`; `c:A^2^2`;
      `y:(A^2->bool)->bool`] LATTICE_VERTEX_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `z:(A^2->bool)->bool`) THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`; `k:int`; `u:B`]
   LATTICE_VERTEX_ORBITAL_PARITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(A^2->bool)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;

(* The statement E3. *)
let GL2_ELLIPTIC_FIXED_OR_SWAP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (c:A^2^2) u k.
     DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
     FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
     adically_complete R (ideal_generated R {p}) /\
     c IN group_carrier(general_linear_group K) /\
     ~(?a. a IN ring_carrier K /\
           ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
             (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) =
           ring_mul K a a) /\
     ring_unit R u /\
     ring_matrix_det K c =
     ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
     ==> ((&2:int) divides k
          ==> FINITE(fixed_vertex_set (R,K) h c) /\
              ~(fixed_vertex_set (R,K) h c = {})) /\
         (~((&2:int) divides k)
          ==> (?x0 x1. x0 IN lattice_vertices (R,K) h /\
                       x1 IN lattice_vertices (R,K) h /\
                       lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                       ~(x0 = x1) /\
                       lattice_vertex_action K c x0 = x1 /\
                       lattice_vertex_action K c x1 = x0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC CBDE_UNIT_ORBITAL_COUNT_NONZERO THEN
    MATCH_MP_TAC CBDE_ELLIPTIC_COUNT_NONZERO_EVEN THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `u:B`; `k:int`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CBDE_ELLIPTIC_SWAP_ODD THEN
    MAP_EVERY EXISTS_TAC [`u:B`; `k:int`] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* E0: the valuation of the determinant of a norm.                           *)
(* ========================================================================= *)

(* An integral automorphism that fixes the uniformizer fixes its integer     *)
(* powers.                                                                   *)
let CBDE_INTEGRAL_AUT_FIXES_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p
        ==> !k. f(group_zpow (unit_group K) (h p) k) =
                group_zpow (unit_group K) (h p) k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
  SUBGOAL_THEN `ring_homomorphism(K,K) (f:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `f:A->A`; `(h:B->A) p`; `k:int`]
    CBDE_RING_HOMOMORPHISM_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDE_UNIFORMIZER_IN_UNIT_GROUP THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

(* The determinant of the twisted norm of d is a unit times the n-th power   *)
(* of the power of the uniformizer in the determinant of d.                  *)
let CBDE_SIGMA_NORM_POW_DET =
  let zadd = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDE_ZPOW_ADD
  and h1 = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_1
  and hmul = ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_MUL
  and fmul = ISPECL [`K:A ring`; `K:A ring`; `f:A->A`] RING_HOMOMORPHISM_MUL
  and fdet = ISPECL [`K:A ring`; `K:A ring`; `f:A->A`] RING_MATRIX_DET_MAP in
  prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (d:A^2^2) u k n.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        d IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K d =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
        ==> ?w. ring_unit R w /\
                ring_matrix_det K
                  (sigma_norm_pow (general_linear_group K)
                     (ring_matrix_map f) n d) =
                ring_mul K (h w)
                  (group_zpow (unit_group K) (h p) (&n * k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vdet")))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,K) (f:A->A) /\ ring_homomorphism(R,R) (g:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (g:B->B) x IN ring_carrier R`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`]
    CBDE_INTEGRAL_AUT_FIXES_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_matrix K (d:A^2^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_matrix K
         (sigma_norm_pow (general_linear_group K) (ring_matrix_map f) m
            (d:A^2^2))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[sigma_norm_pow; cbde_gl_mul; cbde_gl_id; RING_MATRIX_1;
                RING_MATRIX_MUL];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_1 R:B` THEN
    REWRITE_TAC[sigma_norm_pow; cbde_gl_id; RING_MATRIX_DET_1; RING_UNIT_1;
                INT_MUL_LZERO; GROUP_ZPOW_0; UNIT_GROUP] THEN
    ASM_SIMP_TAC[h1; RING_MUL_LID; RING_1];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul R u ((g:B->B) w):B` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[sigma_norm_pow; cbde_gl_mul] THEN
  SUBGOAL_THEN `&(SUC n) * k:int = k + &n * k` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix K
     (ring_matrix_map (f:A->A)
       (sigma_norm_pow (general_linear_group K) (ring_matrix_map f) n
          (d:A^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `K:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MUL; fdet] THEN
  ASM_SIMP_TAC[fmul; hmul; zadd] THEN
  cbde_ring_tac[]);;

(* The statement E0. *)
let UNRAMIFIED_NORM_DET_VALUATION = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2)
    (d:C^2^2) u kc u' k.
     unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
       p n /\
     c IN group_carrier(general_linear_group K) /\ ring_unit R u /\
     ring_matrix_det K c =
     ring_mul K (h u) (group_zpow (unit_group K) (h p) kc) /\
     d IN group_carrier(general_linear_group K') /\ ring_unit R' u' /\
     ring_matrix_det K' d =
     ring_mul K' (h' u') (group_zpow (unit_group K') (h' (j' p)) k) /\
     sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
     ring_matrix_map j c
     ==> kc = &n * k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unramified_cyclic_dvr_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "vc") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vd")
       (LABEL_TAC "norm")))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ (u:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_IRREDUCIBLE_IN_CARRIER;
      MATCH_MP_TAC RING_UNIT_IN_CARRIER] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`; `s':D->D`;
    `d:C^2^2`; `u':D`; `k:int`; `n:num`] CBDE_SIGMA_NORM_POW_DET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "norm" SUBST1_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `w:D` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `ring_matrix_det K' (ring_matrix_map (j:A->C) (c:A^2^2)) =
    ring_mul K' ((h':D->C) ((j':B->D) u))
      (group_zpow (unit_group K') (h' (j' p)) kc)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `c:A^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `(h:B->A) p`; `kc:int`]
      CBDE_RING_HOMOMORPHISM_ZPOW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDE_UNIFORMIZER_IN_UNIT_GROUP THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(LABEL_TAC "jz")] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
      CBDE_ZPOW_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
                   RING_HOMOMORPHISM_MUL;
                 ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `u:B`]
                   RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit R' ((j':B->D) u)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `(j':B->D) u`;
    `w:D`; `kc:int`; `&n * k:int`] CBDE_UNIT_ZPOW_UNIQUE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* E4: the twisted count at even valuation (the unit).                       *)
(* ========================================================================= *)

(* The count of a conjugate of a scalar multiple.                            *)
let CBDE_UNIT_ORBITAL_COUNT_NORMAL_FORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (x:A^2^2) (c:A^2^2) (m:A^2^2) (a:A).
        ring_homomorphism(R,K) h /\
        x IN group_carrier(general_linear_group K) /\
        c IN group_carrier(general_linear_group K) /\
        m IN group_carrier(general_linear_group K) /\
        ring_unit K a /\
        group_mul (general_linear_group K)
          (group_inv (general_linear_group K) x)
          (group_mul (general_linear_group K) c x) =
        ring_matrix_mul K (ring_matrix_scalar K a) m
        ==> unit_orbital_count (R,K) h c = unit_orbital_count (R,K) h m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `x:A^2^2`; `c:A^2^2`]
    CBDE_UNIT_ORBITAL_COUNT_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CBDE_UNIT_ORBITAL_COUNT_SCALAR_MUL THEN
  ASM_REWRITE_TAC[]);;

(* The twisted norm of a scalar multiple, for a scalar fixed by the          *)
(* automorphism.                                                             *)
let CBDE_SIGMA_NORM_POW_SCALAR_MUL =
  let fmapmul = ISPECL [`K:A ring`; `K:A ring`; `f:A->A`] RING_MATRIX_MAP_MUL
  and fmapscalar = ISPECL [`K:A ring`; `K:A ring`; `f:A->A`]
                     RING_MATRIX_MAP_SCALAR
  and fpow = ISPECL [`K:A ring`; `K:A ring`; `f:A->A`]
               RING_HOMOMORPHISM_POW in
  prove
 (`!(K:A ring) (f:A->A) (a:A) (d:A^2^2) n.
        ring_homomorphism(K,K) f /\ a IN ring_carrier K /\ f a = a /\
        ring_matrix K d
        ==> sigma_norm_pow (general_linear_group K) (ring_matrix_map f) n
              (ring_matrix_mul K (ring_matrix_scalar K a) d) =
            ring_matrix_mul K (ring_matrix_scalar K (ring_pow K a n))
              (sigma_norm_pow (general_linear_group K) (ring_matrix_map f) n
                 d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ring_matrix K
         (sigma_norm_pow (general_linear_group K) (ring_matrix_map f) m
            (d:A^2^2))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[sigma_norm_pow; cbde_gl_mul; cbde_gl_id; RING_MATRIX_1;
                RING_MATRIX_MUL];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[sigma_norm_pow; cbde_gl_id; ring_pow;
                RING_MATRIX_SCALAR_1] THEN
    SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[sigma_norm_pow; cbde_gl_mul; ring_pow] THEN
  SUBGOAL_THEN
   `ring_matrix K
     (ring_matrix_map (f:A->A)
       (sigma_norm_pow (general_linear_group K) (ring_matrix_map f) n
          (d:A^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `K:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[fmapmul; fmapscalar; fpow; RING_MATRIX_SCALAR; RING_POW] THEN
  MATCH_MP_TAC CBDE_MATRIX_SCALAR_MUL_MUL_2 THEN
  ASM_SIMP_TAC[RING_POW]);;

(* Transport: if c is conjugate by x to (h p)^(n k2) m, and d has norm the   *)
(* image of c, then (h' p')^(-k2) (j x)^-1 d (j x) has norm EQUAL to the     *)
(* image of m, and the same twisted count as d.                              *)
let CBDE_TWISTED_COUNT_TRANSPORT =
  let jmmul = ISPECL [`K:A ring`; `K':C ring`; `j:A->C`] RING_MATRIX_MAP_MUL
  and jmscalar = ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
                   RING_MATRIX_MAP_SCALAR
  and jminv = ISPECL [`K:A ring`; `K':C ring`; `j:A->C`] RING_MATRIX_MAP_INV
  and zadd' = ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
                CBDE_ZPOW_ADD
  and zpow' = ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
                CBDE_ZPOW_POW in
  prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2)
    (d:C^2^2) (x:A^2^2) (m:A^2^2) k2.
     unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
       p n /\
     c IN group_carrier(general_linear_group K) /\
     d IN group_carrier(general_linear_group K') /\
     sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
     ring_matrix_map j c /\
     x IN group_carrier(general_linear_group K) /\
     m IN group_carrier(general_linear_group K) /\
     group_mul (general_linear_group K)
       (group_inv (general_linear_group K) x)
       (group_mul (general_linear_group K) c x) =
     ring_matrix_mul K
       (ring_matrix_scalar K (group_zpow (unit_group K) (h p) (&n * k2))) m
     ==> ?e. e IN group_carrier(general_linear_group K') /\
             sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n
               e =
             ring_matrix_map j m /\
             twisted_unit_orbital_count (R',K') h' e s =
             twisted_unit_orbital_count (R',K') h' d s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unramified_cyclic_dvr_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "norm") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "conj" o REWRITE_RULE[cbde_gl_mul; cbde_gl_inv]))))))) THEN
  (* The homomorphisms. *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[lattice_integral_hom] o
    MATCH_MP LATTICE_INTEGRAL_AUT_IMP_HOM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IRREDUCIBLE_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The automorphism fixes the image of K. *)
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
   LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Integer powers of the two uniformizers. *)
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. (j:A->C) (group_zpow (unit_group K) ((h:B->A) p) i) =
        group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) i`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `(h:B->A) p`; `i:int`]
      CBDE_RING_HOMOMORPHISM_ZPOW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDE_UNIFORMIZER_IN_UNIT_GROUP THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`; `s':D->D`]
   CBDE_INTEGRAL_AUT_FIXES_ZPOW) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  (* The matrices. *)
  SUBGOAL_THEN
   `ring_matrix K (c:A^2^2) /\ ring_matrix K (x:A^2^2) /\
    ring_matrix K (m:A^2^2) /\ ring_matrix K' (d:C^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (x:A^2^2) IN
    group_carrier(general_linear_group K') /\
    ring_matrix K' (ring_matrix_map (j:A->C) (m:A^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `x:A^2^2`]
        RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `K:A ring` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The image of the conjugation equation. *)
  REMOVE_THEN "conj"
   (MP_TAC o AP_TERM `(ring_matrix_map (j:A->C)):A^2^2->C^2^2`) THEN
  ASM_SIMP_TAC[jmmul; jminv; jmscalar; RING_MATRIX_INV; RING_MATRIX_MUL;
               RING_MATRIX_SCALAR] THEN
  ABBREV_TAC `P:C^2^2 = ring_matrix_map (j:A->C) (x:A^2^2)` THEN
  DISCH_THEN(LABEL_TAC "jconj") THEN
  SUBGOAL_THEN `ring_matrix_map (s:C->C) (P:C^2^2) = P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ITER n (ring_matrix_map (s:C->C)) (P:C^2^2) = P`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ITER_FIXPOINT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (general_linear_group K':(C^2^2)group,general_linear_group K')
     (ring_matrix_map (s:C->C))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d1:C^2^2 =
    ring_matrix_mul K' (ring_matrix_inv K' P)
                       (ring_matrix_mul K' (d:C^2^2) P)` THEN
  SUBGOAL_THEN `(d1:C^2^2) IN group_carrier(general_linear_group K')`
  ASSUME_TAC THENL
   [EXPAND_TAC "d1" THEN REWRITE_TAC[GSYM cbde_gl_mul; GSYM cbde_gl_inv] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  (* The norm of d1. *)
  MP_TAC(ISPECL
   [`general_linear_group K':(C^2^2)group`;
    `(ring_matrix_map (s:C->C)):C^2^2->C^2^2`;
    `n:num`; `P:C^2^2`; `d:C^2^2`] SIGMA_NORM_POW_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[cbde_gl_mul; cbde_gl_inv] THEN
  DISCH_THEN(LABEL_TAC "nd1") THEN
  (* The scalar. *)
  SUBGOAL_THEN
   `group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) (--k2) IN
    ring_carrier K' /\
    ring_unit K'
      (group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) (--k2)) /\
    (s:C->C) (group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) (--k2)) =
    group_zpow (unit_group K') (h' (j' p)) (--k2) /\
    ring_pow K' (group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) (--k2))
             n =
    group_zpow (unit_group K') (h' (j' p)) (&n * --k2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[zpow']; ALL_TAC] THEN
  ABBREV_TAC
   `b:C = group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) (--k2)` THEN
  EXISTS_TAC `ring_matrix_mul K' (ring_matrix_scalar K' (b:C)) d1:C^2^2` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`general_linear_group K':(C^2^2)group`;
      `ring_matrix_scalar K' (b:C):C^2^2`; `d1:C^2^2`] GROUP_MUL) THEN
    ASM_SIMP_TAC[cbde_gl_mul; RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    MP_TAC(ISPECL [`K':C ring`; `s:C->C`; `b:C`; `d1:C^2^2`; `n:num`]
      CBDE_SIGMA_NORM_POW_SCALAR_MUL) THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_MATRIX_SCALAR_MUL; GSYM zadd'] THEN
    SUBGOAL_THEN `&n * --k2 + &n * k2:int = &0` SUBST1_TAC THENL
     [INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GROUP_ZPOW_0; UNIT_GROUP; RING_MATRIX_SCALAR_1] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID];
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `P:C^2^2`;
      `d:C^2^2`] CBDE_TWISTED_UNIT_ORBITAL_COUNT_CONJ) THEN
    ASM_REWRITE_TAC[cbde_gl_mul; cbde_gl_inv] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `b:C`;
      `d1:C^2^2`] CBDE_TWISTED_UNIT_ORBITAL_COUNT_SCALAR_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* The statement E4. *)
let UNRAMIFIED_TWISTED_FIXED_COUNT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2)
    (d:C^2^2) u' k.
     unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
       p n /\
     c IN group_carrier(general_linear_group K) /\
     ~(?a. a IN ring_carrier K /\
           ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
             (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) =
           ring_mul K a a) /\
     d IN group_carrier(general_linear_group K') /\ ring_unit R' u' /\
     ring_matrix_det K' d =
     ring_mul K' (h' u') (group_zpow (unit_group K') (h' (j' p)) k) /\
     sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
     ring_matrix_map j c /\
     (&2:int) divides k
     ==> FINITE(twisted_fixed_vertex_set (R',K') h' d s) /\
         ~(twisted_fixed_vertex_set (R',K') h' d s = {}) /\
         twisted_unit_orbital_count (R',K') h' d s =
         unit_orbital_count (R,K) h c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "in") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nsq") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vd")
     (CONJUNCTS_THEN2 (LABEL_TAC "norm") (LABEL_TAC "even")))))))) THEN
  USE_THEN "in" (STRIP_ASSUME_TAC o
    REWRITE_RULE[unramified_cyclic_dvr_extension]) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDE_ZPOW_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* k = k2 + k2 *)
  USE_THEN "even" (X_CHOOSE_THEN `k2:int` SUBST_ALL_TAC o
    REWRITE_RULE[CBDE_INT_2_DIVIDES_DOUBLE]) THEN
  (* The normal form of c. *)
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`]
    CBDE_ELLIPTIC_NORMAL_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A^2^2` (X_CHOOSE_THEN `k1:int`
   (X_CHOOSE_THEN `c0:B^2^2`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "conj")
      MP_TAC))))) THEN
  (* What the two cases of even valuation have in common. *)
  SUBGOAL_THEN
   `(c0:B^2^2) IN group_carrier(general_linear_group R) /\
    (?v. ring_unit R v /\
         ring_matrix_det K (c:A^2^2) =
         ring_mul K ((h:B->A) v)
           (group_zpow (unit_group K) (h p) (k1 + k1))) /\
    (!e. e IN group_carrier(general_linear_group K') /\
         sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n e =
         ring_matrix_map (j:A->C) (ring_matrix_map h c0)
         ==> twisted_unit_orbital_count (R':D ring,K') (h':D->C) e s =
             unit_orbital_count (R,K) h (ring_matrix_map h c0)) /\
    ~(unit_orbital_count (R,K) h (ring_matrix_map h c0) = 0)
    ==> FINITE(twisted_fixed_vertex_set (R',K') h' (d:C^2^2) s) /\
        ~(twisted_fixed_vertex_set (R',K') h' d s = {}) /\
        twisted_unit_orbital_count (R',K') h' d s =
        unit_orbital_count (R,K) h c`
  (LABEL_TAC "key") THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `v:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc")))
     (CONJUNCTS_THEN2 (LABEL_TAC "tree") (LABEL_TAC "nz")))) THEN
    (* k1 = n k2 *)
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
      `d:C^2^2`; `v:B`; `k1 + k1:int`; `u':D`; `k2 + k2:int`]
     UNRAMIFIED_NORM_DET_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[INT_ADD_LDISTRIB]) THEN
    DISCH_THEN(SUBST_ALL_TAC o
      MATCH_MP (INT_ARITH `!a b:int. a + a = b + b ==> a = b`)) THEN
    SUBGOAL_THEN
     `ring_matrix_map (h:B->A) (c0:B^2^2) IN
      group_carrier(general_linear_group K)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `c0:B^2^2`]
        RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    (* the two counts *)
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `x:A^2^2`; `c:A^2^2`;
      `ring_matrix_map (h:B->A) (c0:B^2^2)`;
      `group_zpow (unit_group K) ((h:B->A) p) (&n * k2)`]
     CBDE_UNIT_ORBITAL_COUNT_NORMAL_FORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
      `d:C^2^2`; `x:A^2^2`; `ring_matrix_map (h:B->A) (c0:B^2^2)`; `k2:int`]
     CBDE_TWISTED_COUNT_TRANSPORT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:C^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ted")))) THEN
    SUBGOAL_THEN
     `twisted_unit_orbital_count (R':D ring,K':C ring) (h':D->C) d s =
      unit_orbital_count (R,K) (h:B->A) (ring_matrix_map h (c0:B^2^2))`
    ASSUME_TAC THENL
     [REMOVE_THEN "ted" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "tree" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `d:C^2^2`; `s:C->C`]
     CBDE_TWISTED_UNIT_ORBITAL_COUNT_NONZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC (DISJ_CASES_THEN2 MP_TAC
   (MP_TAC o CONJUNCT2))) THENL
   [(* anisotropic *)
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `Y0:B^2^2`
       (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
    REMOVE_THEN "key" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `e':C^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC TWISTED_UNIT_ORBITAL_COUNT_ANISOTROPIC THEN
      MAP_EVERY EXISTS_TAC
       [`p:B`; `j:A->C`; `j':B->D`; `n:num`; `s':D->D`; `e:num`; `u1:B`;
        `Y0:B^2^2`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC UNIT_ORBITAL_COUNT_NONZERO_ANISOTROPIC THEN
      MAP_EVERY EXISTS_TAC [`p:B`; `e:num`; `u1:B`; `Y0:B^2^2`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* Eisenstein *)
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u1:B` (X_CHOOSE_THEN `Y0:B^2^2`
       (X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))))
     ASSUME_TAC) THEN
    REMOVE_THEN "key" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `e':C^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC TWISTED_UNIT_ORBITAL_COUNT_EISENSTEIN THEN
      MAP_EVERY EXISTS_TAC
       [`p:B`; `j:A->C`; `j':B->D`; `n:num`; `s':D->D`; `e:num`; `u1:B`;
        `Y0:B^2^2`; `w:B`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC UNIT_ORBITAL_COUNT_NONZERO_EISENSTEIN THEN
      MAP_EVERY EXISTS_TAC [`p:B`; `e:num`; `u1:B`; `Y0:B^2^2`; `w:B`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    (* odd valuation of det c: excluded by E0 *)
    DISCH_THEN(X_CHOOSE_THEN `v:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc"))) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
      `d:C^2^2`; `v:B`; `(k1 + k1) + &1:int`; `u':D`; `k2 + k2:int`]
     UNRAMIFIED_NORM_DET_VALUATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\i:int. (&2:int) divides i`) THEN
    REWRITE_TAC[CBDE_INT_NOT_2_DIVIDES_DOUBLE_SUC] THEN
    REWRITE_TAC[INT_2_DIVIDES_MUL; INT_2_DIVIDES_ADD]]);;

(* ========================================================================= *)
(* E5: the twisted action at odd valuation exchanges the ends of an edge.    *)
(* ========================================================================= *)

(* The statement E5. The n-th iterate of the twisted action of d is the      *)
(* action of its norm, the image of c; c fixes a vertex of the tree of K or  *)
(* exchanges two, so its square fixes a vertex y; the base change of y is    *)
(* fixed by the 2n-th iterate of the twisted action of d.                    *)
let UNRAMIFIED_TWISTED_SWAP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2)
    (d:C^2^2) u' k.
     unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
       p n /\
     c IN group_carrier(general_linear_group K) /\
     ~(?a. a IN ring_carrier K /\
           ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
             (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) =
           ring_mul K a a) /\
     d IN group_carrier(general_linear_group K') /\ ring_unit R' u' /\
     ring_matrix_det K' d =
     ring_mul K' (h' u') (group_zpow (unit_group K') (h' (j' p)) k) /\
     sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
     ring_matrix_map j c /\
     ~((&2:int) divides k)
     ==> (?x0 x1. x0 IN lattice_vertices (R',K') h' /\
                  x1 IN lattice_vertices (R',K') h' /\
                  lattice_vertex_within (R',K') h' (h' (j' p)) 1 x0 x1 /\
                  ~(x0 = x1) /\
                  lattice_vertex_twisted_action K' d s x0 = x1 /\
                  lattice_vertex_twisted_action K' d s x1 = x0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unramified_cyclic_dvr_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nsq")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "vd") (CONJUNCTS_THEN2 (LABEL_TAC "norm")
       (LABEL_TAC "odd")))))))) THEN
  (* The homomorphisms. *)
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[lattice_integral_hom] o
    MATCH_MP LATTICE_INTEGRAL_AUT_IMP_HOM) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* 0 < n *)
  MP_TAC(ISPECL
   [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`; `n:num`]
   LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  (* The automorphism has order dividing n on K'. *)
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `n:num`]
   LATTICE_INTEGRAL_AUT_ITER_I) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* A vertex of the tree of K fixed by the square of c. *)
  SUBGOAL_THEN
   `?y. y IN lattice_vertices (R,K) (h:B->A) /\
        lattice_vertex_action K (c:A^2^2) (lattice_vertex_action K c y) = y`
  (X_CHOOSE_THEN `y:(A^2->bool)->bool` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `ring_matrix_det K (c:A^2^2)`] DVR_UNIT_ZPOW_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
      UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group K)` THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:B` (X_CHOOSE_THEN `kc:int`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vc")))) THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `c:A^2^2`; `v:B`; `kc:int`]
     GL2_ELLIPTIC_FIXED_OR_SWAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(&2:int) divides kc` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_FIXED_VERTEX_SET] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:(A^2->bool)->bool` STRIP_ASSUME_TAC o
        CONJUNCT2) THEN
      EXISTS_TAC `y:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `y:(A^2->bool)->bool`
       (X_CHOOSE_THEN `y1:(A^2->bool)->bool` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The n-th iterate of the twisted action on the base change of a vertex. *)
  SUBGOAL_THEN
   `!z. z IN lattice_vertices (R,K) (h:B->A)
        ==> ITER n (lattice_vertex_twisted_action K' (d:C^2^2) (s:C->C))
              (vertex_base_change (R':D ring,K') (h':D->C) (j:A->C) z) =
            vertex_base_change (R',K') h' j
              (lattice_vertex_action K (c:A^2^2) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:(A^2->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `z:(A^2->bool)->bool`]
     VERTEX_BASE_CHANGE_IN_LATTICE_VERTICES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `d:C^2^2`; `s:C->C`; `n:num`;
      `vertex_base_change (R':D ring,K':C ring) (h':D->C) (j:A->C)
         (z:(A^2->bool)->bool)`] TWISTED_ACTION_ITER) THEN
    ASM_SIMP_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `ITER n (s:C->C)`;
      `vertex_base_change (R':D ring,K':C ring) (h':D->C) (j:A->C)
         (z:(A^2->bool)->bool)`] CBDE_LATTICE_VERTEX_GAL_ACTION_FIXING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `c:A^2^2`; `z:(A^2->bool)->bool`]
     VERTEX_BASE_CHANGE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  (* The twisted action of d has a fixed vertex or exchanges two. *)
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`; `s':D->D`;
    `d:C^2^2`; `n + n:num`] LATTICE_VERTEX_TWISTED_ACTION_FIXED_OR_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `0 < n` THEN ARITH_TAC; ALL_TAC] THEN
    DISJ1_TAC THEN
    EXISTS_TAC
     `vertex_base_change (R':D ring,K':C ring) (h':D->C) (j:A->C)
        (y:(A^2->bool)->bool)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
        `h':D->C`; `j:A->C`; `j':B->D`; `y:(A^2->bool)->bool`]
       VERTEX_BASE_CHANGE_IN_LATTICE_VERTICES) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM ITER_ADD] THEN
      SUBGOAL_THEN
       `lattice_vertex_action K (c:A^2^2) y IN lattice_vertices (R,K) (h:B->A)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `z:(C^2->bool)->bool`) THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `s:C->C`; `s':D->D`;
    `d:C^2^2`; `k:int`; `u':D`] LATTICE_VERTEX_TWISTED_ORBITAL_PARITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:(C^2->bool)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[]);;


the_interface := cbd_inert_elliptic_saved_interface;;
type_invention_error := cbd_inert_elliptic_saved_tie;;
