(* ========================================================================= *)
(* Langlands-Tunnell at 3: the seed eigensystem over K6 has unit parameters  *)
(* and a divergent sum of squares, and so has every eigensystem over K whose *)
(* formal base change to K6 is the seed. Here L is a number field, Galois    *)
(* over Q0 = subfield_generated L {} with group GL2(Z/3) through e (the      *)
(* hypotheses of LT_DIHEDRAL_FORM), K and K6 are the fixed fields of         *)
(* lt_det_ker L e and lt_quat_h L e, and the seed is eigensystem_map lt_iota *)
(* (lt_lift_trace_seed L e (lt_quat_h L e)): at a prime w of K6 its values   *)
(* are the trace and the determinant of the lift to Z[sqrt(-2)] of e at      *)
(* lt_seed_frob L (lt_quat_h L e) w, the power of the Frobenius element of a *)
(* prime of L above w that lies in lt_quat_h L e.                            *)
(*                                                                           *)
(* PART 1, GENERAL LEMMAS.                                                   *)
(*   SUM_UNBOUNDED_DIFF_FINITE: sums over the finite subsets of              *)
(*     a set stay unbounded when a finite set is removed                     *)
(*   HAS_DIRICHLET_DENSITY_INVERSE_NORM_UNBOUNDED:                           *)
(*     over a set of nonzero primes of positive Dirichlet density the sums   *)
(*     of 1 / N(p) over finite subsets are unbounded                         *)
(*   NUMBER_FIELD_FROBENIUS_INVERSE_NORM_UNBOUNDED,                          *)
(*   NUMBER_FIELD_TOTALLY_SPLIT_INVERSE_NORM_UNBOUNDED: the same for the     *)
(*     primes of a Frobenius class of a Galois extension of number fields,   *)
(*     and for the primes that split completely                              *)
(*   NUMBER_FIELD_FINITE_PRIME_IDEALS_ABOVE_FINITE_Q:                        *)
(*     finitely many primes lie above a finite set of rational primes        *)
(*   NUMBER_FIELD_TOTALLY_SPLIT_TOWER: a prime that                          *)
(*     splits completely in m splits completely in an intermediate field l,  *)
(*     and the primes of l above it split completely in m                    *)
(*                                                                           *)
(* PART 2, A GENERAL STATEMENT OF FLT.                                       *)
(*   FORMAL_BASE_CHANGE_AGREES_PRIME_ABOVE: if the formal                    *)
(*     base change of (N,a,b) from k to l agrees with (N',a',b') away from a *)
(*     finite set, then above every nonzero prime P of k outside a finite    *)
(*     set there is a prime Q of l, outside any given finite set, with       *)
(*     satake_pow r f (a P) (b P) = a' Q and (b P)^f = b' Q, f = f(Q|P)      *)
(*                                                                           *)
(* PART 3, THE SEED.                                                         *)
(*   LTSD_TRIPLE, LTSD_FACTOR_LE_3, LTSD_UNIT_PARAMETERS  three small lemmas *)
(*   LTSD_PRIME_BELOW_UNRAMIFIED  outside a finite set every nonzero prime   *)
(*                          of a subfield of L is the contraction of a prime *)
(*                          of L with ramification index 1 over Z            *)
(*   LTSD_TOWER_FACTS       Q0, K, K6, L: fields, inclusions, L is Galois    *)
(*                          over K and over K6                               *)
(*   LTSD_FROB_ORDER        the order of the Frobenius element of an         *)
(*                          unramified prime Q of L is f(Q|Q0)               *)
(*   LTSD_SEED_FROB_AT_PRIME, LTSD_SEED_FROB_COFINITE  at the prime w of K6  *)
(*                          below Q: lt_seed_frob lies in lt_quat_h L e,     *)
(*                          f(w|Q0) is 1, 2 or 3, and lt_seed_frob = I if    *)
(*                          f(Q|w) = 1                                       *)
(*   LTSD_SEED_COFINITE, LT_SEED_VALUES, LT_SEED_SPLIT  outside a finite set *)
(*                          the seed is (2,1), (-2,1) or (0,1), and (2,1)    *)
(*                          at the primes that split completely in L         *)
(*   LTSD_SPLIT_DIVERGENCE  if a P = 2 at the primes of k that split         *)
(*                          completely in a Galois extension l, outside a    *)
(*                          finite set, the sums of norm(a P)^2 / N(P) are   *)
(*                          unbounded                                        *)
(*   LTSD_BASE_CHANGE_COFINITE, LT_SEED_BASE_CHANGE_SPLIT  a system (N,a,b)  *)
(*                          over K with base change the seed has a P = u + v *)
(*                          and b P = u v with u^24 = v^24 = 1 outside a     *)
(*                          finite set, and (a P,b P) = (2,1) at the primes  *)
(*                          that split completely in L                       *)
(*   G1_SEED_UNITARY, G1_DIVERGENCE, G1_DIVERGENCE_SPLIT                     *)
(*                          the main statements                              *)
(*                                                                           *)
(* Method. The sums of 1 / N(p) are read off from the definition of the      *)
(* Dirichlet density: the Dirichlet series of the set at s > 1 is at least   *)
(* (d / 2) log(1 / (s - 1)) near 1, its partial sums are at most the sums of *)
(* 1 / N(p) over the primes of bounded norm, and the densities are those of  *)
(* ANT/frobenius_density.ml. For the seed, FLT/ltresidual.ml has the         *)
(* facts at a prime Q of L of ramification index 1 over a rational prime     *)
(* (LT_G4_DEGD: the residue degree of the prime w of K6 below Q is           *)
(* lt_rel_deg, and lt_seed_frob at w is a conjugate under lt_quat_h L e of   *)
(* the power of the Frobenius element of Q; LT_G4_REL_DEG3_IN; LT_G4_Q8_LIFT *)
(* for the traces of the lift on the quaternion group; LT_G4_ROOT24). All    *)
(* but finitely many primes of K6 lie below such a Q. If w splits completely *)
(* in L, the Frobenius element of Q has order f(Q|Q0) = f(w|Q0), so the      *)
(* power is the identity and the seed is (2,1). A prime P of K outside a     *)
(* finite set has a prime w of K6 above it at which the base change relation *)
(* holds and the seed is as above; f(w|P) divides f(w|Q0), so it is at most  *)
(* 3, and LT_G4_ROOT24 gives the roots of unity. The primes that split       *)
(* completely in L carry (2,1), and their sums of 1 / N diverge.             *)
(*                                                                           *)
(* Loading: the one needs line below; the file pins the numeral priorities   *)
(* after it and restores the interface at its end. After                     *)
(* FLT/cbd_defs.ml the line loads only between hide_constant "eta" and       *)
(* unhide_constant "eta".                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 24 theorems of this file are kept.  *)

let cbd_seed_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltcentralchar.ml";;
type_invention_error := true;;

let cbd_seed_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. GENERAL LEMMAS.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Sums over the finite subsets of a set: if they are unbounded they stay    *)
(* unbounded when a finite set is removed.                                   *)
(* ------------------------------------------------------------------------- *)

let SUM_UNBOUNDED_DIFF_FINITE = prove
 (`!(f:A->real) s u.
        FINITE u /\ (!b. ?t. FINITE t /\ t SUBSET s /\ b < sum t f)
        ==> !b. ?t. FINITE t /\ t SUBSET s DIFF u /\ b < sum t f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b + sum u (\x:A. abs(f x))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t DIFF u:A->bool` THEN
  ASM_SIMP_TAC[FINITE_DIFF] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(t:A->bool) SUBSET s` THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum (t DIFF u) (f:A->real) = sum t f - sum (t INTER u) f`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`f:A->real`; `t:A->bool`; `t INTER u:A->bool`]
      SUM_DIFF) THEN
    ASM_REWRITE_TAC[INTER_SUBSET] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum (t INTER u) (f:A->real) <= sum u (\x. abs(f x))`
  MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum (t INTER u) (\x:A. abs(f x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_INTER] THEN
      REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_REWRITE_TAC[INTER_SUBSET; REAL_ABS_POS]];
    UNDISCH_TAC `b + sum u (\x:A. abs(f x)) < sum t f` THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A set of nonzero primes of positive Dirichlet density has unbounded sums  *)
(* of 1 / N(p) over its finite subsets.                                      *)
(* For x > 0 small the Dirichlet series at 1 + x is at least (d / 2) log(1 / *)
(* x); a partial sum of it exceeds the bound, and it is at most the sum of 1 *)
(* / N(p) over the primes of the set of norm at most n.                      *)
(* ------------------------------------------------------------------------- *)

let HAS_DIRICHLET_DENSITY_INVERSE_NORM_UNBOUNDED = prove
 (`!(k:A ring) s d.
        number_field k /\
        s SUBSET {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})} /\
        has_dirichlet_density k s d /\ &0 < d
        ==> !b. ?t. FINITE t /\ t SUBSET s /\
                    b < sum t
                         (\P. inv(&(ideal_norm (ring_of_integers k) P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `b:real` THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`]
    NUMBER_FIELD_PRIME_IDEAL_DIRICHLET_SUMMABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "summ")) THEN
  UNDISCH_TAC `has_dirichlet_density (k:A ring) s d` THEN
  REWRITE_TAC[has_dirichlet_density; REALLIM_WITHINREAL; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `d / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim"))) THEN
  SUBGOAL_THEN `?M. &0 < M /\ abs b + &1 <= d / &2 * M`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `&2 * (abs b + &1) / d` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < d` THEN
      SPEC_TAC(`abs b + &1`,`c:real`) THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `?x0. &0 < x0 /\ x0 < dl /\ x0 <= exp(--M)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min (dl / &2) (exp(--M))` THEN
    MP_TAC(SPEC `--M:real` REAL_EXP_POS_LT) THEN
    UNDISCH_TAC `&0 < dl` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `&1 + x0`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `&0 < x0` THEN UNDISCH_TAC `x0 < dl` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&1 + x) - &1 = x`] THEN
  ABBREV_TAC
   `ds = real_infsum (from 1)
          (\m. &(CARD {P | P IN s /\
                           ideal_norm (ring_of_integers k) (P:A->bool) = m}) /
               &m rpow (&1 + x0))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `M <= log(inv x0)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM LOG_EXP] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[GSYM REAL_EXP_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `b < ds` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < log(inv x0)` ASSUME_TAC THENL
     [UNDISCH_TAC `M <= log(inv x0)` THEN UNDISCH_TAC `&0 < M` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `d / &2 < ds / log(inv x0)` MP_TAC THENL
     [UNDISCH_TAC `abs(ds / log(inv x0) - d) < d / &2` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
    SUBGOAL_THEN `d / &2 * M <= d / &2 * log(inv x0)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `abs b + &1 <= d / &2 * M` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "summ" (MP_TAC o SPEC `&1 + x0`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `&0 < x0` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_SUMS_INFSUM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_SERIES_FROM; REALLIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `ds - b`) THEN
  ANTS_TAC THENL [UNDISCH_TAC `b < ds` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (MP_TAC o SPEC `n:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REAL_ARITH `abs(x - y) < y - b ==> b < x`)) THEN
  ABBREV_TAC
   `t = {P:A->bool | P IN s /\
                     ideal_norm (ring_of_integers k) P IN 1..n}` THEN
  SUBGOAL_THEN `FINITE(t:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
           ideal_norm (ring_of_integers k) (P:A->bool) <= n}` THEN
    ASM_SIMP_TAC[NUMBER_FIELD_FINITE_PRIME_IDEALS_BOUNDED_NORM] THEN
    EXPAND_TAC "t" THEN
    UNDISCH_TAC
     `s SUBSET {P | prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0(k:A ring)})}` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    EXISTS_TAC `t:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; MP_TAC th]) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> b < x ==> b < y`) THEN
  MP_TAC(ISPECL
   [`ideal_norm (ring_of_integers (k:A ring))`;
    `\P:A->bool. inv(&(ideal_norm (ring_of_integers k) P))`;
    `t:(A->bool)->bool`; `1..n`] SUM_GROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{x:A->bool | x IN t /\ ideal_norm (ring_of_integers k) x = m} =
    {P | P IN s /\ ideal_norm (ring_of_integers k) P = m}`
  SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `ideal_norm (ring_of_integers k) (P:A->bool) = m` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {P:A->bool | P IN s /\ ideal_norm (ring_of_integers k) P = m}
        (\P. inv(&(ideal_norm (ring_of_integers k) P))) =
    sum {P | P IN s /\ ideal_norm (ring_of_integers k) P = m}
        (\P. inv(&m))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST] THEN REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN UNDISCH_TAC `1 <= m` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m = &m rpow &1`
   (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
  THENL [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  UNDISCH_TAC `&0 < x0` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sums of 1 / N(p) over the primes of a Frobenius class of a Galois     *)
(* extension of number fields are unbounded, and so are those over the       *)
(* primes that split completely.                                             *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_TOTALLY_SPLIT_INVERSE_NORM_UNBOUNDED = prove
 (`!(h:A->B) k l.
        number_field l /\ galois_extension(k,l) h
        ==> !B. ?t. FINITE t /\
                    (!p. p IN t
                         ==> prime_ideal (ring_of_integers k) p /\
                             ~(p = {ring_0 k}) /\
                             totally_split
                               (ring_of_integers k,ring_of_integers l) h p) /\
                    B < sum t (\p. inv(&(ideal_norm (ring_of_integers k) p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field k /\ ring_homomorphism(k,l) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `number_field(k:A ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension(k,l) (h:A->B)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    NUMBER_FIELD_TOTALLY_SPLIT_DENSITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
   (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d <=> c /\ a /\ b /\ d`]
     HAS_DIRICHLET_DENSITY_INVERSE_NORM_UNBOUNDED))) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN
    REWRITE_TAC[REAL_OF_NUM_LT; ARITH; LT_NZ] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      GALOIS_EXTENSION_EQ_CARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[CARD_EQ_0; FINITE_GALOIS_GROUP; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `bd:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finitely many primes of a number field lie above the primes of a finite   *)
(* set of rational numbers.                                                  *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_FINITE_PRIME_IDEALS_ABOVE_FINITE_Q = prove
 (`!(k:A ring) t.
        number_field k /\ FINITE t
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ?p. p IN t /\ prime p /\ ring_of_num k p IN P}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE (\p. {P | prime_ideal (ring_of_integers k) P /\ prime p /\
                            ring_of_num k p IN (P:A->bool)}) t)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_CASES_TAC `prime p` THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; FINITE_EMPTY] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Complete splitting in a tower k -> l -> m of number fields: a prime of k  *)
(* that splits completely in m splits completely in l, and the primes of l   *)
(* above it split completely in m.                                           *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_TOTALLY_SPLIT_TOWER = prove
 (`!(k:A ring) (l:B ring) (m:C ring) h1 h2 p.
        field k /\ field l /\ number_field m /\
        ring_homomorphism(k,l) h1 /\ ring_homomorphism(l,m) h2 /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        totally_split (ring_of_integers k,ring_of_integers m) (h2 o h1) p
        ==> totally_split (ring_of_integers k,ring_of_integers l) h1 p /\
            !P. prime_ideal (ring_of_integers l) P /\ IMAGE h1 p SUBSET P
                ==> totally_split
                      (ring_of_integers l,ring_of_integers m) h2 P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `number_field(l:B ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `h2:B->C`]
      NUMBER_FIELD_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P Q. prime_ideal (ring_of_integers l) P /\
          IMAGE (h1:A->B) p SUBSET P /\
          prime_ideal (ring_of_integers m) Q /\
          IMAGE (h2:B->C) P SUBSET Q
          ==> ramification_index
                (ring_of_integers l,ring_of_integers m) h2 Q = 1 /\
              residue_degree
                (ring_of_integers l,ring_of_integers m) h2 Q = 1 /\
              ramification_index
                (ring_of_integers k,ring_of_integers l) h1 P = 1 /\
              residue_degree
                (ring_of_integers k,ring_of_integers l) h1 P = 1`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(P = {ring_0(l:B ring)})` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h1:A->B`; `p:A->bool`; `P:B->bool`]
       NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `m:C ring`; `h1:A->B`; `h2:B->C`;
      `P:B->bool`; `Q:C->bool`] NUMBER_FIELD_RAMIFICATION_INDEX_TOWER) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `m:C ring`; `h1:A->B`; `h2:B->C`;
      `P:B->bool`; `Q:C->bool`] NUMBER_FIELD_RESIDUE_DEGREE_TOWER) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `totally_split (ring_of_integers k,ring_of_integers m)
        ((h2:B->C) o (h1:A->B)) p` THEN
    REWRITE_TAC[totally_split] THEN
    DISCH_THEN(MP_TAC o SPEC `Q:C->bool`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IMAGE_o] THEN
      UNDISCH_TAC `IMAGE (h1:A->B) p SUBSET P` THEN
      UNDISCH_TAC `IMAGE (h2:B->C) P SUBSET Q` THEN SET_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[ARITH_RULE `1 = a * b <=> a * b = 1`; MULT_EQ_1] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[totally_split] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `m:C ring`; `h2:B->C`; `P:B->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h1:A->B`; `p:A->bool`; `P:B->bool`]
       NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:C->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    REMOVE_THEN "key" (MP_TAC o SPECL [`P:B->bool`; `Q:C->bool`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN REWRITE_TAC[totally_split] THEN
    X_GEN_TAC `Q:C->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "key" (MP_TAC o SPECL [`P:B->bool`; `Q:C->bool`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ========================================================================= *)
(* PART 2. A GENERAL STATEMENT OF FLT.                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The relation of a formal base change at a prime above: if the formal base *)
(* change of (N,a,b) from k to l agrees with (N',a',b') away from a finite   *)
(* set, then every nonzero prime P of k outside a finite set has a prime Q   *)
(* of l above it, outside any given finite set t', at which the relation     *)
(* holds.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FORMAL_BASE_CHANGE_AGREES_PRIME_ABOVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (r:R ring) N a b N' a' b' t'.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        agrees_away_from_finite l
          (formal_base_change (k,l) h r (N,a,b)) (N',a',b') /\
        FINITE t'
        ==> ?t. FINITE t /\
                !P. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(P IN t)
                    ==> ?Q. prime_ideal (ring_of_integers l) Q /\
                            ~(Q = {ring_0 l}) /\ ~(Q IN t') /\
                            IMAGE h P SUBSET Q /\
                            satake_pow r
                              (residue_degree
                                (ring_of_integers k,ring_of_integers l) h Q)
                              (a P) (b P) = a' Q /\
                            ring_pow r (b P)
                              (residue_degree
                                (ring_of_integers k,ring_of_integers l) h Q) =
                            b' Q`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[agrees_away_from_finite; formal_base_change] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agr"))) THEN
  EXISTS_TAC
   `IMAGE (\Q. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                    (h:A->B) x IN Q}) (s UNION t')` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_UNION] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `Q:B->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(Q = {ring_0(l:B ring)})` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `Q:B->bool`]
     NUMBER_FIELD_PRIME_IDEAL_ABOVE_NONZERO) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((Q:B->bool) IN s UNION t')` MP_TAC THENL
   [UNDISCH_TAC
     `~(P IN IMAGE (\Q. {x | x IN ring_carrier(ring_of_integers (k:A ring)) /\
                             (h:A->B) x IN Q}) (s UNION t'))` THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `Q:B->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "agr" (MP_TAC o SPEC `Q:B->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* PART 3. THE SEED.                                                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Three small lemmas: a triple has components; a factor of 1, 2 or 3; the   *)
(* unit parameters of the pairs (2,1), (-2,1) and (0,1).                     *)
(* ------------------------------------------------------------------------- *)

let LTSD_TRIPLE = prove
 (`!p:A#B#C. ?x y z. p = (x,y,z)`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN MESON_TAC[]);;

let LTSD_FACTOR_LE_3 = prove
 (`!d m n. n = d * m /\ n IN {1,2,3} ==> d IN {1,2,3}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `d = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(d:num) <= d * m` MP_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `d = d * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN
    UNDISCH_TAC `~(m = 0)` THEN ARITH_TAC;
    UNDISCH_TAC `~(d = 0)` THEN ARITH_TAC]);;

let LTSD_UNIT_PARAMETERS = prove
 (`!a b. b = Cx(&1) /\ (a = Cx(&2) \/ a = --Cx(&2) \/ a = Cx(&0))
         ==> ?al be. norm al = &1 /\ norm be = &1 /\
                     a = al + be /\ b = al * be`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`Cx(&1)`; `Cx(&1)`];
    MAP_EVERY EXISTS_TAC [`--Cx(&1)`; `--Cx(&1)`];
    MAP_EVERY EXISTS_TAC [`ii`; `--ii`]] THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; COMPLEX_NORM_II; REAL_ABS_NUM] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Outside a finite set, a nonzero prime of the integers of a subfield of L  *)
(* is the contraction of a prime Q of L that lies over a rational prime l    *)
(* and has ramification index 1 over Z: the form in which the lemmas         *)
(* LT_G4_.. and LT_G5_.. of FLT/ltresidual.ml speak of primes.               *)
(* ------------------------------------------------------------------------- *)

let LTSD_PRIME_BELOW_UNRAMIFIED = prove
 (`!(L:A ring) s.
        number_field L
        ==> ?t. FINITE t /\
                !P. prime_ideal
                      (ring_of_integers(subfield_generated L s)) P /\
                    ~(P = {ring_0(subfield_generated L s)}) /\ ~(P IN t)
                    ==> ?Q l. prime l /\
                              prime_ideal (ring_of_integers L) Q /\
                              ring_of_num L l IN Q /\
                              ramification_index
                                (integer_ring,ring_of_integers L)
                                (ring_of_int L) Q = 1 /\
                              {x | x IN ring_carrier
                                         (ring_of_integers
                                           (subfield_generated L s)) /\
                                   x IN Q} = P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `number_field(subfield_generated (L:A ring) s) /\
    field(subfield_generated (L:A ring) s) /\
    ring_homomorphism(subfield_generated L s,L) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPEC `L:A ring` LT_G5_UNRAMIFIED_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unr"))) THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers(subfield_generated (L:A ring) s)) P /\
         ?p. p IN t0 /\ prime p /\
             ring_of_num (subfield_generated L s) p IN P}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_PRIME_IDEALS_ABOVE_FINITE_Q THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "notin"))) THEN
  MP_TAC(ISPECL [`subfield_generated (L:A ring) s`; `P:A->bool`]
    RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring) s`; `L:A ring`; `I:A->A`; `P:A->bool`]
   NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM; IMAGE_I] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`Q:A->bool`; `l:num`] THEN
  SUBGOAL_THEN `ring_of_num (L:A ring) l IN Q` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_of_num (subfield_generated (L:A ring) s) l IN P` THEN
    UNDISCH_TAC `(P:A->bool) SUBSET Q` THEN
    REWRITE_TAC[RING_OF_NUM_SUBFIELD_GENERATED] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "unr" MATCH_MP_TAC THEN EXISTS_TAC `l:num` THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "notin" MP_TAC THEN
    MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> ~q`) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`subfield_generated (L:A ring) s`; `L:A ring`; `I:A->A`;
      `P:A->bool`; `Q:A->bool`] RING_OF_INTEGERS_PRIME_IDEAL_CONTRACTION) THEN
    ASM_REWRITE_TAC[IMAGE_I; I_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fields Q0 < K < K6 < L: subgroups, fields, inclusions, and L is       *)
(* Galois over K and over K6 (GALOIS_GROUP_FIXED_FIELD,                      *)
(* NUMBER_FIELD_INTERMEDIATE_FIELD, GALOIS_EXTENSION_SUBFIELD_GENERATED; no  *)
(* hypothesis on the determinants).                                          *)
(* ------------------------------------------------------------------------- *)

let LTSD_TOWER_FACTS = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> lt_det_ker L e subgroup_of
            galois_group(subfield_generated L {},L) I /\
            lt_quat_h L e subgroup_of
            galois_group(subfield_generated L {},L) I /\
            field(subfield_generated L {}) /\
            field(subfield_generated L (fixed_field L (lt_det_ker L e))) /\
            number_field
             (subfield_generated L (fixed_field L (lt_det_ker L e))) /\
            field(subfield_generated L (fixed_field L (lt_quat_h L e))) /\
            number_field
             (subfield_generated L (fixed_field L (lt_quat_h L e))) /\
            ring_homomorphism
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_det_ker L e))) I /\
            ring_homomorphism
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
            ring_homomorphism
             (subfield_generated L (fixed_field L (lt_det_ker L e)),
              subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
            ring_homomorphism
             (subfield_generated L (fixed_field L (lt_det_ker L e)),L) I /\
            ring_homomorphism
             (subfield_generated L (fixed_field L (lt_quat_h L e)),L) I /\
            galois_extension
             (subfield_generated L (fixed_field L (lt_det_ker L e)),L) I /\
            galois_extension
             (subfield_generated L (fixed_field L (lt_quat_h L e)),L) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID) THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:A ring) {}) /\
    ring_homomorphism(subfield_generated L {},L) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_SUBFIELD_INCLUSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `lt_det_ker (L:A ring) (e:(A->A)->int^2^2)`]
   GALOIS_GROUP_FIXED_FIELD) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`]
   GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `fixed_field (L:A ring) (lt_det_ker L (e:(A->A)->int^2^2))`]
   NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (L:A ring) {}`; `L:A ring`;
    `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;
    `L:A ring`;
    `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   NUMBER_FIELD_INTERMEDIATE_FIELD) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN ANTS_TAC THENL
   [MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC GALOIS_EXTENSION_SUBFIELD_GENERATED THEN
  MAP_EVERY EXISTS_TAC [`I:A->A`; `subfield_generated (L:A ring) {}`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The order of the Frobenius element of a prime Q of L of ramification      *)
(* index 1 over the rational prime l is the residue degree of Q over Q0      *)
(* (NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS; the first steps are those of *)
(* LT_G4_FROB_IN of FLT/ltresidual.ml).                                      *)
(* ------------------------------------------------------------------------- *)

let LTSD_FROB_ORDER = prove
 (`!(L:A ring) Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> group_element_order (galois_group(subfield_generated L {},L) I)
           (frobenius_element(subfield_generated L {},L) I
              (ring_of_integers L) Q) =
         residue_degree
           (ring_of_integers(subfield_generated L {}),ring_of_integers L)
           I Q`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:A ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `P0 = ideal_generated
          (ring_of_integers(subfield_generated (L:A ring) {}))
           {ring_of_num L l}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P0im"))) THEN
  SUBGOAL_THEN `IMAGE I P0 SUBSET (Q:A->bool)` ASSUME_TAC THENL
   [USE_THEN "P0im" (MP_TAC o SPEC `Q:A->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0(subfield_generated (L:A ring) {}) = ring_0 L`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ramification_index (ring_of_integers(subfield_generated L {}),
      ring_of_integers L) (I:A->A) Q = 1`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated L {}:A ring`;
                 `L:A ring`; `P0:A->bool`; `Q:A->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The seed at a prime Q of L of ramification index 1 over the rational      *)
(* prime l, with w the prime of K6 below Q: lt_seed_frob at w lies in        *)
(* lt_quat_h L e; the residue degree of w over Q0 is 1, 2 or 3; and if Q has *)
(* residue degree 1 over w, then lt_seed_frob at w is the identity (the      *)
(* Frobenius element of Q has order f(Q|Q0) = f(Q|w) f(w|Q0) = lt_rel_deg).  *)
(* ------------------------------------------------------------------------- *)

let LTSD_SEED_FROB_AT_PRIME = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) Q l.
     number_field L /\ galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     prime l /\ prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
     ramification_index (integer_ring,ring_of_integers L) (ring_of_int L) Q =
     1
     ==> lt_seed_frob L (lt_quat_h L e)
           {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L (lt_quat_h L e)))) /\
                x IN Q} IN lt_quat_h L e /\
         residue_degree
           (ring_of_integers(subfield_generated L {}),
            ring_of_integers
              (subfield_generated L (fixed_field L (lt_quat_h L e)))) I
           {x | x IN ring_carrier(ring_of_integers
                  (subfield_generated L (fixed_field L (lt_quat_h L e)))) /\
                x IN Q} IN {1,2,3} /\
         (residue_degree
            (ring_of_integers
              (subfield_generated L (fixed_field L (lt_quat_h L e))),
             ring_of_integers L) I Q = 1
          ==> lt_seed_frob L (lt_quat_h L e)
                {x | x IN ring_carrier(ring_of_integers
                       (subfield_generated L
                         (fixed_field L (lt_quat_h L e)))) /\
                     x IN Q} = I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTSD_TOWER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:A ring`; `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`; `Q:A->bool`;
    `l:num`] LT_G4_DEG0) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`; `Q:A->bool`;
    `l:num`] LT_G4_DEGD) THEN
  MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `l:num`] LT_G4_FROB_IN) THEN
  MP_TAC(ISPECL [`L:A ring`; `Q:A->bool`; `l:num`] LTSD_FROB_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = frobenius_element (subfield_generated L {},L) I
          (ring_of_integers L) (Q:A->bool)` THEN
  ABBREV_TAC
   `P = {x | x IN ring_carrier(ring_of_integers
                (subfield_generated L
                  (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2))))) /\
              x IN (Q:A->bool)}` THEN
  DISCH_THEN(LABEL_TAC "ord") THEN DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "deg")
   (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`; `f:A->A`]
    LT_G4_REL_DEG3_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_CONJUGATION THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated L {},L) I) (f:A->A)
      (lt_rel_deg (galois_group(subfield_generated L {},L) I)
         (lt_quat_h L (e:(A->A)->int^2^2)) f) = I`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(subfield_generated L {},L) (I:A->A)`; `f:A->A`]
     GROUP_POW_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    MP_TAC(ISPECL
     [`subfield_generated (L:A ring) {}`;
      `subfield_generated (L:A ring)
         (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`;
      `L:A ring`; `I:A->A`; `I:A->A`; `P:A->bool`; `Q:A->bool`]
     NUMBER_FIELD_RESIDUE_DEGREE_TOWER) THEN
    ASM_REWRITE_TAC[I_O_ID; IMAGE_I] THEN
    ANTS_TAC THENL [EXPAND_TAC "P" THEN SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MULT_CLAUSES];
    MP_TAC(ISPECL
     [`galois_group(subfield_generated L {},L) (I:A->A)`; `s:A->A`;
      `I:A->A`] GROUP_CONJUGATION_EQ_ID) THEN
    REWRITE_TAC[GALOIS_GROUP_I; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`galois_group(subfield_generated L {},L) (I:A->A)`;
      `lt_quat_h (L:A ring) (e:(A->A)->int^2^2)`]
     SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for all primes of K6 outside a finite set.                       *)
(* ------------------------------------------------------------------------- *)

let LTSD_SEED_FROB_COFINITE = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\ galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e
     ==> ?t. FINITE t /\
             !P. prime_ideal
                   (ring_of_integers
                     (subfield_generated L (fixed_field L (lt_quat_h L e))))
                   P /\
                 ~(P = {ring_0
                         (subfield_generated L
                           (fixed_field L (lt_quat_h L e)))}) /\
                 ~(P IN t)
                 ==> lt_seed_frob L (lt_quat_h L e) P IN lt_quat_h L e /\
                     residue_degree
                       (ring_of_integers(subfield_generated L {}),
                        ring_of_integers
                          (subfield_generated L
                            (fixed_field L (lt_quat_h L e)))) I P IN
                     {1,2,3} /\
                     (totally_split
                        (ring_of_integers
                          (subfield_generated L
                            (fixed_field L (lt_quat_h L e))),
                         ring_of_integers L) I P
                      ==> lt_seed_frob L (lt_quat_h L e) P = I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:A ring`; `fixed_field (L:A ring) (lt_quat_h L (e:(A->A)->int^2^2))`]
   LTSD_PRIME_BELOW_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "below")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "below" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:A->bool`
   (X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th)) &&
    fst(dest_var(rand(concl th))) = "P")) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `Q:A->bool`; `l:num`]
   LTSD_SEED_FROB_AT_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split"))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[totally_split] THEN DISCH_THEN(MP_TAC o SPEC `Q:A->bool`) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN USE_THEN "split" ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The values: outside a finite set the seed (N,a,b) has b = 1 and a = 2, -2 *)
(* or 0 (the traces of the lift on the quaternion group: LT_G4_Q8_LIFT), the *)
(* residue degree over Q0 is at most 3, and a = 2 at the primes that split   *)
(* completely in L.                                                          *)
(* ------------------------------------------------------------------------- *)

let LTSD_SEED_COFINITE = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) N a b.
     number_field L /\ galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)) =
     (N,a,b)
     ==> ?t. FINITE t /\
             !P. prime_ideal
                   (ring_of_integers
                     (subfield_generated L (fixed_field L (lt_quat_h L e))))
                   P /\
                 ~(P = {ring_0
                         (subfield_generated L
                           (fixed_field L (lt_quat_h L e)))}) /\
                 ~(P IN t)
                 ==> b P = Cx(&1) /\
                     (a P = Cx(&2) \/ a P = --Cx(&2) \/ a P = Cx(&0)) /\
                     residue_degree
                       (ring_of_integers(subfield_generated L {}),
                        ring_of_integers
                          (subfield_generated L
                            (fixed_field L (lt_quat_h L e)))) I P IN
                     {1,2,3} /\
                     (totally_split
                        (ring_of_integers
                          (subfield_generated L
                            (fixed_field L (lt_quat_h L e))),
                         ring_of_integers L) I P
                      ==> a P = Cx(&2))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[lt_lift_trace_seed; eigensystem_map; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rand(concl th))))) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`]
    LTSD_SEED_FROB_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "frob" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`lt_seed_frob L (lt_quat_h L (e:(A->A)->int^2^2)) (P:A->bool)`,
           `f:A->A`) THEN
  X_GEN_TAC `f:A->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE
     [lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER; IN_ELIM_THM])
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "split"))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(e:(A->A)->int^2^2) f IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `(e:(A->A)->int^2^2) f` LT_G4_Q8_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
     [EXISTS_TAC `M:(int#int)^2^2` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `ring_matrix_det (integer_mod_ring 3) ((e:(A->A)->int^2^2) f) =
        ring_1(integer_mod_ring 3)` THEN
      REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_ADD_RID];
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[lt_iota; FST; SND; int_of_num_th; int_neg_th; CX_NEG;
                COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    DISCH_TAC THEN REMOVE_THEN "split" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GALOIS_GROUP);
                CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LTCC_LIFT_TRACE_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The divergence of the sums of norm(a P)^2 / N(P) from the primes that     *)
(* split completely: if a P = 2 at the primes of k that split completely in  *)
(* a Galois extension l, outside a finite set, the sums are unbounded.       *)
(* ------------------------------------------------------------------------- *)

let LTSD_SPLIT_DIVERGENCE = prove
 (`!(h:A->B) k l (a:(A->bool)->complex) t0.
     number_field l /\ galois_extension(k,l) h /\ FINITE t0 /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~(P IN t0) /\
          totally_split (ring_of_integers k,ring_of_integers l) h P
          ==> a P = Cx(&2))
     ==> !c. ?t. FINITE t /\
                 (!P. P IN t
                      ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k}) /\
                          totally_split
                            (ring_of_integers k,ring_of_integers l) h P) /\
                 c < sum t (\P. norm(a P) pow 2 /
                                &(ideal_norm (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "two")))) THEN
  X_GEN_TAC `bd:real` THEN
  MP_TAC(ISPECL
   [`\P:A->bool. inv(&(ideal_norm (ring_of_integers (k:A ring)) P))`;
    `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 (k:A ring)}) /\
          totally_split (ring_of_integers k,ring_of_integers l) (h:A->B) P}`;
    `t0:(A->bool)->bool`] SUM_UNBOUNDED_DIFF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `c:real` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      NUMBER_FIELD_TOTALLY_SPLIT_INVERSE_NORM_UNBOUNDED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:real`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `bd / &4`) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  REWRITE_TAC[SUBSET; IN_DIFF; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "mem" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum t (\P:A->bool. norm((a:(A->bool)->complex) P) pow 2 /
                       &(ideal_norm (ring_of_integers k) P)) =
    &4 * sum t (\P. inv(&(ideal_norm (ring_of_integers k) P)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:(A->bool)->complex) P = Cx(&2)` SUBST1_TAC THENL
     [REMOVE_THEN "two" MATCH_MP_TAC THEN
      REMOVE_THEN "mem" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; real_div] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP
     (REAL_ARITH `b / &4 < x ==> b < &4 * x`))]);;

(* ------------------------------------------------------------------------- *)
(* A system (N,a,b) over K whose formal base change to K6 agrees with the    *)
(* seed away from a finite set. Outside a finite set a prime P of K has a    *)
(* prime w of K6 above it where the relation holds and the seed is (2,1),    *)
(* (-2,1) or (0,1); the residue degree of w over P divides that over Q0, so  *)
(* it is 1, 2 or 3, and LT_G4_ROOT24 gives a P = u + v, b P = u v with 24th  *)
(* roots of unity. If P splits completely in L, then w has degree 1 over P   *)
(* and splits completely in L, so (a P,b P) = (2,1).                         *)
(* ------------------------------------------------------------------------- *)

let LTSD_BASE_CHANGE_COFINITE = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) N a b.
     number_field L /\ galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L (fixed_field L (lt_det_ker L e)),
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?t. FINITE t /\
             !P. prime_ideal
                   (ring_of_integers
                     (subfield_generated L (fixed_field L (lt_det_ker L e))))
                   P /\
                 ~(P = {ring_0
                         (subfield_generated L
                           (fixed_field L (lt_det_ker L e)))}) /\
                 ~(P IN t)
                 ==> (?u v. u pow 24 = Cx(&1) /\ v pow 24 = Cx(&1) /\
                            a P = u + v /\ b P = u * v) /\
                     (totally_split
                        (ring_of_integers
                          (subfield_generated L
                            (fixed_field L (lt_det_ker L e))),
                         ring_of_integers L) I P
                      ==> a P = Cx(&2) /\ b P = Cx(&1))`,
  REPEAT GEN_TAC THEN
  X_CHOOSE_THEN `N':A->bool` (X_CHOOSE_THEN `a':(A->bool)->complex`
   (X_CHOOSE_THEN `b':(A->bool)->complex` ASSUME_TAC))
   (ISPEC `eigensystem_map lt_iota
             (lt_lift_trace_seed (L:A ring) e (lt_quat_h L e))`
          LTSD_TRIPLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N':A->bool`;
    `a':(A->bool)->complex`; `b':(A->bool)->complex`]
   LTSD_SEED_COFINITE) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTSD_TOWER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `k0 = subfield_generated (L:A ring) {}` THEN
  ABBREV_TAC
   `k2 = subfield_generated (L:A ring)
          (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))` THEN
  ABBREV_TAC
   `k6 = subfield_generated (L:A ring)
          (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))` THEN
  STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t6:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seed"))) THEN
  MP_TAC(ISPECL
   [`k2:A ring`; `k6:A ring`; `I:A->A`; `complex_ring`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`; `N':A->bool`;
    `a':(A->bool)->complex`; `b':(A->bool)->complex`;
    `t6:(A->bool)->bool`] FORMAL_BASE_CHANGE_AGREES_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  REMOVE_THEN "bc" (MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "rel")))))) THEN
  REMOVE_THEN "seed" (MP_TAC o SPEC `w:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "deg") (LABEL_TAC "spl")))) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `k2:A ring`; `k6:A ring`; `I:A->A`; `I:A->A`;
      `P:A->bool`; `w:A->bool`] NUMBER_FIELD_RESIDUE_DEGREE_TOWER) THEN
    ASM_REWRITE_TAC[I_O_ID; IMAGE_I] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
      LTSD_FACTOR_LE_3)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_TAC THEN MATCH_MP_TAC LT_G4_ROOT24 THEN
    EXISTS_TAC
     `residue_degree (ring_of_integers k2,ring_of_integers k6) (I:A->A) w`
    THEN EXISTS_TAC `(a':(A->bool)->complex) w` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k2:A ring`; `k6:A ring`; `L:A ring`; `I:A->A`; `I:A->A`; `P:A->bool`]
   NUMBER_FIELD_TOTALLY_SPLIT_TOWER) THEN
  ASM_REWRITE_TAC[I_O_ID; IMAGE_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `w:A->bool` o REWRITE_RULE[totally_split])
   (MP_TAC o SPEC `w:A->bool`)) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REMOVE_THEN "spl" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "rel" MP_TAC THEN
  ASM_REWRITE_TAC[satake_pow; COMPLEX_RING_POW; COMPLEX_POW_1] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main statements.                                                      *)
(* ------------------------------------------------------------------------- *)

let G1_SEED_UNITARY = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e
     ==> ?N a b.
           eigensystem_map lt_iota
             (lt_lift_trace_seed L e (lt_quat_h L e)) =
           ((N:A->bool),a,b) /\
           (?t. FINITE t /\
                !P. prime_ideal
                      (ring_of_integers
                        (subfield_generated L
                          (fixed_field L (lt_quat_h L e)))) P /\
                    ~(P = {ring_0
                            (subfield_generated L
                              (fixed_field L (lt_quat_h L e)))}) /\
                    ~(P IN t)
                    ==> ?al be. norm al = &1 /\ norm be = &1 /\
                                a P = al + be /\ b P = al * be) /\
           (!B. ?t. FINITE t /\
                    (!P. P IN t
                         ==> prime_ideal
                               (ring_of_integers
                                 (subfield_generated L
                                   (fixed_field L (lt_quat_h L e)))) P /\
                             ~(P = {ring_0
                                     (subfield_generated L
                                       (fixed_field L
                                         (lt_quat_h L e)))})) /\
                    B < sum t (\P. norm(a P) pow 2 /
                                   &(ideal_norm
                                      (ring_of_integers
                                        (subfield_generated L
                                          (fixed_field L (lt_quat_h L e))))
                                      P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  X_CHOOSE_THEN `N:A->bool` (X_CHOOSE_THEN `a:(A->bool)->complex`
   (X_CHOOSE_THEN `b:(A->bool)->complex` ASSUME_TAC))
   (ISPEC `eigensystem_map lt_iota
             (lt_lift_trace_seed (L:A ring) e (lt_quat_h L e))`
          LTSD_TRIPLE) THEN
  MAP_EVERY EXISTS_TAC
   [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`]
   LTSD_SEED_COFINITE) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTSD_TOWER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seed"))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `t0:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC LTSD_UNIT_PARAMETERS THEN
    REMOVE_THEN "seed" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`;
    `L:A ring`; `a:(A->bool)->complex`; `t0:(A->bool)->bool`]
   LTSD_SPLIT_DIVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "seed" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `bd:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "mem" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let G1_DIVERGENCE_SPLIT = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e
     ==> !N a b.
           agrees_away_from_finite
             (subfield_generated L (fixed_field L (lt_quat_h L e)))
             (formal_base_change
               (subfield_generated L (fixed_field L (lt_det_ker L e)),
                subfield_generated L (fixed_field L (lt_quat_h L e)))
               I complex_ring (N,a,b))
             (eigensystem_map lt_iota
               (lt_lift_trace_seed L e (lt_quat_h L e)))
           ==> !B. ?t. FINITE t /\
                       (!P. P IN t
                            ==> prime_ideal
                                  (ring_of_integers
                                    (subfield_generated L
                                      (fixed_field L (lt_det_ker L e))))
                                  P /\
                                ~(P = {ring_0
                                        (subfield_generated L
                                          (fixed_field L
                                            (lt_det_ker L e)))}) /\
                                totally_split
                                  (ring_of_integers
                                    (subfield_generated L
                                      (fixed_field L (lt_det_ker L e))),
                                   ring_of_integers L) I P /\
                                totally_split
                                  (ring_of_integers
                                    (subfield_generated L
                                      (fixed_field L (lt_det_ker L e))),
                                   ring_of_integers
                                    (subfield_generated L
                                      (fixed_field L (lt_quat_h L e))))
                                  I P) /\
                       B < sum t (\P. norm(a P) pow 2 /
                                      &(ideal_norm
                                         (ring_of_integers
                                           (subfield_generated L
                                             (fixed_field L
                                               (lt_det_ker L e))))
                                         P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MAP_EVERY X_GEN_TAC
   [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`;
    `a:(A->bool)->complex`; `b:(A->bool)->complex`]
   LTSD_BASE_CHANGE_COFINITE) THEN
  MP_TAC(ISPECL [`L:A ring`; `e:(A->A)->int^2^2`] LTSD_TOWER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:(A->bool)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc"))) THEN
  MP_TAC(ISPECL
   [`I:A->A`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;
    `L:A ring`; `a:(A->bool)->complex`; `t0:(A->bool)->bool`]
   LTSD_SPLIT_DIVERGENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "bc" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `bd:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mem") ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
  REMOVE_THEN "mem" (MP_TAC o SPEC `P:A->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subfield_generated (L:A ring)
       (fixed_field L (lt_det_ker L (e:(A->A)->int^2^2)))`;
    `subfield_generated (L:A ring)
       (fixed_field L (lt_quat_h L (e:(A->A)->int^2^2)))`;
    `L:A ring`; `I:A->A`; `I:A->A`; `P:A->bool`]
   NUMBER_FIELD_TOTALLY_SPLIT_TOWER) THEN
  ASM_REWRITE_TAC[I_O_ID] THEN SIMP_TAC[]);;

let G1_DIVERGENCE = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_isomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e
     ==> !N a b.
           agrees_away_from_finite
             (subfield_generated L (fixed_field L (lt_quat_h L e)))
             (formal_base_change
               (subfield_generated L (fixed_field L (lt_det_ker L e)),
                subfield_generated L (fixed_field L (lt_quat_h L e)))
               I complex_ring (N,a,b))
             (eigensystem_map lt_iota
               (lt_lift_trace_seed L e (lt_quat_h L e)))
           ==> (?t. FINITE t /\
                    !P. prime_ideal
                          (ring_of_integers
                            (subfield_generated L
                              (fixed_field L (lt_det_ker L e)))) P /\
                        ~(P = {ring_0
                                (subfield_generated L
                                  (fixed_field L (lt_det_ker L e)))}) /\
                        ~(P IN t)
                        ==> ?al be. norm al = &1 /\ norm be = &1 /\
                                    a P = al + be /\ b P = al * be) /\
               (!B. ?t. FINITE t /\
                        (!P. P IN t
                             ==> prime_ideal
                                   (ring_of_integers
                                     (subfield_generated L
                                       (fixed_field L (lt_det_ker L e))))
                                   P /\
                                 ~(P = {ring_0
                                         (subfield_generated L
                                           (fixed_field L
                                             (lt_det_ker L e)))})) /\
                        B < sum t (\P. norm(a P) pow 2 /
                                       &(ideal_norm
                                          (ring_of_integers
                                            (subfield_generated L
                                              (fixed_field L
                                                (lt_det_ker L e))))
                                          P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    MP_TAC(ISPECL
     [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`;
      `a:(A->bool)->complex`; `b:(A->bool)->complex`]
     LTSD_BASE_CHANGE_COFINITE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bc")) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "bc" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`u:complex`; `24`] COMPLEX_POW_EQ_1);
      MP_TAC(SPECL [`v:complex`; `24`] COMPLEX_POW_EQ_1)] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    MP_TAC(SPECL [`L:A ring`; `e:(A->A)->int^2^2`]
      G1_DIVERGENCE_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `bd:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(A->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "mem") ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    REMOVE_THEN "mem" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

the_interface := cbd_seed_saved_interface;;
type_invention_error := cbd_seed_saved_tie;;
