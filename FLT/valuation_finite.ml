(* ========================================================================= *)
(* Finite extensions of valuation subrings. No new constants:                *)
(* valuation_subring and DVR (ANT/valuation_ring.ml,                         *)
(* ANT/dedekind_struct.ml), integral_element, dedekind_valuation,            *)
(* ramification_index and residue_degree (ANT/prime_split.ml), free_basis    *)
(* (Library/ring_det.ml). For a field extension h : k -> l and a valuation   *)
(* subring v of k, B = {x | integral_element (subring_generated k v,l) h x}  *)
(* is the integral closure of v in l, and a valuation subring w of l lies    *)
(* over v when h x IN w <=> x IN v for x IN ring_carrier k. The hypothesis   *)
(* that B is a finite v-algebra (finite_algebra) takes the place of the      *)
(* Krull-Akizuki theorem in the counts; the DVR results need neither it nor  *)
(* any restriction on the characteristic.                                    *)
(*                                                                           *)
(* Main results: the ring W of the valuation at a nonzero prime Q of a       *)
(* Dedekind domain s, inside its field of fractions, is a valuation subring  *)
(* (VALUATION_SUBRING_DEDEKIND_VALUATION of ANT/valuation_ring.ml) with      *)
(* maximal ideal {x | x = 0 \/ v_Q(x) > 0}                                   *)
(* (DEDEKIND_VALUATION_RING_MAXIMAL_IDEAL), which meets s in Q               *)
(* (DEDEKIND_VALUATION_RING_CENTRE), and the ramification index and residue  *)
(* degree of that maximal ideal over a base are those of Q                   *)
(* (DEDEKIND_VALUATION_RING_LOCAL_INDICES); for l algebraic over k, l is the *)
(* field of fractions of B (VALUATION_SUBRING_INTEGRAL_CLOSURE_FRACTIONS);   *)
(* for l finite over k and v a DVR with B finite over v, B is a Dedekind     *)
(* domain (DEDEKIND_INTEGRAL_CLOSURE_FINITE), free over v of rank [l:k] with *)
(* a basis that is also a basis of l over k                                  *)
(* (VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS), and the sum of e f over  *)
(* the primes of B over the maximal ideal of v is [l:k]                      *)
(* (INTEGRAL_CLOSURE_DVR_FUNDAMENTAL_IDENTITY); without the hypothesis on B  *)
(* and in any characteristic, a DVR valuation subring v of k has a           *)
(* uniformizer p, every nonzero element being p^j or 1/p^j times a unit      *)
(* (VALUATION_SUBRING_DVR_UNIFORMIZER), a valuation subring in which, for a  *)
(* fixed N > 0, every z^N is t^j or 1/t^j times a unit, t a nonzero nonunit, *)
(* is a DVR (VALUATION_SUBRING_POWERS_DVR), so for l finite over k every     *)
(* valuation subring of l over v is a DVR                                    *)
(* (VALUATION_SUBRING_FINITE_EXTENSION_DVR) and one exists                   *)
(* (VALUATION_SUBRING_DVR_EXTENSION); the valuation subrings of l over v are *)
(* finitely many, all DVRs, and the sum of their e(w|v) f(w|v) is [l:k]      *)
(* (VALUATION_SUBRING_FUNDAMENTAL_IDENTITY). The count behind them: for      *)
(* Dedekind domains r, s with s free of rank n over r and a nonzero p with   *)
(* (p) maximal, the primes Q of s containing p are finitely many and the sum *)
(* of e_Q f_Q is n (DEDEKIND_FREE_FUNDAMENTAL_IDENTITY). For l = k(f) with f *)
(* transcendental and v a DVR, the Gauss valuation subring is a DVR          *)
(* (VALUATION_SUBRING_TRANSCENDENTAL_DVR); every finitely generated l has a  *)
(* DVR valuation subring over v (VALUATION_SUBRING_FINITELY_GENERATED_DVR);  *)
(* and for l finite over k(x), every valuation subring of l containing h(k), *)
(* other than l, is a DVR (VALUATION_SUBRING_FUNCTION_FIELD_DVR). For l      *)
(* finite over k, the residue degrees over v of distinct valuation subrings  *)
(* of l over v sum to at most [l:k]                                          *)
(* (VALUATION_SUBRINGS_RESIDUE_DEGREE_SUM_LE), and 2 f <= [l:k] when some    *)
(* nonzero x of the maximal ideal has no h(c) x a unit                       *)
(* (VALUATION_SUBRING_RESIDUE_DEGREE_DOUBLE). For r a PID with a prime p and *)
(* field of fractions k, l finite over k(j) with j transcendental, and w a   *)
(* valuation subring of l containing r with p not a unit and P(j) a unit for *)
(* every P over r not divisible by p, the residue field of w is finite over  *)
(* F(jbar), F the image of r, of degree at most [l:k(j)], and if the degrees *)
(* are equal then x / p IN w for every x of the maximal ideal and w is the   *)
(* only such valuation subring (VALUATION_SUBRING_GAUSS_RESIDUE_DEGREE).     *)
(*                                                                           *)
(* Routes: the field of fractions by the leading coefficient of a relation   *)
(* over v (INTEGRAL_ELEMENT_LEADING_MULTIPLE,                                *)
(* VALUATION_SUBRING_ALGEBRAIC_RELATION); B Dedekind as a Noetherian         *)
(* integrally closed domain whose nonzero primes contract to nonzero primes; *)
(* B free by PID_TORSION_FREE_FREE and an enumeration of a module basis      *)
(* (FREE_BASIS_MODULE_BASIS), a basis of l over k by clearing denominators   *)
(* (VALUATION_SUBRING_FINITE_MINIMUM). The count is by dimensions over kappa *)
(* = r/(p), not by cardinalities, since residue fields may be infinite:      *)
(* s/(p) is free of rank n over kappa (FREE_BASIS_QUOTIENT_RING_PRINCIPAL),  *)
(* and the cosets of eps_Q t_Q^j u_{Q,i} (i < f_Q, j < e_Q) are a free       *)
(* family over kappa (FREE_FAMILY_EXTENSION_DEGREE), for a uniformizer t_Q,  *)
(* lifts u_{Q,i} of a basis of s/Q (RESIDUE_DEGREE_LIFTED_BASIS), the        *)
(* expansions modulo Q^e_Q (DEDEKIND_EXTENSION_DIGITS) and elements eps_Q    *)
(* congruent to 1 modulo Q^e_Q and to 0 modulo the other Q'^e_Q'             *)
(* (CHINESE_REMAINDER_IDEALS), (p) being the intersection of the Q^e_Q       *)
(* (DEDEKIND_IDEAL_FACTORIZATION, IDEAL_PRODUCT_COMAXIMAL). Locality of e by *)
(* RAMIFICATION_INDEX_TOWER (Q generates the maximal ideal of W) and of f by *)
(* the tower law (s/Q -> W/n is onto). The valuation subrings over v are the *)
(* rings W of the primes of B over m, each determined by its centre on B     *)
(* (VALUATION_SUBRING_INTEGRAL_CLOSURE_CENTRE). Without finiteness of B:     *)
(* with N = [l:k]!, every nonzero z IN l has z^N = h(c) u for a unit u of w, *)
(* since two terms of the minimal polynomial of z have the same value        *)
(* (VALUATION_SUBRING_POLY_ROOT_POWER) and their indices differ by at most   *)
(* [l:k]; c is p^j or 1/p^j times a unit of v, and a nonzero ideal of w is   *)
(* generated by an element of least j; the existence by Chevalley's          *)
(* extension theorem (VALUATION_SUBRING_EXTENSION). The Gauss ring is a DVR  *)
(* because each nonzero element is h(c) times a unit, so each ideal is       *)
(* generated by the image of a generator of its contraction; the finitely    *)
(* generated case by induction over the generators, a transcendental or a    *)
(* finite step at each; for VALUATION_SUBRING_FUNCTION_FIELD_DVR, with y = x *)
(* or 1/x in w (SUBFIELD_GENERATED_INSERT_INV), y is transcendental          *)
(* (otherwise w = l, VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER), k[X] -> k(y)   *)
(* is a field of fractions (SUBFIELD_GENERATED_INSERT_FRACTIONS), and the    *)
(* contraction of w to k(y) is the ring of the valuation at its centre on    *)
(* k[X] (DEDEKIND_VALUATION_SUBRING_LOCALIZATION), a DVR. Residue degrees by *)
(* approximation: lifts of independent residue families, approximated in     *)
(* every W i and in the other maximal ideals                                 *)
(* (VALUATION_SUBRINGS_APPROXIMATION), are independent over k, a relation    *)
(* being normalized by a coefficient of least value                          *)
(* (VALUATION_SUBRING_FINITE_MINIMUM); for 2 f <= [l:k] the products x y e   *)
(* join them. For VALUATION_SUBRING_GAUSS_RESIDUE_DEGREE, w lies over the    *)
(* ring v0 of the valuation at (p)                                           *)
(* (VALUATION_SUBRING_PID_PRIME_LOCALIZATION) and meets k(j) in the Gauss    *)
(* ring G of v0 (GAUSS_SUBRING), whose residue field maps onto F(jbar)       *)
(* (VALUATION_SUBRING_RESIDUE_POLY_EXTEND); the bound over G gives the       *)
(* inequality, 2 f <= [l:k(j)] the first equality case, and the bound for    *)
(* two valuation subrings over G the second.                                 *)
(*                                                                           *)
(* Uses: Library/ring_det.ml, ANT/relative_split.ml                          *)
(* (RESIDUE_DEGREE_LIFTED_BASIS, DEDEKIND_EXTENSION_DIGITS,                  *)
(* RESIDUE_DEGREE_QUOTIENT_RING, RAMIFICATION_INDEX_TOWER),                  *)
(* Library/vectorspaces.ml (FREE_BASIS_MODULE_BASIS), Library/fieldtheory.ml *)
(* (SUBFIELD_GENERATED_INSERT_FRACTIONS) and FLT/valuationext.ml             *)
(* (VALUATION_SUBRING_ALGEBRAIC_RELATION, VALUATION_SUBRING_FINITE_MINIMUM,  *)
(* VALUATION_SUBRING_INTEGRAL_EXTENSIONS,                                    *)
(* VALUATION_SUBRING_INTEGRAL_CLOSURE_CENTRE, GAUSS_VALUATION_SUBRING,       *)
(* VALUATION_SUBRING_EXTENSION, VALUATION_SUBRING_POW_IN,                    *)
(* VALUATION_SUBRING_POLY_ROOT_POWER,                                        *)
(* VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER, SUBFIELD_GENERATED_INSERT_INV,    *)
(* DEDEKIND_VALUATION_SUBRING_LOCALIZATION,                                  *)
(* VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES,                                  *)
(* VALUATION_SUBRINGS_APPROXIMATION,                                         *)
(* VALUATION_SUBRING_EXTENSIONS_INCOMPARABLE, POLY_EXTEND_UNIVARIATE_LE,     *)
(* GAUSS_SUBRING, VALUATION_SUBRING_PREIMAGE,                                *)
(* VALUATION_SUBRING_RESIDUE_POLY_EXTEND).                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 39 theorems of this file are kept.  *)

needs "Library/ring_det.ml";;
needs "ANT/relative_split.ml";;
needs "Library/vectorspaces.ml";;
needs "FLT/valuationext.ml";;

(* ------------------------------------------------------------------------- *)
(* The ring W of the valuation at a nonzero prime Q of a Dedekind domain,    *)
(* inside the field of fractions (a valuation subring by                     *)
(* VALUATION_SUBRING_DEDEKIND_VALUATION of ANT/valuation_ring.ml): its       *)
(* maximal ideal, its centre, and the local ramification index and residue   *)
(* degree. For a PID with a prime p: every valuation subring containing r    *)
(* with p in its maximal ideal is the ring of the valuation at (p), every    *)
(* nonzero element is p^t u or has c p^t = u with u of valuation 0, and      *)
(* fractions with denominators prime to p have a common one.                 *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_VALUATION_RING_MAXIMAL_IDEAL = prove
 (`!(s:B ring) (l:C ring) i Q n.
        dedekind_domain s /\ field_of_fractions(s,l) i /\
        prime_ideal s Q /\ ~(Q = {ring_0 s})
        ==> (maximal_ideal
              (subring_generated l
                {x | x IN ring_carrier l /\
                     (x = ring_0 l \/ &0 <= dedekind_valuation (s,l) i Q x)})
              n <=>
             n = {x | x IN ring_carrier l /\
                      (x = ring_0 l \/ &0 < dedekind_valuation (s,l) i Q x)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `l:C ring`; `i:B->C`; `Q:B->bool`]
    VALUATION_SUBRING_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:C` THEN
  ASM_CASES_TAC `(x:C) IN ring_carrier l` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x = ring_0(l:C ring)` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_SIMP_TAC[RING_INV; DEDEKIND_VALUATION_INV; FIELD_INV_EQ_0] THEN
  INT_ARITH_TAC);;

let DEDEKIND_VALUATION_RING_CENTRE = prove
 (`!(s:B ring) (l:C ring) i Q n b.
        dedekind_domain s /\ field_of_fractions(s,l) i /\
        prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        maximal_ideal
         (subring_generated l
           {x | x IN ring_carrier l /\
                (x = ring_0 l \/ &0 <= dedekind_valuation (s,l) i Q x)}) n /\
        b IN ring_carrier s
        ==> i b IN {x | x IN ring_carrier l /\
                        (x = ring_0 l \/
                         &0 <= dedekind_valuation (s,l) i Q x)} /\
            (i b IN n <=> b IN Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `l:C ring`; `i:B->C`; `Q:B->bool`; `n:C->bool`]
    DEDEKIND_VALUATION_RING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `(i:B->C) b IN ring_carrier l` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `b = ring_0(s:B ring)` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(i:B->C)(ring_0 s) = ring_0 l` SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((i:B->C) b = ring_0 l)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `l:C ring`; `i:B->C`; `Q:B->bool`; `b:B`]
    DEDEKIND_VALUATION_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; INT_POS]);;

(* e: RAMIFICATION_INDEX_TOWER through s, with e = 1 for s -> W since a
   uniformizer t of Q generates the maximal ideal n of W (x = (x / t) t). f:
   s/Q -> W/n is onto (x = a / b with b NOTIN Q, and b b' - 1 IN Q gives x -
   a b' IN n), so the tower law and EXTENSION_DEGREE_ISOMORPHISM give f(n) =
   f(Q). *)
let DEDEKIND_VALUATION_RING_LOCAL_INDICES = prove
 (`!(r:A ring) (s:B ring) (l:C ring) g i Q n.
        ring_monomorphism(r,s) g /\ dedekind_domain s /\
        field_of_fractions(s,l) i /\ prime_ideal s Q /\ ~(Q = {ring_0 s}) /\
        maximal_ideal r {x | x IN ring_carrier r /\ g x IN Q} /\
        ~({x | x IN ring_carrier r /\ g x IN Q} = {ring_0 r}) /\
        maximal_ideal
         (subring_generated l
           {x | x IN ring_carrier l /\
                (x = ring_0 l \/ &0 <= dedekind_valuation (s,l) i Q x)}) n
        ==> ramification_index
             (r,subring_generated l
                 {x | x IN ring_carrier l /\
                      (x = ring_0 l \/ &0 <= dedekind_valuation (s,l) i Q x)})
             (i o g) n =
            ramification_index (r,s) g Q /\
            residue_degree
             (r,subring_generated l
                 {x | x IN ring_carrier l /\
                      (x = ring_0 l \/ &0 <= dedekind_valuation (s,l) i Q x)})
             (i o g) n =
            residue_degree (r,s) g Q`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `W = {x | x IN ring_carrier l /\
             (x = ring_0 l \/
              &0 <= dedekind_valuation (s,l) (i:B->C) Q x)}` THEN
  STRIP_TAC THEN
  ABBREV_TAC `P = {x | x IN ring_carrier r /\ (g:A->B) x IN Q}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(s,l) (i:B->C)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism(r,s) (g:A->B)`)) THEN
  SUBGOAL_THEN
   `(!b:B. b IN ring_carrier s ==> (i:B->C) b IN ring_carrier l) /\
    (!a:A. a IN ring_carrier r ==> (g:A->B) a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `valuation_subring l (W:C->bool) /\ DVR(subring_generated l W)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN CONJ_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_DEDEKIND_VALUATION;
      MATCH_MP_TAC DEDEKIND_VALUATION_RING_DVR] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (W:C->bool)`)) THEN
  SUBGOAL_THEN `!x:C. x IN W ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN n
        ==> x IN ring_carrier l /\
            (x = ring_0 l \/ &0 < dedekind_valuation (s,l) (i:B->C) Q x)`
  (LABEL_TAC "nmem") THENL
   [MP_TAC(ISPECL [`s:B ring`; `l:C ring`; `i:B->C`; `Q:B->bool`;
                   `n:C->bool`] DEDEKIND_VALUATION_RING_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier s ==> (i:B->C) b IN W /\ (i b IN n <=> b IN Q)`
  (LABEL_TAC "cen") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "W" THEN
    MATCH_MP_TAC DEDEKIND_VALUATION_RING_CENTRE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(s,subring_generated l W) (i:B->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `{y | y IN ring_carrier s /\ (i:B->C) y IN n} = Q`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:B` THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier s` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier r /\ (i:B->C)((g:A->B) x) IN n} = P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier r` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(n = {ring_0(subring_generated l (W:C->bool))}) /\
    prime_ideal (subring_generated l W) n /\
    ring_ideal (subring_generated l W) n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IMP_RING_IDEAL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `DVR(subring_generated l (W:C->bool))` THEN
    ASM_REWRITE_TAC[DVR; GSYM MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* ramification index *)
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `subring_generated l (W:C->bool)`;
                   `g:A->B`; `i:B->C`; `n:C->bool`]
      RAMIFICATION_INDEX_TOWER) THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(MESON[MULT_CLAUSES] `(a:num) = 1 ==> a * b = b`) THEN
    REWRITE_TAC[ramification_index] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ideal_generated (subring_generated l W) (IMAGE (i:B->C) Q) = n`
    SUBST1_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`subring_generated l (W:C->bool)`; `n:C->bool`;
                     `n:C->bool`] IDEAL_VALUATION_PRIME) THEN
      ASM_SIMP_TAC[DVR_IMP_DEDEKIND]] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_MESON_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `?t:B. t IN Q /\ ~(t IN ideal_pow s Q 2)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `1:num`; `2:num`]
        DEDEKIND_IDEAL_POW_SUBSET) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; PRIME_IMP_RING_IDEAL; ARITH] THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_PROPER_IDEAL; proper_ideal; PSUBSET];
        SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier s /\ ~(t = ring_0 s)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]; DISCH_TAC] THEN
      UNDISCH_TAC `~((t:B) IN ideal_pow s Q 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `dedekind_valuation (s,l) (i:B->C) Q (i t) = &1`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; INT_OF_NUM_EQ] THEN
      MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`; `1:num`]
        DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `t:B`; `2:num`]
        DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; PRIME_IMP_RING_IDEAL] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i:B->C) t IN ring_carrier l /\ ~(i t = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    ASM_CASES_TAC `x = ring_0(l:C ring)` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated l (W:C->bool)`;
                     `ideal_generated (subring_generated l (W:C->bool))
                                      (IMAGE (i:B->C) Q)`] IN_RING_IDEAL_0) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:C) IN ring_carrier l /\ &0 < dedekind_valuation (s,l) (i:B->C) Q x`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "nmem" (fun th -> MP_TAC(MP (SPEC `x:C` th)
        (ASSUME `(x:C) IN n`))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x = ring_mul l (ring_div l x ((i:B->C) t)) (i t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_MUL_RID;
                   RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (W:C->bool)`;
                   `ideal_generated (subring_generated l (W:C->bool))
                                    (IMAGE (i:B->C) Q)`;
                   `ring_div l x ((i:B->C) t)`; `(i:B->C) t`]
      IN_RING_IDEAL_LMUL) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; CARRIER_SUBRING_GENERATED_SUBRING]
    THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_DIV; DEDEKIND_VALUATION_DIV] THEN DISJ2_TAC THEN
      UNDISCH_TAC `&0 < dedekind_valuation (s,l) (i:B->C) Q x` THEN
      INT_ARITH_TAC;
      MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING;
                   FUN_IN_IMAGE] THEN
      ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; SUBSET]];
    ALL_TAC] THEN
  (* residue degree *)
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated l W) ((i:B->C) o (g:A->B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `s:B ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`]
    RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:(A->bool)->(B->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (W:C->bool)`;
                 `(i:B->C) o (g:A->B)`; `n:C->bool`]
    RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g2:(A->bool)->(C->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  MP_TAC(ISPECL [`s:B ring`; `subring_generated l (W:C->bool)`;
                 `i:B->C`; `n:C->bool`] RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:(B->bool)->(C->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `field(quotient_ring r (P:A->bool)) /\ field(quotient_ring s (Q:B->bool)) /\
    field(quotient_ring (subring_generated l (W:C->bool)) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL;
                 PRIME_IMP_RING_IDEAL; DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_isomorphism(quotient_ring s Q,
                     quotient_ring (subring_generated l (W:C->bool)) n)
                    (ph:(B->bool)->(C->bool))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM_ALT] THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; SUBSET; FORALL_IN_GSPEC;
                 CARRIER_SUBRING_GENERATED_SUBRING; PRIME_IMP_RING_IDEAL] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a b:B. a IN ring_carrier s /\ b IN ring_carrier s /\ ~(b IN Q) /\
              ring_mul l ((i:B->C) b) x = i a`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`s:B ring`; `l:C ring`; `i:B->C`; `Q:B->bool`; `x:C`]
        DEDEKIND_VALUATION_POS) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(x:C) IN W` THEN EXPAND_TAC "W" THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?b':B. b' IN ring_carrier s /\
             ring_sub s (ring_1 s) (ring_mul s b b') IN Q`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `ring_coset s Q (b:B)` o CONJUNCT2 o
        GEN_REWRITE_RULE I [field] o check (fun th ->
          concl th = `field(quotient_ring s (Q:B->bool))`)) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; QUOTIENT_RING_0;
                     PRIME_IMP_RING_IDEAL; RING_COSET_EQ_IDEAL;
                     IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; PRIME_IMP_RING_IDEAL;
                   EXISTS_IN_GSPEC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b':B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `b':B` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `ring_1(quotient_ring s (Q:B->bool))`))
            (concl th))) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_MUL; QUOTIENT_RING_1; PRIME_IMP_RING_IDEAL;
                   RING_COSET_EQ; RING_MUL; RING_1] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`;
                     `ring_sub s (ring_mul s b b') (ring_1 s):B`]
        IN_RING_IDEAL_NEG) THEN
      ASM_SIMP_TAC[RING_NEG_SUB; RING_MUL; RING_1; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_coset s Q (ring_mul s (a:B) b')` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_mul s (a:B) b'` THEN
      ASM_SIMP_TAC[RING_MUL]] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`subring_generated l (W:C->bool)`; `n:C->bool`;
                   `x:C`; `(i:B->C)(ring_mul s a b')`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_MUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN
    SUBGOAL_THEN
     `ring_sub l x ((i:B->C)(ring_mul s a b')) =
      ring_mul l x (i(ring_sub s (ring_1 s) (ring_mul s b b')))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhs(concl th) = `ring_mul l ((i:B->C) b) x`)) THEN
      MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP t
        (ASSUME `ring_homomorphism(s,l) (i:B->C)`)))
       [RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_1] THEN
      ASM_SIMP_TAC[RING_1; RING_MUL] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC(RING_RULE
       `!r x p q:C. ring_sub r x (ring_mul r (ring_mul r p x) q) =
                    ring_mul r x (ring_sub r (ring_1 r) (ring_mul r p q))`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (W:C->bool)`; `n:C->bool`; `x:C`;
                   `(i:B->C)(ring_sub s (ring_1 s) (ring_mul s b b'))`]
      IN_RING_IDEAL_LMUL) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; RING_SUB; RING_MUL;
                 RING_1];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `extension_degree(quotient_ring r P,
                     quotient_ring (subring_generated l (W:C->bool)) n)
                    ((ph:(B->bool)->(C->bool)) o
                     (g1:(A->bool)->(B->bool)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; MAXIMAL_IMP_RING_IDEAL] THEN
    MATCH_MP_TAC IMAGE_EQ THEN
    REWRITE_TAC[FORALL_IN_GSPEC; o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g1:(A->bool)->(B->bool)`; `ph:(B->bool)->(C->bool)`;
                 `quotient_ring r (P:A->bool)`; `quotient_ring s (Q:B->bool)`;
                 `quotient_ring (subring_generated l (W:C->bool)) n`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  ASM_REWRITE_TAC[field_extension] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ph:(B->bool)->(C->bool)`; `quotient_ring s (Q:B->bool)`;
                 `quotient_ring (subring_generated l (W:C->bool)) n`]
    EXTENSION_DEGREE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure B of a valuation subring v of k in an algebraic      *)
(* extension l: a multiple h(c) x is integral, so l is the field of          *)
(* fractions of B; when B is a finite v-algebra over a Dedekind (in          *)
(* particular DVR) v, B is a Dedekind domain, free of rank [l:k] when v is a *)
(* DVR. For l finite over k and v a DVR, every valuation subring of l over v *)
(* is a DVR, and one exists.                                                 *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_ELEMENT_LEADING_MULTIPLE = prove
 (`!(r:A ring) (l:B ring) h a z N.
        ring_homomorphism(r,l) h /\ z IN ring_carrier l /\
        (!i. a i IN ring_carrier r) /\ ~(N = 0) /\
        ring_sum l (0..N) (\i. ring_mul l (h(a i)) (ring_pow l z i)) = ring_0 l
        ==> integral_element (r,l) h (ring_mul l (h(a N)) z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. (h:A->B)((a:num->A) i) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x n. x IN ring_carrier r ==> (h:A->B)(ring_pow r x n) = ring_pow l (h x) n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(r,l) (h:A->B)`)) THEN
  MP_TAC(MATCH_MP INTEGRAL_ELEMENT_ALT (ASSUME
   `ring_homomorphism(r,l) (h:A->B)`)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_SIMP_TAC[RING_MUL] THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`;
    `\i. if i = N then ring_1 r
         else ring_mul r ((a:num->A) i) (ring_pow r (a N) (N - 1 - i))`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_POW];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul l (ring_pow l ((h:A->B)((a:num->A) N)) (N - 1))
      (ring_sum l (0..N) (\i. ring_mul l (h(a i)) (ring_pow l z i)))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW]] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_POW] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_pow l ((h:A->B)((a:num->A) N)) N =
      ring_mul l (ring_pow l (h(a N)) (N - 1)) (h(a N))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `(N:num) = (N - 1) + 1`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r p q x:B. ring_mul r (ring_1 r) (ring_mul r (ring_mul r p q) x) =
                  ring_mul r p (ring_mul r q x)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_POW] THEN
  SUBGOAL_THEN
   `ring_pow l ((h:A->B)((a:num->A) N)) (N - 1) =
    ring_mul l (ring_pow l (h(a N)) (N - 1 - i)) (ring_pow l (h(a N)) i)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!r b p q y:B. ring_mul r (ring_mul r b p) (ring_mul r q y) =
                  ring_mul r (ring_mul r p q) (ring_mul r b y)`) THEN
  ASM_SIMP_TAC[RING_POW]);;

let VALUATION_SUBRING_INTEGRAL_MULTIPLE = prove
 (`!(h:A->B) k l v x.
        algebraic_extension(k,l) h /\ valuation_subring k v /\
        x IN ring_carrier l
        ==> ?c. c IN v /\ ~(c = ring_0 k) /\
                integral_element (subring_generated k v,l) h
                  (ring_mul l (h c) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `!y:A. y IN v ==> y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k ==> ((h:A->B) y = ring_0 l <=> y = ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `x:B`]
    VALUATION_SUBRING_ALGEBRAIC_RELATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `a:num->A`
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPEC `\i. i <= d /\ ~((a:num->A) i = ring_0 k)` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field];
      EXISTS_TAC `d:num` THEN SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_sum l (0..N) (\i. ring_mul l ((h:A->B)((a:num->A) i))
                                      (ring_pow l x i)) = ring_0 l`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum l (0..d) (\i. ring_mul l ((h:A->B)((a:num->A) i))
                                        (ring_pow l x i))` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:num->A) i = ring_0 k` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN ASM_ARITH_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N = (0:num))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((a:num->A) N = ring_0 k)` THEN
    UNDISCH_TAC
     `ring_sum l (0..N) (\i. ring_mul l ((h:A->B)((a:num->A) i))
                                        (ring_pow l x i)) = ring_0 l` THEN
    ASM_REWRITE_TAC[NUMSEG_SING; RING_SUM_SING; ring_pow] THEN
    SUBGOAL_THEN `(h:A->B)((a:num->A) 0) IN ring_carrier l` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:A ring` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  EXISTS_TAC `(a:num->A) N` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_ELEMENT_LEADING_MULTIPLE THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

let VALUATION_SUBRING_INTEGRAL_CLOSURE_FRACTIONS = prove
 (`!(h:A->B) k l v.
        algebraic_extension(k,l) h /\ valuation_subring k v
        ==> field_of_fractions
             (subring_generated l
               {x | integral_element (subring_generated k v,l) h x},l) I`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  ABBREV_TAC
   `B = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(B:B->bool) subring_of l /\ (!y:A. y IN v ==> h y IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_FROM_SUBRING_GENERATED THEN
    REWRITE_TAC[RING_MONOMORPHISM_I];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `x:B`]
    VALUATION_SUBRING_INTEGRAL_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_mul l ((h:A->B) c) x IN B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ring_mul l ((h:A->B) c) x`; `(h:A->B) c`] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               I_THM]);;

(* Noetherian (NOETHERIAN_FINITE_TYPE_ALGEBRA), integrally closed
   (INTEGRALLY_CLOSED_INTEGRAL_CLOSURE), and a nonzero prime contracts to a
   nonzero prime (incomparability), which is maximal, so it is maximal
   (MAXIMAL_IDEAL_INTEGRAL_EXTENSION). *)
let DEDEKIND_INTEGRAL_CLOSURE_FINITE = prove
 (`!(r:A ring) (l:B ring) f.
        dedekind_domain r /\ field l /\ ring_monomorphism(r,l) f /\
        finite_algebra
         (r,subring_generated l {x | integral_element (r,l) f x}) f
        ==> dedekind_domain
             (subring_generated l {x | integral_element (r,l) f x})`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r ==> (f:A->B) a IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated l ic) (f:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(subring_generated l (ic:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[dedekind_domain] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NOETHERIAN_FINITE_TYPE_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->B`] THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN] THEN
    MATCH_MP_TAC FINITE_IMP_FINITE_TYPE_ALGEBRA THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "ic" THEN MATCH_MP_TAC INTEGRALLY_CLOSED_INTEGRAL_CLOSURE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_extension (r,subring_generated l ic) (f:A->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[integral_extension] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN REWRITE_TAC[IN_INTEGRAL_CLOSURE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                 `p:B->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `subring_generated l (ic:B->bool)` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC `~(p = {ring_0(subring_generated l (ic:B->bool))})` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_EXTENSION_INCOMPARABILITY THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`] THEN
  ASM_REWRITE_TAC[PRIME_IDEAL_0] THEN CONJ_TAC THENL
   [REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; IN_SING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_0]]);;

let FREE_BASIS_INTO_SUBRING_GENERATED = prove
 (`!(r:A ring) (l:B ring) h s n w.
        s subring_of l /\ ring_homomorphism(r,l) h /\
        (!a. a IN ring_carrier r ==> h a IN s) /\ (!i. i < n ==> w i IN s)
        ==> (free_basis (r,subring_generated l s) h n w <=>
             (!x. x IN s
                  ==> ?c. (!i. i < n ==> c i IN ring_carrier r) /\
                          x = ring_sum l {i | i < n}
                                (\i. ring_mul l (h(c i)) (w i))) /\
             (!c. (!i. i < n ==> c i IN ring_carrier r) /\
                  ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) (w i)) =
                  ring_0 l
                  ==> !i. i < n ==> c i = ring_0 r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. (!i. i < n ==> c i IN ring_carrier r)
        ==> ring_sum (subring_generated l s) {i | i < n}
              (\i. ring_mul l ((h:A->B)(c i)) (w i)) =
            ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) ((w:num->B) i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i < (n:num)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_MESON_TAC[]);;

let VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS = prove
 (`!(h:A->B) k l v.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h
        ==> ?w. free_basis
                 (subring_generated k v,
                  subring_generated l
                   {x | integral_element (subring_generated k v,l) h x})
                 h (extension_degree(k,l) h) w /\
                free_basis (k,l) h (extension_degree(k,l) h) w`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `B = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_homomorphism] o
    check (fun th -> concl th = `ring_homomorphism(k,l) (h:A->B)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `!y:A. y IN v ==> y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k ==> ((h:A->B) y = ring_0 l <=> y = ring_0 k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(B:B->bool) subring_of l /\ (!y:A. y IN v ==> h y IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN B ==> z IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `B:B->bool`] SUBRING_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated k v,subring_generated l B) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  (* a module basis of B over v, as a free basis *)
  SUBGOAL_THEN
   `?b. FINITE b /\
        module_basis (subring_generated k (v:A->bool))
         (algebra_module (subring_generated k v,subring_generated l B)
                         (h:A->B)) (b:B->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[algebra_module] THEN
    MATCH_MP_TAC PID_TORSION_FREE_FREE THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[DVR];
      MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                     `subring_generated l (B:B->bool)`; `h:A->B`]
        MODULE_ALGEBRA_MODULE) THEN
      ASM_REWRITE_TAC[algebra_module];
      UNDISCH_TAC
       `finite_algebra(subring_generated k v,subring_generated l B)
                       (h:A->B)` THEN
      SIMP_TAC[finite_algebra; algebra_module];
      ALL_TAC] THEN
    REWRITE_TAC[algebra_module; module_torsion; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `x:B` THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a`; `x:B`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0] THEN
      EXISTS_TAC `ring_1 k:A` THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_RZERO] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_1 THEN ASM_REWRITE_TAC[];
        ASM_SMT_TAC[field]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `subring_generated l (B:B->bool)`; `h:A->B`; `b:B->bool`]
    FREE_BASIS_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `N = CARD(b:B->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` (LABEL_TAC "fbv")) THEN
  SUBGOAL_THEN `!i. i < N ==> (w:num->B) i IN B` ASSUME_TAC THENL
   [USE_THEN "fbv" (MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < N ==> (w:num->B) i IN ring_carrier l` ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`;
                 `B:B->bool`; `N:num`; `w:num->B`]
    FREE_BASIS_INTO_SUBRING_GENERATED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    DISCH_THEN(fun th -> USE_THEN "fbv" (MP_TAC o EQ_MP th))] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vspan") (LABEL_TAC "vind")) THEN
  (* the basis of l over k *)
  SUBGOAL_THEN `free_basis (k,l) (h:A->B) N w` ASSUME_TAC THENL
   [REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `x:B`]
        VALUATION_SUBRING_INTEGRAL_MULTIPLE) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      USE_THEN "vspan" (MP_TAC o SPEC `ring_mul l ((h:A->B) c) x`) THEN
      ANTS_TAC THENL
       [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ~(c = ring_0 k)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `!i. i < N ==> (a:num->A) i IN ring_carrier k`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `\i. ring_mul k (ring_inv k c) ((a:num->A) i)` THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B)(ring_inv k c) IN ring_carrier l` ASSUME_TAC
      THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul l ((h:A->B)(ring_inv k c)) (h c) = ring_1 l`
      ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS `(h:A->B)(ring_mul k (ring_inv k c) c)` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_INV];
          SUBGOAL_THEN `ring_mul k (ring_inv k c) (c:A) = ring_1 k`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[FIELD_MUL_LINV]; ASM_REWRITE_TAC[]]];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul l ((h:A->B)(ring_inv k c)) (ring_mul l (h c) x)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `ring_mul l ((h:A->B) c) x`)) THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC];
      ALL_TAC] THEN
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`;
                   `{(c:num->A) i | i | i < N /\ ~(c i = ring_0 k)}`]
      VALUATION_SUBRING_FINITE_MINIMUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < N}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_IN_GSPEC; FORALL_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:num->A) j IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "vind" (MP_TAC o SPEC
      `\i. ring_mul k (ring_inv k ((c:num->A) j)) (c i)`) THEN
    REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(c:num->A) i = ring_0 k` THENL
       [ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV] THEN
        MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ring_div"))
            (concl th))) THEN
      ASM_REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `(c:num->A) i IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_SYM; RING_INV];
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul l ((h:A->B)(ring_inv k ((c:num->A) j)))
          (ring_sum l {i | i < N}
             (\i. ring_mul l (h(c i)) ((w:num->B) i)))` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV]] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_INV];
        ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(c:num->A) i IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL; RING_MUL_ASSOC];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `j:num` THEN
      ASM_SIMP_TAC[FIELD_MUL_LINV] THEN ASM_SMT_TAC[field]];
    ALL_TAC] THEN
  SUBGOAL_THEN `N = extension_degree(k,l) (h:A->B)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN EXISTS_TAC `w:num->B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w:num->B` THEN ASM_REWRITE_TAC[]);;

(* A DVR valuation subring v of k has a uniformizer p: every nonzero c IN
   k is p^j u, or c p^j = u, for a unit u of v, since the ideal (c) is a
   power of the maximal ideal (p) (DVR_IDEAL_MAXIMAL_POW,
   IDEAL_POW_PRINCIPAL). *)

let VALUATION_SUBRING_DVR_UNIFORMIZER = prove
 (`!(k:A ring) v.
        valuation_subring k v /\ DVR(subring_generated k v)
        ==> ?p. p IN v /\ ~(p = ring_0 k) /\ ~(ring_inv k p IN v) /\
                !c. c IN ring_carrier k /\ ~(c = ring_0 k)
                    ==> ?j u. u IN v /\ ring_inv k u IN v /\
                              (c = ring_mul k (ring_pow k p j) u \/
                               ring_mul k c (ring_pow k p j) = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `m = {x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated k v) (m:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DVR] o check (fun th ->
    concl th = `DVR(subring_generated k (v:A->bool))`)) THEN
  REWRITE_TAC[PID] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:A->bool` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `principal_ideal:(A ring)->(A->bool)->bool`))
        (concl th))) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; principal_ideal;
               CARRIER_SUBRING_GENERATED_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:A` THEN
  SUBGOAL_THEN `(p:A) IN m` ASSUME_TAC THENL
   [UNDISCH_TAC `ideal_generated (subring_generated k v) {p:A} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = ring_0(k:A ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~field(subring_generated k (v:A->bool))` THEN
    REWRITE_TAC[] THEN REWRITE_TAC[GSYM MAXIMAL_IDEAL_0] THEN
    SUBGOAL_THEN `{ring_0(subring_generated k v)} = (m:A->bool)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `ideal_generated (subring_generated k v) {p:A} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[IDEAL_GENERATED_EQ_0] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_inv k (p:A) IN v)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:A) IN m` THEN
    REWRITE_TAC[SYM(ASSUME
     `{x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))} = m`)] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the nonzero elements of v *)
  SUBGOAL_THEN
   `!c:A. c IN v /\ ~(c = ring_0 k)
          ==> ?j u. u IN v /\ ring_inv k u IN v /\
                    c = ring_mul k (ring_pow k p j) u`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`;
                   `ideal_generated (subring_generated k v) {c:A}`]
      DVR_IDEAL_MAXIMAL_POW) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` MP_TAC) THEN
    REWRITE_TAC[SYM(ASSUME
     `ideal_generated (subring_generated k v) {p:A} = m`)] THEN
    SIMP_TAC[IDEAL_POW_PRINCIPAL; CARRIER_SUBRING_GENERATED_SUBRING;
             RING_POW_SUBRING_GENERATED; ASSUME `(v:A->bool) subring_of k`;
             ASSUME `(p:A) IN v`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `ring_pow k (p:A) n IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_divides (subring_generated k v) (ring_pow k p n) (c:A) /\
      ring_divides (subring_generated k v) c (ring_pow k (p:A) n)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[GSYM IN_IDEAL_GENERATED_SING_EQ;
                     CARRIER_SUBRING_GENERATED_SUBRING] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) = `ideal_generated (subring_generated k v) {c:A}`)) THEN
        ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF;
                     CARRIER_SUBRING_GENERATED_SUBRING];
        ASM_SIMP_TAC[GSYM IN_IDEAL_GENERATED_SING_EQ;
                     CARRIER_SUBRING_GENERATED_SUBRING] THEN
        ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF;
                     CARRIER_SUBRING_GENERATED_SUBRING]];
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u1:A` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `u2:A` STRIP_ASSUME_TAC)) THEN
    (* the two equations are cyclic: no ASM_ rewriting from here *)
    ASSUME_TAC(MP (SPEC `u1:A` (ASSUME `!x:A. x IN v ==> x IN ring_carrier k`))
                  (ASSUME `(u1:A) IN v`)) THEN
    ASSUME_TAC(MP (SPEC `u2:A` (ASSUME `!x:A. x IN v ==> x IN ring_carrier k`))
                  (ASSUME `(u2:A) IN v`)) THEN
    SUBGOAL_THEN `ring_mul k (u1:A) u2 = ring_1 k` ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `c:A`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[RING_1];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `c:A` THEN CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `ring_mul k (ring_mul k c u2) (u1:A)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC(RING_RULE
           `!r c u1 u2:A. ring_mul r c (ring_mul r u1 u2) =
                          ring_mul r (ring_mul r c u2) u1`) THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) && lhs(concl th) = `ring_pow k (p:A) n`)) THEN
          FIRST_X_ASSUM(ACCEPT_TAC o SYM o check (fun th ->
            is_eq(concl th) && lhs(concl th) = `c:A`))];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_RID THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (u1:A) = u2` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `u1:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_inv k (u1:A)`)) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:A` THEN STRIP_TAC THEN
  ASM_CASES_TAC `(c:A) IN v` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k (c:A) IN v /\ ~(ring_inv k c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_INV_EQ_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_inv k (c:A)` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `p:A`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(u = ring_0(k:A ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(ring_inv k (c:A) = ring_0 k)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`j:num`; `ring_inv k (u:A)`] THEN
  ASM_SIMP_TAC[RING_INV_INV; FIELD_UNIT] THEN DISJ2_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul k (c:A) (ring_mul k (ring_pow k p j) u)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(RING_RULE
     `!r c q u:A. ring_mul r u (ring_mul r c q) =
                  ring_mul r c (ring_mul r q u)`) THEN
    ASM_SIMP_TAC[RING_POW];
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ring_inv k (c:A)`)) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV]]);;

(* A criterion for a DVR: t IN w nonzero and not a unit, and for a fixed N
   > 0 every nonzero z has z^N = t^j u or z^N t^j = u with u a unit of w.
   A nonzero ideal is generated by an element z0 with z0^N = t^j0 u0 and
   j0 least, since (y / z0)^N IN w gives y / z0 IN w
   (VALUATION_SUBRING_POW_IN). *)

let VALUATION_SUBRING_POWERS_DVR = prove
 (`!(l:B ring) w t N.
        valuation_subring l w /\ t IN w /\ ~(t = ring_0 l) /\
        ~(ring_inv l t IN w) /\ ~(N = 0) /\
        (!z. z IN ring_carrier l /\ ~(z = ring_0 l)
             ==> ?j u. u IN w /\ ring_inv l u IN w /\
                       (ring_pow l z N = ring_mul l (ring_pow l t j) u \/
                        ring_mul l (ring_pow l z N) (ring_pow l t j) = u))
        ==> DVR(subring_generated l w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `!x:B. x IN w ==> x IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  (* in w only the first form occurs *)
  SUBGOAL_THEN
   `!z:B. z IN w /\ ~(z = ring_0 l)
          ==> ?j u. u IN w /\ ring_inv l u IN w /\
                    ring_pow l z N = ring_mul l (ring_pow l t j) u`
  (LABEL_TAC "first") THENL
   [X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `N:num`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:B`
      STRIP_ASSUME_TAC)) THENL
     [MAP_EVERY EXISTS_TAC [`j:num`; `u:B`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `j = (0:num)` THENL
     [MAP_EVERY EXISTS_TAC [`0:num`; `u:B`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ring_mul l (ring_pow l z N) (ring_pow l t j) = (u:B)` THEN
      ASM_SIMP_TAC[ring_pow; RING_MUL_RID; RING_MUL_LID; RING_POW];
      ALL_TAC] THEN
    UNDISCH_TAC `~(ring_inv l (t:B) IN w)` THEN
    MATCH_MP_TAC(TAUT `q ==> ~q ==> p`) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP
     (MESON[num_CASES] `!n. ~(n = 0) ==> ?m. n = SUC m`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `u:B`)) THEN
    SUBGOAL_THEN
     `ring_pow l (z:B) N IN ring_carrier l /\ ~(ring_pow l z N = ring_0 l) /\
      ring_pow l (t:B) i IN ring_carrier l /\ ~(ring_pow l t i = ring_0 l) /\
      (t:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv l (t:B) =
      ring_mul l (ring_pow l t i)
       (ring_mul l (ring_pow l z N)
         (ring_inv l (ring_mul l (ring_pow l z N) (ring_pow l t (SUC i)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f t y q:B.
           field f /\ t IN ring_carrier f /\ y IN ring_carrier f /\
           q IN ring_carrier f /\ ~(t = ring_0 f) /\ ~(y = ring_0 f) /\
           ~(q = ring_0 f)
           ==> ring_inv f t =
               ring_mul f q (ring_mul f y
                 (ring_inv f (ring_mul f y (ring_mul f t q))))`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW];
    ALL_TAC] THEN
  REWRITE_TAC[DVR; PID] THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_IMP_LOCAL] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[VALUATION_SUBRING_IMP_VALUATION_RING;
                  VALUATION_RING_IMP_INTEGRAL_DOMAIN];
    ALL_TAC;
    DISCH_TAC THEN UNDISCH_TAC `~(ring_inv l (t:B) IN w)` THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `t:B`]
      RING_UNIT_SUBRING_OF_FIELD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[FIELD_UNIT; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED]] THEN
  X_GEN_TAC `J:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[principal_ideal] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  SUBGOAL_THEN `!x:B. x IN J ==> x IN w` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC `J = {ring_0(l:B ring)}` THENL
   [EXISTS_TAC `ring_0(l:B ring)` THEN ASM_SIMP_TAC[IN_SUBRING_0] THEN
    MP_TAC(ISPEC `subring_generated l (w:B->bool)` IDEAL_GENERATED_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `?z:B. z IN J /\ ~(z = ring_0 l)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(J = {ring_0(l:B ring)})` THEN
    MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`] THEN
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `J:B->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?j y u:B. y IN J /\ ~(y = ring_0 l) /\ u IN w /\ ring_inv l u IN w /\
              ring_pow l y N = ring_mul l (ring_pow l t j) u`
  MP_TAC THENL
   [USE_THEN "first" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:B`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `z:B`; `u:B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN BETA_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `z0:B` (X_CHOOSE_THEN `u0:B` STRIP_ASSUME_TAC))
   (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `(z0:B) IN w /\ z0 IN ring_carrier l /\ (u0:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `z0:B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN w /\ y IN ring_carrier l` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; CARRIER_SUBRING_GENERATED_SUBRING;
               ring_divides; CONJUNCT2 SUBRING_GENERATED] THEN
  ASM_CASES_TAC `y = ring_0(l:B ring)` THENL
   [EXISTS_TAC `ring_0(l:B ring)` THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO];
    ALL_TAC] THEN
  USE_THEN "first" (MP_TAC o SPEC `y:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `j0 <= (j:num)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    REMOVE_THEN "min" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`y:B`; `u:B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(u0 = ring_0(l:B ring))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(z0 = ring_0(l:B ring))` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_pow l (z0:B) N = ring_mul l (ring_pow l t j0) (ring_0 l)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN ring_carrier l /\ (u:B) IN ring_carrier l /\
    ring_pow l (t:B) j0 IN ring_carrier l /\
    ~(ring_pow l (t:B) j0 = ring_0 l) /\
    ring_pow l (t:B) (j - j0) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  EXISTS_TAC `ring_div l (y:B) z0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VALUATION_SUBRING_POW_IN THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `N:num`] THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    SUBGOAL_THEN
     `ring_pow l (ring_div l y z0) N =
      ring_mul l (ring_pow l (t:B) (j - j0))
                 (ring_mul l u (ring_inv l u0))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_pow l (t:B) j =
        ring_mul l (ring_pow l t j0) (ring_pow l t (j - j0))`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b u u0:B.
           field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
           u IN ring_carrier f /\ u0 IN ring_carrier f /\
           ~(a = ring_0 f) /\ ~(u0 = ring_0 f)
           ==> ring_mul f (ring_mul f (ring_mul f a b) u)
                          (ring_inv f (ring_mul f a u0)) =
               ring_mul f b (ring_mul f u (ring_inv f u0))`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[IN_SUBRING_POW] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[ring_div] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f y z:B.
         field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
         ~(z = ring_0 f)
         ==> y = ring_mul f z (ring_mul f y (ring_inv f z))`,
      FIELD_TAC))) THEN
    ASM_REWRITE_TAC[]]);;

(* For l finite over k, every valuation subring w of l over a DVR
   valuation subring v of k is a DVR, in any characteristic and with no
   hypothesis on B (the classical route avoiding Krull-Akizuki). With N =
   [l:k]!, a nonzero z has z^d / h(c) a unit for some 1 <= d <= [l:k]
   (VALUATION_SUBRING_POLY_ROOT_POWER with the minimal polynomial), so z^N
   is h(c^(N/d)) times a unit; c^(N/d) is a power of a uniformizer p of v
   times a unit or its inverse (VALUATION_SUBRING_DVR_UNIFORMIZER), and
   VALUATION_SUBRING_POWERS_DVR applies with t = h(p). *)

let VALUATION_SUBRING_FINITE_EXTENSION_DVR = prove
 (`!(h:A->B) k l v w.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\ valuation_subring l w /\
        (!y. y IN ring_carrier k ==> (h y IN w <=> y IN v))
        ==> DVR(subring_generated l w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  SUBGOAL_THEN
   `(!x:A. x IN v ==> x IN ring_carrier k) /\
    (!x:B. x IN w ==> x IN ring_carrier l) /\
    (!y:A. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l) /\
    (!y:A. y IN ring_carrier k ==> (h y = ring_0 l <=> y = ring_0 k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET; RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k ==> ring_inv l ((h:A->B) y) = h(ring_inv k y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A. u IN v /\ ring_inv k u IN v
          ==> (h:A->B) u IN w /\ ring_inv l (h u) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ring_inv k u IN ring_carrier k`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`] VALUATION_SUBRING_DVR_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(p:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `N = FACT(extension_degree(k,l) (h:A->B))` THEN
  SUBGOAL_THEN `~((N:num) = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[FACT_NZ]; ALL_TAC] THEN
  MATCH_MP_TAC VALUATION_SUBRING_POWERS_DVR THEN
  MAP_EVERY EXISTS_TAC [`(h:A->B) p`; `N:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `algebraic_over (k,l) (h:A->B) z` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    REWRITE_TAC[algebraic_extension] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:B->bool`; `z:B`;
                 `minimal_polynomial (k,l) (h:A->B) z`]
    VALUATION_SUBRING_POLY_ROOT_POWER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_IN_CARRIER;
                 MINIMAL_POLYNOMIAL_VANISHES] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `z:B`]
      MINIMAL_POLYNOMIAL_NONZERO) THEN
    ASM_REWRITE_TAC[POLY_RING_CLAUSES];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `d <= extension_degree(k,l) (h:A->B)` ASSUME_TAC THENL
   [TRANS_TAC LE_TRANS `poly_deg k (minimal_polynomial (k,l) (h:A->B) z)` THEN
    ASM_SIMP_TAC[MINIMAL_POLYNOMIAL_DEG_LE_EXTENSION_DEGREE];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e:num. (N:num) = d * e` (X_CHOOSE_THEN `e:num` (LABEL_TAC "Nde")) THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[GSYM divides] THEN
    MATCH_MP_TAC DIVIDES_FACT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `U = ring_div l (ring_pow l z d) ((h:A->B) c)` THEN
  SUBGOAL_THEN `(U:B) IN w` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (U:B) IN w /\ U IN ring_carrier l /\ ~(U = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `U:B`]
      RING_UNIT_SUBRING_OF_FIELD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l z d = ring_mul l (U:B) ((h:A->B) c)`
  ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
     (`!f a b:B.
         field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
         ~(b = ring_0 f)
         ==> a = ring_mul f (ring_div f a b) b`,
      FIELD_TAC))) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l z N =
    ring_mul l (ring_pow l (U:B) e) ((h:A->B)(ring_pow k c e))`
  ASSUME_TAC THENL
   [REMOVE_THEN "Nde" SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM RING_POW_POW; RING_MUL_POW] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "Nde" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_pow k (c:A) e IN ring_carrier k /\ ~(ring_pow k c e = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l (U:B) e IN w /\ ring_inv l (ring_pow l U e) IN w /\
    ring_pow l U e IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_POW; RING_INV_POW; RING_POW]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow k (c:A) e` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `p:A`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h:A->B) u IN w /\ ring_inv l (h u) IN w /\ h u IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l ((h:A->B) p) j IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  DISCH_THEN DISJ_CASES_TAC THEN EXISTS_TAC `j:num` THENL
   [EXISTS_TAC `ring_mul l ((h:A->B) u) (ring_pow l (U:B) e)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_INV_MUL] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[RING_INV];
      DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(h:A->B)(ring_mul k (ring_pow k p j) u) =
        ring_mul l (ring_pow l (h p) j) (h u)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_SIMP_TAC[RING_POW];
        MATCH_MP_TAC(RING_RULE
         `!r a b c:B. ring_mul r a (ring_mul r b c) =
                      ring_mul r b (ring_mul r c a)`) THEN
        ASM_REWRITE_TAC[]]];
    EXISTS_TAC `ring_mul l (ring_pow l (U:B) e) ((h:A->B) u)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_INV_MUL] THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[RING_INV];
      DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rhs(concl th) = `u:A`)) THEN
      SUBGOAL_THEN
       `(h:A->B)(ring_mul k (ring_pow k c e) (ring_pow k p j)) =
        ring_mul l (h(ring_pow k c e)) (ring_pow l (h p) j)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_SIMP_TAC[RING_POW];
        MATCH_MP_TAC(RING_RULE
         `!r a b c:B. ring_mul r (ring_mul r a b) c =
                      ring_mul r a (ring_mul r b c)`) THEN
        ASM_SIMP_TAC[RING_POW]]]]);;

(* A valuation subring of l over v exists by
   Chevalley's extension theorem (VALUATION_SUBRING_EXTENSION) and is a
   DVR (VALUATION_SUBRING_FINITE_EXTENSION_DVR). *)

let VALUATION_SUBRING_DVR_EXTENSION = prove
 (`!(h:A->B) k l v.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v)
        ==> ?w. valuation_subring l w /\ DVR(subring_generated l w) /\
                !y. y IN ring_carrier k ==> (h y IN w <=> y IN v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                 `{x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}`]
    VALUATION_SUBRING_EXTENSION) THEN
  ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL; FINITE_IMP_FIELD_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B->bool` (X_CHOOSE_THEN `n:B->bool`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC VALUATION_SUBRING_FINITE_EXTENSION_DVR THEN
  MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `v:A->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Residue degrees of valuation subrings over v: for l finite over k, the    *)
(* residue degrees of distinct valuation subrings of l over v sum to at most *)
(* [l:k]; if some nonzero x of the maximal ideal of w has no h(c) x a unit   *)
(* (c nonzero), then 2 f <= [l:k]; and the residue of a quotient by a unit.  *)
(* ------------------------------------------------------------------------- *)

(* Approximants z x (x IN t) of type a x, in every W i and in N i for i
   other than a x, whose residues at each W i are independent over v in
   the lifted sense, are independent over k. A relation is normalized by a
   coefficient of least value (VALUATION_SUBRING_FINITE_MINIMUM) and
   reduced modulo N i for its type. *)

let VALUATION_SUBRINGS_RESIDUE_INDEPENDENT = prove
 (`!(h:A->B) k l v m (s:I->bool) W N (t:K->bool) a z c.
        field_extension(k,l) h /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\ FINITE t /\
        (!i. i IN s
             ==> valuation_subring l (W i) /\
                 maximal_ideal (subring_generated l (W i)) (N i) /\
                 (!y. y IN ring_carrier k ==> (h y IN W i <=> y IN v))) /\
        (!x. x IN t
             ==> a x IN s /\ (!i. i IN s ==> z x IN W i) /\
                 (!i. i IN s /\ ~(i = a x) ==> z x IN N i)) /\
        (!i d. i IN s /\ (!x. x IN t /\ a x = i ==> d x IN v) /\
               ring_sum l {x | x IN t /\ a x = i}
                          (\x. ring_mul l (h(d x)) (z x)) IN N i
               ==> !x. x IN t /\ a x = i ==> d x IN m) /\
        (!x. x IN t ==> c x IN ring_carrier k) /\
        ring_sum l t (\x. ring_mul l (h(c x)) (z x)) = ring_0 l
        ==> !x. x IN t ==> c x = ring_0 k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REFUTE_THEN(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y:A. y IN v ==> y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN t ==> (z:K->B) x IN ring_carrier l`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:K->I) x IN s /\ (z:K->B) x IN W(a x)` STRIP_ASSUME_TAC
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(W:I->B->bool) (a(x:K)) subring_of l` MP_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`;
                 `IMAGE (c:K->A) {x | x IN t /\ ~(c x = ring_0 k)}`]
    VALUATION_SUBRING_FINITE_MINIMUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_RESTRICT; IMAGE_EQ_EMPTY;
                 FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    REWRITE_TAC[EXISTS_IN_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:K` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(c:K->A) x0 IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = \x:K. ring_div k ((c:K->A) x) (c x0)` THEN
  SUBGOAL_THEN
   `(!x:K. x IN t ==> (d:K->A) x IN v) /\ d x0 = ring_1 k /\
    ring_sum l t (\x. ring_mul l ((h:A->B)(d x)) ((z:K->B) x)) = ring_0 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(c:K->A) x = ring_0 k` THENL
       [ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV; IN_SUBRING_0];
        ASM_SMT_TAC[]];
      ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:A->B)(ring_inv k ((c:K->A) x0)) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:K. x IN t ==> (h:A->B)((c:K->A) x) IN ring_carrier l`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l t (\x. ring_mul l ((h:A->B)(ring_div k ((c:K->A) x) (c x0)))
                                   ((z:K->B) x)) =
      ring_sum l t (\x. ring_mul l (h(ring_inv k (c x0)))
                                   (ring_mul l (h(c x)) (z x)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
      REWRITE_TAC[ring_div] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP th
       (CONJ (MP (SPEC `x:K` (ASSUME
                  `!x:K. x IN t ==> (c:K->A) x IN ring_carrier k`))
                 (ASSUME `(x:K) IN t`))
             (MATCH_MP RING_INV (ASSUME `(c:K->A) x0 IN ring_carrier k`)))])
      THEN
      MATCH_MP_TAC(RING_RULE
       `!r a b c:B. ring_mul r (ring_mul r a b) c =
                    ring_mul r b (ring_mul r a c)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
                   `\x:K. ring_mul l ((h:A->B)((c:K->A) x)) ((z:K->B) x)`;
                   `(h:A->B)(ring_inv k ((c:K->A) x0))`; `t:K->bool`]
      RING_SUM_LMUL) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `d:K->A`)) THEN
  ABBREV_TAC `i0 = (a:K->I) x0` THEN
  SUBGOAL_THEN `(i0:I) IN s` ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `(W:I->B->bool) i0`; `(N:I->B->bool) i0`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i0:I`; `d:K->A`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `m:A->bool`)) (concl th) &&
    can (find_term ((=) `N:I->B->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `x0:K`) THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN t
          ==> ring_mul l ((h:A->B)((d:K->A) x)) ((z:K->B) x) IN
              ring_carrier l /\
              (~(a x = (i0:I)) ==> ring_mul l (h(d x)) (z x) IN N i0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(h:A->B)((d:K->A) x) IN (W:I->B->bool) i0` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_TAC THEN
      SUBGOAL_THEN `(z:K->B) x IN N(i0:I)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `t:K->bool`; `\x:K. (a:K->I) x = i0`;
                 `\x:K. ring_mul l ((h:A->B)((d:K->A) x)) ((z:K->B) x)`;
                 `\x:K. ring_mul l ((h:A->B)((d:K->A) x)) ((z:K->B) x)`]
    RING_SUM_CASES) THEN
  ASM_REWRITE_TAC[COND_ID] THEN
  ABBREV_TAC
   `S1 = ring_sum l {x:K | x IN t /\ a x = (i0:I)}
           (\x. ring_mul l ((h:A->B)((d:K->A) x)) ((z:K->B) x))` THEN
  ABBREV_TAC
   `S2 = ring_sum l {x:K | x IN t /\ ~(a x = (i0:I))}
           (\x. ring_mul l ((h:A->B)((d:K->A) x)) ((z:K->B) x))` THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN `(S2:B) IN N(i0:I)` ASSUME_TAC THENL
   [EXPAND_TAC "S2" THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`l:B ring`; `\y:B. y IN N(i0:I)`]
      RING_SUM_CLOSED)) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S1:B) IN ring_carrier l /\ (S2:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S1"; "S2"] THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S1:B) = ring_sub l (ring_0 l) S2` SUBST1_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r a b:B. ring_add r a b = ring_0 r ==> a = ring_sub r (ring_0 r) b`))
    THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[]]);;

(* Residue independence in the lifted form: for lifts y e IN w of a finite
   family bs of the residue field of w independent over that of v (by a
   compatible g), any d over v with sum h(d e) y e IN n has all d e IN m. *)

let VALUATION_SUBRING_RESIDUE_INDEPENDENT_LIFT = prove
 (`!(h:A->B) k l v m w n g (bs:(B->bool)->bool) y d.
        field_extension(k,l) h /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        valuation_subring l w /\ maximal_ideal (subring_generated l w) n /\
        (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
        ring_homomorphism(quotient_ring (subring_generated k v) m,
                          quotient_ring (subring_generated l w) n) g /\
        (!x. x IN v
             ==> g(ring_coset (subring_generated k v) m x) =
                 ring_coset (subring_generated l w) n (h x)) /\
        FINITE bs /\
        ring_independent (quotient_ring (subring_generated k v) m,
                          quotient_ring (subring_generated l w) n) g bs /\
        (!e. e IN bs
             ==> y e IN w /\ ring_coset (subring_generated l w) n (y e) = e) /\
        (!e. e IN bs ==> d e IN v) /\
        ring_sum l bs (\e. ring_mul l (h(d e)) (y e)) IN n
        ==> !e. e IN bs ==> d e IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `w:B->bool`; `n:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) (m:A->bool) /\
    ring_ideal (subring_generated l w) (n:B->bool) /\
    ring_carrier(subring_generated k v) = v /\
    ring_carrier(subring_generated l w) = w /\
    field(quotient_ring (subring_generated k v) m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; CARRIER_SUBRING_GENERATED_SUBRING;
                 FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN bs
        ==> (d:(B->bool)->A) e IN ring_carrier k /\
            (h:A->B)(d e) IN w /\ (y:(B->bool)->B) e IN w /\
            ring_mul l (h(d e)) (y e) IN w`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:(B->bool)->A) e IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (quotient_ring (subring_generated l w) n) bs
      (\e. ring_mul (quotient_ring (subring_generated l w) n)
             ((g:(A->bool)->(B->bool))
                (ring_coset (subring_generated k v) m
                   ((d:(B->bool)->A) e))) e) =
    ring_0 (quotient_ring (subring_generated l w) (n:B->bool))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_homomorphism(subring_generated l w,
                        quotient_ring (subring_generated l w) n)
                       (ring_coset (subring_generated l (w:B->bool)) n)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (quotient_ring (subring_generated l w) n) bs
        (\e. ring_coset (subring_generated l (w:B->bool)) n
               (ring_mul l ((h:A->B)((d:(B->bool)->A) e))
                           ((y:(B->bool)->B) e)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`subring_generated l (w:B->bool)`;
                     `quotient_ring (subring_generated l w) (n:B->bool)`;
                     `ring_coset (subring_generated l (w:B->bool)) n`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(h:A->B)((d:(B->bool)->A) e)`; `(y:(B->bool)->B) e`]) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\e. ring_mul l ((h:A->B)((d:(B->bool)->A) e)) ((y:(B->bool)->B) e)`;
      `bs:(B->bool)->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
       `ring_homomorphism(subring_generated l w,
                          quotient_ring (subring_generated l w) n)
                         (ring_coset (subring_generated l (w:B->bool)) n)`)))
    THEN
    ASM_SIMP_TAC[o_DEF] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_sum (subring_generated l w) bs
        (\e. ring_mul l ((h:A->B)((d:(B->bool)->A) e)) ((y:(B->bool)->B) e)) =
      ring_sum l bs (\e. ring_mul l (h(d e)) (y e))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l bs (\e. ring_mul l ((h:A->B)((d:(B->bool)->A) e))
                                    ((y:(B->bool)->B) e)) IN w`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:(A->bool)->(B->bool)`;
                 `quotient_ring (subring_generated k v) (m:A->bool)`;
                 `quotient_ring (subring_generated l w) (n:B->bool)`;
                 `bs:(B->bool)->bool`]
    RING_INDEPENDENT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `\e. ring_coset (subring_generated k v) m ((d:(B->bool)->A) e)` o
   CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `e:B->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(d:(B->bool)->A) e` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:B->bool` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

(* The count: for distinct valuation subrings W i of l over v (l finite
   over k) and finite families bs i in their residue fields, independent
   over the residue field of v by compatible maps g i, the sum of the
   CARD(bs i) is at most [l:k]. Each e IN bs i lifts to an approximant in
   every W j, in N j for j other than i
   (VALUATION_SUBRINGS_APPROXIMATION), and the approximants are distinct
   and independent over k. *)

let VALUATION_SUBRINGS_RESIDUE_INDEPENDENT_CARD = prove
 (`!(h:A->B) k l v m (s:I->bool) W N g bs.
        finite_extension(k,l) h /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\ FINITE s /\
        (!i. i IN s
             ==> valuation_subring l (W i) /\
                 maximal_ideal (subring_generated l (W i)) (N i) /\
                 (!y. y IN ring_carrier k ==> (h y IN W i <=> y IN v)) /\
                 ring_homomorphism
                  (quotient_ring (subring_generated k v) m,
                   quotient_ring (subring_generated l (W i)) (N i)) (g i) /\
                 (!x. x IN v
                      ==> g i (ring_coset (subring_generated k v) m x) =
                          ring_coset (subring_generated l (W i)) (N i)
                                     (h x)) /\
                 FINITE(bs i) /\
                 ring_independent
                  (quotient_ring (subring_generated k v) m,
                   quotient_ring (subring_generated l (W i)) (N i)) (g i)
                  (bs i)) /\
        (!i j. i IN s /\ j IN s /\ W i = W j ==> i = j)
        ==> nsum s (\i. CARD(bs i)) <= extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    check (fun th -> concl th = `field_extension(k,l) (h:A->B)`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!j:I. j IN s
          ==> (W j) subring_of (l:B ring) /\ (N j) SUBSET W j /\
              ring_0 l IN N j /\ ~(ring_1 l IN N j) /\
              (!y z. y IN N j /\ z IN N j
                     ==> ring_add l y z IN N j /\ ring_sub l y z IN N j) /\
              (!y z. y IN W j /\ z IN N j
                     ==> ring_mul l y z IN N j /\ ring_mul l z y IN N j) /\
              (!y. y IN W j /\ ~(y IN N j)
                   ==> ~(y = ring_0 l) /\ ring_inv l y IN W j /\
                       ~(ring_inv l y IN N j)) /\
              (!y. y IN ring_carrier l /\ ~(y IN W j)
                   ==> ~(y = ring_0 l) /\ ring_inv l y IN N j)`
  (LABEL_TAC "cl") THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:I. j IN s
          ==> ring_ideal (subring_generated l (W j)) ((N:I->B->bool) j) /\
              ring_carrier(subring_generated l (W j)) = W j`
  (LABEL_TAC "id") THENL
   [X_GEN_TAC `j:I` THEN DISCH_TAC THEN
    USE_THEN "cl" (MP_TAC o SPEC `j:I`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the W j are pairwise incomparable *)
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s /\ (W:I->B->bool) i SUBSET W j ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(W:I->B->bool) i = W j`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC VALUATION_SUBRING_EXTENSIONS_INCOMPARABLE THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the lifts, by approximation *)
  SUBGOAL_THEN
   `!i e. i IN s /\ e IN bs i
          ==> ?x. x IN ring_carrier l /\
                  (!j. j IN s ==> x IN (W:I->B->bool) j) /\
                  (!j. j IN s /\ ~(j = i) ==> x IN N j) /\
                  ring_coset (subring_generated l (W i)) (N i) x = e`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:I`; `e:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "id" (MP_TAC o SPEC `i:I`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN
     `?y0:B. y0 IN W(i:I) /\
             ring_coset (subring_generated l (W i)) (N i) y0 = e`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(e:B->bool) IN
        ring_carrier (quotient_ring (subring_generated l (W(i:I))) (N i))`
      MP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `i:I` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> is_const t &&
                    fst(dest_const t) = "ring_independent")) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET o
          last o CONJUNCTS) THEN
        ASM SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `s:I->bool`; `W:I->B->bool`; `N:I->B->bool`;
                   `\j:I. if j = i then (y0:B) else ring_0 l`]
      VALUATION_SUBRINGS_APPROXIMATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `j:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `j:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cl" (MP_TAC o SPEC `j:I`) THEN ASM_SIMP_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `j:I` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:I`) THEN ASM_SIMP_TAC[RING_SUB_RZERO];
      FIRST_X_ASSUM(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `e:B->bool`)) THEN
      MP_TAC(ISPECL [`subring_generated l (W(i:I)):B ring`;
                     `(N:I->B->bool) i`; `x:B`; `y0:B`] RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `z:I->(B->bool)->B`) THEN
  ABBREV_TAC `t = {(i,e) | (i:I) IN s /\ (e:B->bool) IN bs i}` THEN
  SUBGOAL_THEN `FINITE(t:I#(B->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p:I#(B->bool). p IN t <=> FST p IN s /\ SND p IN bs (FST p)`
  ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM];
    ALL_TAC] THEN
  (* the approximants are distinct *)
  SUBGOAL_THEN
   `!p1 p2. p1 IN t /\ p2 IN t /\
            (z:I->(B->bool)->B) (FST p1) (SND p1) = z (FST p2) (SND p2)
            ==> p1 = p2`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i1:I`; `e1:B->bool`; `i2:I`; `e2:B->bool`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(MP (SPECL [`i1:I`; `e1:B->bool`] th)
                (CONJ (ASSUME `(i1:I) IN s`)
                      (ASSUME `(e1:B->bool) IN bs (i1:I)`))) THEN
      MP_TAC(MP (SPECL [`i2:I`; `e2:B->bool`] th)
                (CONJ (ASSUME `(i2:I) IN s`)
                      (ASSUME `(e2:B->bool) IN bs (i2:I)`)))) o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `z:I->(B->bool)->B`)) (concl th)))
    THEN
    ASM_CASES_TAC `i1:I = i2` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(z:I->(B->bool)->B) i2 e2 IN N(i2:I)` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "id" (MP_TAC o SPEC `i2:I`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i2:I` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "ring_independent")) (concl th)))
    THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_INDEPENDENT_NONZERO o
      last o CONJUNCTS) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(e2:B->bool) = ring_0
       (quotient_ring (subring_generated l (W(i2:I))) (N i2))`
    (SUBST1_TAC o SYM) THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0] THEN
      TRANS_TAC EQ_TRANS
       `ring_coset (subring_generated l (W(i2:I))) (N i2)
                   ((z:I->(B->bool)->B) i2 e2)` THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(ring_ideal (subring_generated l (W(i2:I))) ((N:I->B->bool) i2) \/
         N i2 subring_of subring_generated l (W i2)) /\
        (z:I->(B->bool)->B) i2 e2 IN ring_carrier(subring_generated l (W i2))`
      MP_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_COSET_EQ_IDEAL th]) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* their independence *)
  SUBGOAL_THEN
   `!c. (!p. p IN t ==> c p IN ring_carrier k) /\
        ring_sum l t (\p. ring_mul l ((h:A->B)(c p))
                           ((z:I->(B->bool)->B) (FST p) (SND p))) =
        ring_0 l
        ==> !p:I#(B->bool). p IN t ==> c p = ring_0 k`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                   `m:A->bool`; `s:I->bool`; `W:I->B->bool`; `N:I->B->bool`;
                   `t:I#(B->bool)->bool`; `FST:I#(B->bool)->I`;
                   `\p:I#(B->bool). (z:I->(B->bool)->B) (FST p) (SND p)`;
                   `c:I#(B->bool)->A`]
      VALUATION_SUBRINGS_RESIDUE_INDEPENDENT) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `p:I#(B->bool)` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:I`; `d:I#(B->bool)->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!e. e IN bs (i:I) ==> (d:I#(B->bool)->A) (i,e) IN m`
    MP_TAC THENL
     [MP_TAC(ISPECL
       [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `m:A->bool`;
        `(W:I->B->bool) i`; `(N:I->B->bool) i`;
        `(g:I->(A->bool)->(B->bool)) i`; `(bs:I->(B->bool)->bool) i`;
        `(z:I->(B->bool)->B) i`; `\e. (d:I#(B->bool)->A) (i,e)`]
       VALUATION_SUBRING_RESIDUE_INDEPENDENT_LIFT) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FST; SND] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "ring_sum")) (concl th) &&
        can (find_term ((=) `(N:I->B->bool) i`)) (concl th))) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sum l (IMAGE (\e. (i:I),(e:B->bool)) (bs i))
          (\p. ring_mul l ((h:A->B)((d:I#(B->bool)->A) p))
                          ((z:I->(B->bool)->B) (FST p) (SND p)))` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN
        ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; IN_IMAGE; PAIR_EQ;
                        FST; SND] THEN
        MP_TAC(ASSUME `(i:I) IN s`) THEN MESON_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
      ANTS_TAC THENL [REWRITE_TAC[PAIR_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF; FST; SND];
      ASM_REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* the count *)
  ABBREV_TAC
   `S = IMAGE (\p:I#(B->bool). (z:I->(B->bool)->B) (FST p) (SND p)) t` THEN
  SUBGOAL_THEN `ring_independent (k,l) (h:A->B) S` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:B->bool`]
      RING_INDEPENDENT_FINITE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
      ASM_SIMP_TAC[FINITE_IMAGE];
      DISCH_THEN SUBST1_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `c:B->A` THEN STRIP_TAC THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\p:I#(B->bool). (c:B->A)
                     ((z:I->(B->bool)->B) (FST p) (SND p))` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "ring_sum")) (concl th))) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `p:I#(B->bool)` THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0(l:B ring)`)) THEN
    EXPAND_TAC "S" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:B->bool`]
    RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(ARITH_RULE `a:num = b ==> b <= n ==> a <= n`) THEN
  EXPAND_TAC "S" THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o rand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[] THEN ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC]
  THEN
  TRANS_TAC EQ_TRANS `nsum s (\i:I. nsum (bs i) (\e:B->bool. (1:num)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC CARD_EQ_NSUM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:I->bool`; `bs:I->(B->bool)->bool`;
                 `\i:I e:B->bool. (1:num)`] NSUM_NSUM_PRODUCT) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  REWRITE_TAC[LAMBDA_PAIR_THM]);;

(* For l finite over k and distinct valuation subrings W i of l over v (i
   IN s, s finite), with compatible maps g i between the residue fields,
   each residue extension is finite and the sum of their degrees is at
   most [l:k]. An independent family in one residue field has at most
   [l:k] elements by the count, so the ring matroid is finite-dimensional
   (MATROID_DIMENSION_LE_INDEPENDENT_BOUND); then the count on bases. *)

let VALUATION_SUBRINGS_RESIDUE_DEGREE_SUM_LE = prove
 (`!(h:A->B) k l v m (s:I->bool) W N g.
        finite_extension(k,l) h /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\ FINITE s /\
        (!i. i IN s
             ==> valuation_subring l (W i) /\
                 maximal_ideal (subring_generated l (W i)) (N i) /\
                 (!y. y IN ring_carrier k ==> (h y IN W i <=> y IN v)) /\
                 ring_homomorphism
                  (quotient_ring (subring_generated k v) m,
                   quotient_ring (subring_generated l (W i)) (N i)) (g i) /\
                 (!x. x IN v
                      ==> g i (ring_coset (subring_generated k v) m x) =
                          ring_coset (subring_generated l (W i)) (N i)
                                     (h x))) /\
        (!i j. i IN s /\ j IN s /\ W i = W j ==> i = j)
        ==> (!i. i IN s
                 ==> finite_extension
                      (quotient_ring (subring_generated k v) m,
                       quotient_ring (subring_generated l (W i)) (N i))
                      (g i)) /\
            nsum s (\i. extension_degree
                         (quotient_ring (subring_generated k v) m,
                          quotient_ring (subring_generated l (W i)) (N i))
                         (g i))
            <= extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:I. i IN s
          ==> field_extension
               (quotient_ring (subring_generated k v) m,
                quotient_ring (subring_generated l (W i)) (N i))
               ((g:I->(A->bool)->(B->bool)) i)`
  (LABEL_TAC "fe") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `(i:I) IN s`) o SPEC `i:I` o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `g:I->(A->bool)->(B->bool)`)) (concl th))) THEN
    SUBGOAL_THEN
     `ring_ideal (subring_generated k v) (m:A->bool) /\
      ring_ideal (subring_generated l ((W:I->B->bool) i)) ((N:I->B->bool) i)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    ASM_SIMP_TAC[field_extension; FIELD_QUOTIENT_RING] THEN
    MP_TAC(ISPECL
     [`quotient_ring (subring_generated k v) (m:A->bool)`;
      `quotient_ring (subring_generated l ((W:I->B->bool) i))
                     ((N:I->B->bool) i)`;
      `(g:I->(A->bool)->(B->bool)) i`] FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
    MATCH_MP_TAC(TAUT `~p ==> (p \/ q ==> q)`) THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_1(quotient_ring (subring_generated k v) (m:A->bool))`) THEN
    REWRITE_TAC[RING_1] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
     `ring_homomorphism
       (quotient_ring (subring_generated k v) m,
        quotient_ring (subring_generated l ((W:I->B->bool) i))
                      ((N:I->B->bool) i))
       ((g:I->(A->bool)->(B->bool)) i)`)] THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
    ALL_TAC] THEN
  (* independent families are bounded by [l:k] *)
  SUBGOAL_THEN
   `!i bs. i IN s /\
           ring_independent
            (quotient_ring (subring_generated k v) m,
             quotient_ring (subring_generated l ((W:I->B->bool) i)) (N i))
            ((g:I->(A->bool)->(B->bool)) i) bs
           ==> FINITE bs /\ CARD bs <= extension_degree(k,l) (h:A->B)`
  (LABEL_TAC "bd") THENL
   [MAP_EVERY X_GEN_TAC [`i:I`; `bs:(B->bool)->bool`] THEN STRIP_TAC THEN
    ASM_CASES_TAC
     `FINITE(bs:(B->bool)->bool) /\ CARD bs <= extension_degree(k,l) (h:A->B)`
    THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`extension_degree(k,l) (h:A->B) + 1`;
                   `bs:(B->bool)->bool`] CHOOSE_SUBSET_STRONG) THEN
    ANTS_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC
       `~(FINITE(bs:(B->bool)->bool) /\
          CARD bs <= extension_degree(k,l) (h:A->B))` THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `bs':(B->bool)->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
      `m:A->bool`; `s:I->bool`; `W:I->B->bool`; `N:I->B->bool`;
      `g:I->(A->bool)->(B->bool)`;
      `\j:I. if j = i then (bs':(B->bool)->bool) else {}`]
      VALUATION_SUBRINGS_RESIDUE_INDEPENDENT_CARD)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:I` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[FINITE_EMPTY; RING_INDEPENDENT_EMPTY] THEN
      ASM_SMT_TAC[HAS_SIZE; RING_INDEPENDENT_MONO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `nsum s (\j:I. CARD (if j = i then (bs':(B->bool)->bool) else {})) =
      extension_degree(k,l) (h:A->B) + 1`
    SUBST1_TAC THENL
     [REWRITE_TAC[COND_RAND; CARD_CLAUSES] THEN
      ASM_REWRITE_TAC[NSUM_DELTA] THEN ASM_SMT_TAC[HAS_SIZE];
      ARITH_TAC];
    ALL_TAC] THEN
  (* each residue extension is finite *)
  SUBGOAL_THEN
   `!i:I. i IN s
          ==> finite_extension
               (quotient_ring (subring_generated k v) m,
                quotient_ring (subring_generated l (W i)) (N i))
               ((g:I->(A->bool)->(B->bool)) i)`
  (LABEL_TAC "fin") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "fe" (fun th -> ASSUME_TAC(MP (SPEC `i:I` th)
                                           (ASSUME `(i:I) IN s`))) THEN
    ASM_REWRITE_TAC[FINITE_EXTENSION_RING_MATROID] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MP_TAC(ISPECL
     [`ring_matroid
        (quotient_ring (subring_generated k v) (m:A->bool),
         quotient_ring (subring_generated l ((W:I->B->bool) i))
                       ((N:I->B->bool) i))
        ((g:I->(A->bool)->(B->bool)) i)`;
      `extension_degree(k,l) (h:A->B)`]
     MATROID_DIMENSION_LE_INDEPENDENT_BOUND) THEN
    ASM_SIMP_TAC[RING_MATROID_INDEPENDENT; RING_MONOMORPHISM_IMP_HOMOMORPHISM]
    THEN ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fin" ACCEPT_TAC; ALL_TAC] THEN
  (* the sum, on bases *)
  SUBGOAL_THEN
   `?bs. !i:I. i IN s
               ==> FINITE(bs i) /\
                   ring_basis
                    (quotient_ring (subring_generated k v) m,
                     quotient_ring (subring_generated l (W i)) (N i))
                    ((g:I->(A->bool)->(B->bool)) i) (bs i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "fin" (fun th -> MP_TAC(MP (SPEC `i:I` th)
                                        (ASSUME `(i:I) IN s`))) THEN
    REWRITE_TAC[FINITE_EXTENSION_BASIS] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`;
                 `m:A->bool`; `s:I->bool`; `W:I->B->bool`; `N:I->B->bool`;
                 `g:I->(A->bool)->(B->bool)`; `bs:I->(B->bool)->bool`]
    VALUATION_SUBRINGS_RESIDUE_INDEPENDENT_CARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_basis];
    ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE `a:num = b ==> b <= n ==> a <= n`) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EXTENSION_DEGREE_EQ_CARD_BASIS THEN
  USE_THEN "fe" (fun th -> MP_TAC(MP (SPEC `i:I` th)
                                      (ASSUME `(i:I) IN s`))) THEN
  REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* DVR valuation subrings in simple transcendental, finitely generated and   *)
(* function field extensions: the Gauss valuation subring is a DVR, a        *)
(* finitely generated extension has a DVR valuation subring over v, and in a *)
(* finite extension of k(x) every valuation subring containing h(k), other   *)
(* than l, is a DVR. Over a PID with a prime p, for l finite over k(j) and w *)
(* making P(j) a unit for every P not divisible by p, the residue degree of  *)
(* w over F(jbar) is at most [l:k(j)], with equality only if x / p IN w for  *)
(* x in the maximal ideal and for at most one such w.                        *)
(* ------------------------------------------------------------------------- *)

(* For l finite over k(x), a valuation subring w of l containing h(k), other
   than l, is a DVR (so a PID), in any characteristic. Taking y = x or 1/x
   in w (k(1/x) = k(x), SUBFIELD_GENERATED_INSERT_INV): if y is algebraic,
   l is finite over k and w = l (VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER);
   otherwise k[X] -> k(y) is a field of fractions
   (SUBFIELD_GENERATED_INSERT_FRACTIONS), the contraction V of w to k(y)
   contains the Dedekind domain k[y] and is not k(y), so it is the ring of
   the valuation at its centre (DEDEKIND_VALUATION_SUBRING_LOCALIZATION),
   a DVR (DEDEKIND_VALUATION_RING_DVR), and
   VALUATION_SUBRING_FINITE_EXTENSION_DVR gives w. *)

let VALUATION_SUBRING_FUNCTION_FIELD_DVR = prove
 (`!(h:A->B) k l w x.
        field_extension(k,l) h /\ x IN ring_carrier l /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        valuation_subring l w /\ (!c. c IN ring_carrier k ==> h c IN w) /\
        ~(w = ring_carrier l)
        ==> DVR(subring_generated l w)`,
  SUBGOAL_THEN
   `!(h:A->B) k l w x.
        field_extension(k,l) h /\ x IN ring_carrier l /\ x IN w /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        valuation_subring l w /\ (!c. c IN ring_carrier k ==> h c IN w) /\
        ~(w = ring_carrier l)
        ==> DVR(subring_generated l w)`
  ASSUME_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
      check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
    ASM_CASES_TAC `(x:B) IN w` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `x:B`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(x = ring_0(l:B ring))` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l (x:B) IN w` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`; `ring_inv l (x:B)`] THEN
    ASM_SIMP_TAC[RING_INV; SUBFIELD_GENERATED_INSERT_INV]] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  SUBGOAL_THEN `!y:B. y IN w ==> y IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `M = subfield_generated l (x INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `(x:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN ring_carrier M /\
    IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier M`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(M:B ring) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[SUBRING_SUBFIELD_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(M:B ring) /\ field_extension(k,M) (h:A->B) /\
    field_extension(M,l) (I:B->B) /\
    ring_carrier M SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; FIELD_EXTENSION_SUBFIELD_GENERATED;
                 RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
    EXPAND_TAC "M" THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  (* y algebraic: l is finite over k *)
  ASM_CASES_TAC `algebraic_over (k,l) (h:A->B) x` THENL
   [UNDISCH_TAC `~(w = ring_carrier(l:B ring))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
    SUBGOAL_THEN `(h:A->B) = I o h` SUBST1_TAC THENL
     [REWRITE_TAC[I_O_ID]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `M:B ring` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
      SUBFIELD_GENERATED_SIMPLE_ALGEBRAIC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the contraction V of w to M *)
  ABBREV_TAC `V = {y:B | y IN ring_carrier M /\ y IN w}` THEN
  SUBGOAL_THEN `valuation_subring M (V:B->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `l:B ring`; `w:B->bool`;
                   `{y:B | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}`]
      VALUATION_SUBRING_PREIMAGE) THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:B. y IN ring_carrier M ==> ((I:B->B) y IN w <=> y IN V)`
  ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN SIMP_TAC[IN_ELIM_THM; I_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `l:B ring`; `V:B->bool`; `w:B->bool`]
    VALUATION_SUBRING_FINITE_EXTENSION_DVR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  (* k[X] -> M is a field of fractions *)
  ABBREV_TAC `ev = poly_extend(k,M) (h:A->B) (\u:1. x)` THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> (ev:((1->num)->A)->B) p = poly_extend(k,l) h (\u:1. x) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "ev" THEN
    SUBGOAL_THEN `(M:B ring) = subring_generated l (ring_carrier M)`
    SUBST1_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(poly_ring k (:1),M) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ev" THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_of_fractions(poly_ring k (:1),M) (ev:((1->num)->A)->B)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_of_fractions; RING_MONOMORPHISM_ALT] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:(1->num)->A` THEN STRIP_TAC THEN
      REFUTE_THEN ASSUME_TAC THEN
      UNDISCH_TAC `~algebraic_over (k,l) (h:A->B) x` THEN
      REWRITE_TAC[algebraic_over] THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `q:(1->num)->A` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `ring_0(M:B ring)`)) THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "M" THEN
      REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
      ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`; `y:B`]
      SUBFIELD_GENERATED_INSERT_FRACTIONS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `P0:(1->num)->A` (X_CHOOSE_THEN `Q0:(1->num)->A`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`P0:(1->num)->A`; `Q0:(1->num)->A`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(poly_extend(k,l) (h:A->B) (\u:1. x)
           (ring_0(poly_ring k (:1))) = ring_0 l)` THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
      ASM_REWRITE_TAC[IN_UNIV];
      EXPAND_TAC "M" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `P0:(1->num)->A`)) (concl th))) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_REWRITE_TAC[POLY_EXTEND] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  (* the maximal ideal of V and k[x] SUBSET V *)
  MP_TAC(ISPECL [`M:B ring`; `V:B->bool`;
                 `{y:B | y IN V /\ (y = ring_0 M \/ ~(ring_inv M y IN V))}`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ev:((1->num)->A)->B) (ring_carrier(poly_ring k (:1))) SUBSET V`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `q:(1->num)->A` THEN DISCH_TAC THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "ev" THEN REWRITE_TAC[POLY_EXTEND]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_homomorphism(k,subring_generated l w) (h:A->B)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `w:B->bool`; `h:A->B`; `(:1)`;
                   `\u:1. (x:B)`; `q:(1->num)->A`]
      POLY_EXTEND_INTO_SUBRING_GENERATED) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_UNIV] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `subring_generated l (w:B->bool)`; `h:A->B`;
                   `q:(1->num)->A`; `\u:1. (x:B)`] POLY_EXTEND) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(V = ring_carrier(M:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(w = ring_carrier(l:B ring))` THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:B->B`; `M:B ring`; `l:B ring`; `w:B->bool`]
      VALUATION_SUBRING_ALGEBRAIC_EQ_CARRIER) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION; I_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `{y:B | y IN ring_carrier M /\ y IN w} = V` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (k:A ring) (:1)`; `M:B ring`;
                 `ev:((1->num)->A)->B`; `V:B->bool`;
                 `{y:B | y IN V /\ (y = ring_0 M \/ ~(ring_inv M y IN V))}`]
    DEDEKIND_VALUATION_SUBRING_LOCALIZATION) THEN
  ASM_SIMP_TAC[PID_IMP_DEDEKIND; PID_POLY_RING] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `V:B->bool`)) THEN
  MATCH_MP_TAC DEDEKIND_VALUATION_RING_DVR THEN
  ASM_SIMP_TAC[PID_IMP_DEDEKIND; PID_POLY_RING]);;

(* For w over v and f IN w, P(f) IN w for every polynomial P over v. *)

let VALUATION_SUBRING_POLY_EXTEND_IN = prove
 (`!(h:A->B) k l v w f p.
        field_extension(k,l) h /\ valuation_subring k v /\
        valuation_subring l w /\
        (!y. y IN ring_carrier k ==> (h y IN w <=> y IN v)) /\
        f IN w /\ p IN ring_carrier(poly_ring (subring_generated k v) (:1))
        ==> poly_extend(k,l) h (\u. f) p IN w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated k v,subring_generated l w) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED; SUBSET;
                 FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend(k,l) (h:A->B) (\u:1. f) p =
    poly_extend(subring_generated k v,subring_generated l w) h (\u. f) p`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `poly_extend(subring_generated k v,l) (h:A->B) (\u:1. f) p` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
      EXISTS_TAC `(:1)` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IN_UNIV];
      REWRITE_TAC[POLY_EXTEND_FROM_SUBRING_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `subring_generated l (w:B->bool)`; `h:A->B`;
                 `p:(1->num)->A`; `\u:1. (f:B)`] POLY_EXTEND) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

(* The contraction of a valuation subring w of l to k(j): if w lies over v
   and makes Q(j) a unit for every primitive Q over v, then w meets k(j)
   exactly in the Gauss ring of v (GAUSS_SUBRING), and every nonzero z of
   k(j) is h(c) u with u a unit of w. The Gauss ring lies in w, and an
   element of w outside it would be h(c) u with u a unit of the Gauss ring
   and h(c), hence c, a unit. *)

let VALUATION_SUBRING_GAUSS_CONTRACTION = prove
 (`!(h:A->B) k l v m w j.
        field_extension(k,l) h /\ valuation_subring k v /\
        maximal_ideal (subring_generated k v) m /\
        transcendental_over (k,l) h j /\ valuation_subring l w /\
        (!y. y IN ring_carrier k ==> (h y IN w <=> y IN v)) /\
        (!Q. Q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
             (?i. ~(coeff i Q IN m))
             ==> poly_extend(k,l) h (\u. j) Q IN w /\
                 ring_inv l (poly_extend(k,l) h (\u. j) Q) IN w)
        ==> {z | z IN ring_carrier
                       (subfield_generated l
                         (j INSERT IMAGE h (ring_carrier k))) /\
                 z IN w} =
            {z | z IN ring_carrier
                       (subfield_generated l
                         (j INSERT IMAGE h (ring_carrier k))) /\
                 ?P Q. P IN ring_carrier
                             (poly_ring (subring_generated k v) (:1)) /\
                       Q IN ring_carrier
                             (poly_ring (subring_generated k v) (:1)) /\
                       (?i. ~(coeff i Q IN m)) /\
                       ring_mul l z (poly_extend(k,l) h (\u. j) Q) =
                       poly_extend(k,l) h (\u. j) P} /\
            (!z. z IN ring_carrier
                       (subfield_generated l
                         (j INSERT IMAGE h (ring_carrier k))) /\
                 ~(z = ring_0 l)
                 ==> ?c u. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                           u IN w /\ ring_inv l u IN w /\
                           z = ring_mul l (h c) u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring l (w:B->bool)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(j:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:A. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l) /\
    (!x:B. x IN w ==> x IN ring_carrier l) /\
    (!x:A. x IN v ==> x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBRING_OF_IMP_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring (subring_generated k v) (:1))
        ==> p IN ring_carrier(poly_ring k (:1)) /\
            !i. coeff i (p:(1->num)->A) IN v`
  (LABEL_TAC "vpoly") THENL
   [SIMP_TAC[RING_CARRIER_POLY_SUBRING_GENERATED; IN_INTER; IN_ELIM_THM;
             COEFF; ASSUME `(v:A->bool) subring_of k`];
    ALL_TAC] THEN
  (* j is in w, X being primitive *)
  SUBGOAL_THEN `(j:B) IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `j = poly_extend(k,l) (h:A->B) (\u:1. j) (poly_var k one)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[POLY_EXTEND_VAR]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `poly_var k one:(1->num)->A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "poly_extend")) (concl th))) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [SUBST1_TAC(SYM(ISPECL [`k:A ring`; `v:A->bool`; `one`]
        POLY_VAR_SUBRING_GENERATED)) THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR];
      EXISTS_TAC `1` THEN ASM_REWRITE_TAC[COEFF_POLY_VAR]];
    ALL_TAC] THEN
  (* the Gauss ring lies in w *)
  SUBGOAL_THEN
   `!z P Q. z IN ring_carrier l /\
            P IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
            Q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
            (?i. ~(coeff i Q IN m)) /\
            ring_mul l z (poly_extend(k,l) (h:A->B) (\u. j) Q) =
            poly_extend(k,l) h (\u. j) P
            ==> z IN w`
  (LABEL_TAC "Gw") THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `i:num`)
       ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `poly_extend(k,l) (h:A->B) (\u:1. j) Q IN w /\
      ring_inv l (poly_extend(k,l) h (\u:1. j) Q) IN w`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                         fst(dest_const t) = "poly_extend")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `poly_extend(k,l) (h:A->B) (\u:1. j) P IN w` ASSUME_TAC THENL
     [MATCH_MP_TAC VALUATION_SUBRING_POLY_EXTEND_IN THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(poly_extend(k,l) (h:A->B) (\u:1. j) Q = ring_0 l)`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `transcendental_over (k,l) (h:A->B) j` THEN
      REWRITE_TAC[transcendental_over; algebraic_over] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `Q:(1->num)->A` THEN
      USE_THEN "vpoly" (fun th -> STRIP_ASSUME_TAC(MP
        (SPEC `Q:(1->num)->A` th)
        (ASSUME `(Q:(1->num)->A) IN
                 ring_carrier(poly_ring (subring_generated k v) (:1))`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(coeff i (ring_0(poly_ring k (:1)):(1->num)->A) IN m)` THEN
      ASM_REWRITE_TAC[POLY_RING; COEFF_POLY_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `z = ring_mul l (poly_extend(k,l) (h:A->B) (\u:1. j) P)
                     (ring_inv l (poly_extend(k,l) h (\u:1. j) Q))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        can (find_term ((=) `z:B`)) (lhs(concl th)))) THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f z q:B. field f /\ z IN ring_carrier f /\ q IN ring_carrier f /\
                   ~(q = ring_0 f)
                   ==> z = ring_mul f (ring_mul f z q) (ring_inv f q)`,
        FIELD_TAC))) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the subfield K = k(j) *)
  SUBGOAL_THEN
   `(j:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier l`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = subfield_generated l (j INSERT IMAGE (h:A->B) (ring_carrier k))` THEN
  SUBGOAL_THEN
   `(j:B) INSERT IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier K`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:B) IN ring_carrier K /\
    IMAGE (h:A->B) (ring_carrier k) SUBSET ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field(K:B ring) /\ field_extension(k,K) (h:A->B) /\
    ring_carrier K SUBSET ring_carrier l /\
    ring_0 K = ring_0 l /\ ring_mul K = ring_mul l /\
    (!x. x IN ring_carrier K /\ ~(x = ring_0 l)
         ==> ring_inv K x = ring_inv l x) /\
    ring_carrier(subfield_generated K
                   (j INSERT IMAGE (h:A->B) (ring_carrier k))) =
    ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_CARRIER_SUBFIELD_GENERATED_SUBSET;
             CONJUNCT2 SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
             RING_INV_SUBFIELD_GENERATED; ASSUME `field(l:B ring)`] THEN
    MATCH_MP_TAC FIELD_EXTENSION_INTO_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring k (:1))
        ==> poly_extend(k,K) (h:A->B) (\u:1. j) p =
            poly_extend(k,l) h (\u:1. j) p`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(K:B ring) = subring_generated l (ring_carrier K)`
    SUBST1_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC POLY_EXTEND_INTO_SUBRING_GENERATED THEN
    EXISTS_TAC `(:1)` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    SUBGOAL_THEN `ring_carrier(K:B ring) subring_of l` ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN REWRITE_TAC[SUBRING_SUBFIELD_GENERATED]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `transcendental_over (k,K) (h:A->B) j` ASSUME_TAC THENL
   [UNDISCH_TAC `transcendental_over (k,l) (h:A->B) j` THEN
    REWRITE_TAC[transcendental_over; algebraic_over] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_NOT THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:(1->num)->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* GAUSS_SUBRING in K *)
  MP_TAC(ISPECL
   [`h:A->B`; `k:A ring`; `K:B ring`; `v:A->bool`; `m:A->bool`; `j:B`;
    `{z | z IN ring_carrier K /\
          ?p q. p IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
                q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
                (?i. ~(coeff i q IN m)) /\
                ring_mul K z (poly_extend(k,K) (h:A->B) (\u. j) q) =
                poly_extend(k,K) h (\u. j) p}`]
   GAUSS_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier K /\
         ?p q. p IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
               q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
               (?i. ~(coeff i q IN m)) /\
               ring_mul l z (poly_extend(k,K) (h:A->B) (\u. j) q) =
               poly_extend(k,K) h (\u. j) p} =
    {z | z IN ring_carrier K /\
         ?P Q. P IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
               Q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
               (?i. ~(coeff i Q IN m)) /\
               ring_mul l z (poly_extend(k,l) h (\u. j) Q) =
               poly_extend(k,l) h (\u. j) P}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
    EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT(CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = {z | z IN ring_carrier K /\
             ?P Q. P IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
                   Q IN ring_carrier(poly_ring (subring_generated k v) (:1)) /\
                   (?i. ~(coeff i Q IN m)) /\
                   ring_mul l z (poly_extend(k,l) (h:A->B) (\u. j) Q) =
                   poly_extend(k,l) h (\u. j) P}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!z:B. z IN G ==> z IN w /\ z IN ring_carrier K` ASSUME_TAC
  THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Gw" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`P:(1->num)->A`; `Q:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring K (G:B->bool)`)) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `z:B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_inv"))
          (concl th) &&
      can (find_term (fun t -> t = `(h:A->B)`)) (concl th) &&
      can (find_term (fun t -> t = `G:B->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier K /\ ~(u = ring_0(l:B ring))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      DISCH_TAC THEN UNDISCH_TAC `~(z = ring_0(l:B ring))` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_MUL_RZERO; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SMT_TAC[]] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:B` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "G" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "Gw" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`P:(1->num)->A`; `Q:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ASM_SMT_TAC[]]]
  THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(z:B) IN G` (fun th -> MP_TAC th THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]) THEN
  REFUTE_THEN ASSUME_TAC THEN
  SUBGOAL_THEN `~(z = ring_0(l:B ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~((z:B) IN G)` THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[IN_SUBRING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (z:B) IN G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_inv"))
        (concl th) &&
    can (find_term (fun t -> t = `(h:A->B)`)) (concl th) &&
    can (find_term (fun t -> t = `G:B->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(u:B) IN ring_carrier l /\ ~(u = ring_0 l) /\ ring_inv l u IN G /\
    (h:A->B) c IN ring_carrier l /\ (z:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(u:B) IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(u = ring_0(l:B ring))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(z = ring_0(l:B ring))` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_MUL_RZERO; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `z:B`)) THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ (h:A->B) c IN ring_carrier l /\
    ~(h c = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN w` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(h:A->B) c = ring_mul l (ring_mul l (h c) u) (ring_inv l u)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (prove
       (`!f a b:B. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                   ~(b = ring_0 f)
                   ==> a = ring_mul f (ring_mul f a b) (ring_inv f b)`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_mul l ((h:A->B) c) u IN G)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul K ((h:A->B) c) u IN G` MP_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental identity sum e f = [l:k], by dimensions over the residue  *)
(* field, for free extensions of Dedekind domains at a principal maximal     *)
(* ideal, for the primes of the integral closure of a DVR, and for the       *)
(* valuation subrings over it.                                               *)
(* ------------------------------------------------------------------------- *)

let FREE_FAMILY_EXTENSION_DEGREE = prove
 (`!(h:A->B) k l (t:C->bool) b.
        field k /\ ring_homomorphism(k,l) h /\ FINITE t /\
        (!x. x IN t ==> b x IN ring_carrier l) /\
        (!y. y IN ring_carrier l
             ==> ?c. (!x. x IN t ==> c x IN ring_carrier k) /\
                     y = ring_sum l t (\x. ring_mul l (h(c x)) (b x))) /\
        (!c. (!x. x IN t ==> c x IN ring_carrier k) /\
             ring_sum l t (\x. ring_mul l (h(c x)) (b x)) = ring_0 l
             ==> !x. x IN t ==> c x = ring_0 k)
        ==> extension_degree(k,l) h = CARD t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "ind")))))) THEN
  MP_TAC(ISPECL [`t:C->bool`; `CARD(t:C->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE; EXISTS_UNIQUE_THM] THEN
  ABBREV_TAC `N = CARD(t:C->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j. i < N /\ j < N /\ (f:num->C) i = f j ==> i = j`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. ring_sum l t (\x. ring_mul l ((h:A->B)(c x)) ((b:C->B) x)) =
        ring_sum l {i | i < N} (\i. ring_mul l (h(c((f:num->C) i))) (b(f i)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `t = IMAGE (f:num->C) {i | i < N}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < N ==> (@j. j < N /\ (f:num->C) j = f i) = i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
  EXISTS_TAC `(b:C->B) o (f:num->C)` THEN
  ASM_REWRITE_TAC[free_basis; o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "span" (fun th -> MP_TAC(MP (SPEC `y:B` th)
      (ASSUME `(y:B) IN ring_carrier l`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:C->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i. (c:C->A)((f:num->C) i)` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `c:num->A` THEN STRIP_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
      `\x. (c:num->A)(@i. i < N /\ (f:num->C) i = x)`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `x:C` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        SUBGOAL_THEN `?i. i < N /\ (f:num->C) i = x` MP_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
          (SUBST1_TAC o SYM))) THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
        MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[]];
      DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(f:num->C) i`) THEN ASM_SIMP_TAC[]]]);;

let RESIDUE_DEGREE_FREE_BASIS_NONZERO = prove
 (`!(r:A ring) (s:B ring) g n w Q.
        ring_homomorphism(r,s) g /\ free_basis (r,s) g n w /\
        maximal_ideal s Q /\
        maximal_ideal r {x | x IN ring_carrier r /\ g x IN Q}
        ==> ~(residue_degree (r,s) g Q = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`]
    RESIDUE_DEGREE_QUOTIENT_RING) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `gb:(A->bool)->(B->bool)`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ABBREV_TAC `P = {x | x IN ring_carrier r /\ (g:A->B) x IN Q}` THEN
  SUBGOAL_THEN `ring_ideal r (P:A->bool) /\ ring_ideal s (Q:B->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(quotient_ring r P,quotient_ring s Q)
                   (gb:(A->bool)->(B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[field_extension; FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[EXTENSION_DEGREE_EQ_0; FINITE_EXTENSION_SPANNING] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN
   `ring_homomorphism(quotient_ring r P,quotient_ring s Q)
                     (gb:(A->bool)->(B->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  EXISTS_TAC `IMAGE (\i. ring_coset s Q ((w:num->B) i)) {i | i < n}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; ring_spanning] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  ASM_SIMP_TAC[SUBSET; QUOTIENT_RING; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis] o check (fun th ->
      concl th = `free_basis (r,s) (g:A->B) n w`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (g:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    (MATCH_MP RING_HOMOMORPHISM_SUM (MATCH_MP RING_HOMOMORPHISM_RING_COSET
      (ASSUME `ring_ideal s (Q:B->bool)`))) o lhand o snd) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:num->A) i IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM QUOTIENT_RING_MUL] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(c:num->A) i` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `gb:(A->bool)->(B->bool)`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `ring_coset r P ((c:num->A) i) IN ring_carrier(quotient_ring r P)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `quotient_ring r (P:A->bool)` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_INC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[QUOTIENT_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[]]]);;

let DEDEKIND_FREE_FUNDAMENTAL_IDENTITY = prove
 (`!(r:A ring) (s:B ring) g n w p.
        dedekind_domain r /\ dedekind_domain s /\ ring_monomorphism(r,s) g /\
        free_basis (r,s) g n w /\ p IN ring_carrier r /\ ~(p = ring_0 r) /\
        maximal_ideal r (ideal_generated r {p})
        ==> FINITE {Q | prime_ideal s Q /\ g p IN Q} /\
            nsum {Q | prime_ideal s Q /\ g p IN Q}
                 (\Q. ramification_index (r,s) g Q *
                      residue_degree (r,s) g Q) = n`,
  let CARRIER_TAC =
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN
    REPEAT((MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW) THEN
           REPEAT CONJ_TAC) THEN
    ASM_SIMP_TAC[RING_SUM; MOD_LT_EQ] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `P = ideal_generated r {p:A}` THEN
  ABBREV_TAC `J = ideal_generated s {(g:A->B) p}` THEN
  ABBREV_TAC `Ps = {Q | prime_ideal s Q /\ (g:A->B) p IN Q}` THEN
  ABBREV_TAC `e = ramification_index (r,s) (g:A->B)` THEN
  ABBREV_TAC `f = residue_degree (r,s) (g:A->B)` THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (g:A->B) a IN ring_carrier s`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (P:A->bool) /\ ring_ideal s (J:B->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "J"] THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:A->B) p IN ring_carrier s /\ ~(g p = ring_0 s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:A) IN P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(P = {ring_0(r:A ring)}) /\ prime_ideal r (P:A->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN
    UNDISCH_TAC `(p:A) IN P` THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:A) IN ideal_pow r P 2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `p:A`; `2:num`]
      DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `P:A->bool`]
      IDEAL_VALUATION_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  (* the primes over p *)
  SUBGOAL_THEN
   `!Q. Q IN Ps
        ==> prime_ideal s Q /\ ~(Q = {ring_0 s}) /\ maximal_ideal s Q /\
            (J:B->bool) SUBSET Q /\
            {x | x IN ring_carrier r /\ (g:A->B) x IN Q} = P`
  (LABEL_TAC "psf") THENL
   [EXPAND_TAC "Ps" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(Q = {ring_0(s:B ring)})` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[IN_SING]; ALL_TAC] THEN
    ASM_SIMP_TAC[DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL] THEN CONJ_TAC THENL
     [EXPAND_TAC "J" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SING_SUBSET; PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_ideal r {x | x IN ring_carrier r /\ (g:A->B) x IN Q}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `(P:A->bool) SUBSET C /\ ~(P PSUBSET C) ==> C = P`) THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM];
      DISCH_TAC] THEN
    UNDISCH_TAC `maximal_ideal r (P:A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{x | x IN ring_carrier r /\ (g:A->B) x IN Q}` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1; PRIME_IMP_PROPER_IDEAL; PROPER_IDEAL;
                  RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{Q | prime_ideal s Q /\ ~(Q = {ring_0 s}) /\ (J:B->bool) SUBSET Q} = Ps`
  ASSUME_TAC THENL
   [EXPAND_TAC "Ps" THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `Q:B->bool` THEN
    ASM_CASES_TAC `prime_ideal s (Q:B->bool)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(J:B->bool) SUBSET Q <=> (g:A->B) p IN Q` SUBST1_TAC THENL
     [EXPAND_TAC "J" THEN
      SIMP_TAC[IDEAL_GENERATED_MINIMAL_EQ; PRIME_IMP_RING_IDEAL;
               ASSUME `prime_ideal s (Q:B->bool)`] THEN
      MP_TAC(ASSUME `(g:A->B) p IN ring_carrier s`) THEN SET_TAC[];
      ASM_SMT_TAC[IN_SING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `J:B->bool`] DEDEKIND_IDEAL_FACTORIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:A->B) p IN J` MP_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME
   `{Q | prime_ideal s Q /\ ~(Q = {ring_0 s}) /\ (J:B->bool) SUBSET Q} = Ps`]
  THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fac")) THEN
  SUBGOAL_THEN
   `pairwise (\Q Q'. ring_setadd s (ideal_pow s Q ((e:(B->bool)->num) Q))
                                   (ideal_pow s Q' (e Q')) =
                     ring_carrier s) Ps`
  ASSUME_TAC THENL
   [REWRITE_TAC[pairwise] THEN
    MAP_EVERY X_GEN_TAC [`Q:B->bool`; `Q':B->bool`] THEN STRIP_TAC THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_POW THEN
    USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Ps`))) THEN
    USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q':B->bool` th)
      (ASSUME `(Q':B->bool) IN Ps`))) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; MAXIMAL_IDEAL_COMAXIMAL] THEN
    ASM_SMT_TAC[DEDEKIND_KRULL_DIMENSION_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN J <=>
        z IN ring_carrier s /\
        !Q. Q IN Ps ==> z IN ideal_pow s Q ((e:(B->bool)->num) Q)`
  (LABEL_TAC "Jmem") THENL
   [SUBGOAL_THEN
     `!Q. Q IN Ps ==> (e:(B->bool)->num) Q = ideal_valuation s Q J`
    ASSUME_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
        (ASSUME `(Q:B->bool) IN Ps`))) THEN
      EXPAND_TAC "e" THEN REWRITE_TAC[ramification_index] THEN
      ASM_REWRITE_TAC[] THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[GSYM(ASSUME `ideal_generated r {p:A} = P`);
                  GSYM(ASSUME `ideal_generated s {(g:A->B) p} = J`)] THEN
      SIMP_TAC[IDEAL_GENERATED_IMAGE_IDEAL_GENERATED; SING_SUBSET;
               IMAGE_CLAUSES; ASSUME `ring_homomorphism(r,s) (g:A->B)`;
               ASSUME `(p:A) IN ring_carrier r`];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `Ps:(B->bool)->bool`;
                   `\Q. ideal_pow s Q ((e:(B->bool)->num) Q)`]
      IDEAL_PRODUCT_COMAXIMAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    SUBGOAL_THEN
     `ideal_product s Ps (\Q. ideal_pow s Q ((e:(B->bool)->num) Q)) = J`
    SUBST1_TAC THENL
     [USE_THEN "fac" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC IDEAL_PRODUCT_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_INTER; IN_INTERS; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!Q. Q IN Ps ==> ~((f:(B->bool)->num) Q = 0)` ASSUME_TAC THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Ps`))) THEN
    EXPAND_TAC "f" THEN MATCH_MP_TAC RESIDUE_DEGREE_FREE_BASIS_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `w:num->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* local data: uniformizers, lifted residue bases, CRT elements *)
  SUBGOAL_THEN
   `?t (u:(B->bool)->num->B) eps.
      !Q. Q IN Ps
          ==> t Q IN Q /\ ~(t Q IN ideal_pow s Q 2) /\
              (!i. i < (f:(B->bool)->num) Q ==> u Q i IN ring_carrier s) /\
              (!y. y IN ring_carrier s
                   ==> ?a. (!i. a i IN ring_carrier r) /\
                           ring_sub s y
                            (ring_sum s {i | i < f Q}
                              (\i. ring_mul s ((g:A->B)(a i)) (u Q i)))
                           IN Q) /\
              (!a. (!i. a i IN ring_carrier r) /\
                   ring_sum s {i | i < f Q}
                    (\i. ring_mul s (g(a i)) (u Q i)) IN Q
                   ==> !i. i < f Q ==> a i IN P) /\
              eps Q IN ring_carrier s /\
              (!Q'. Q' IN Ps
                    ==> ring_sub s (eps Q)
                         (if Q' = Q then ring_1 s else ring_0 s) IN
                        ideal_pow s Q' ((e:(B->bool)->num) Q'))`
  (X_CHOOSE_THEN `t:(B->bool)->B` (X_CHOOSE_THEN `u:(B->bool)->num->B`
    (X_CHOOSE_THEN `eps:(B->bool)->B` (LABEL_TAC "loc")))) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Ps`))) THEN
    SUBGOAL_THEN `?t0:B. t0 IN Q /\ ~(t0 IN ideal_pow s Q 2)`
    (X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THENL
     [MP_TAC(ISPECL [`s:B ring`; `Q:B->bool`; `1:num`; `2:num`]
        DEDEKIND_IDEAL_POW_SUBSET) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; PRIME_IMP_RING_IDEAL; ARITH] THEN
      ANTS_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_PROPER_IDEAL; proper_ideal; PSUBSET];
        SET_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`;
                   `P:A->bool`; `(f:(B->bool)->num) Q`]
      RESIDUE_DEGREE_LIFTED_BASIS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:num->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`s:B ring`; `Ps:(B->bool)->bool`;
                   `\Q'. ideal_pow s Q' ((e:(B->bool)->num) Q')`;
                   `\Q':B->bool. if Q' = Q then ring_1 (s:B ring)
                                 else ring_0 s`]
      CHINESE_REMAINDER_IDEALS) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      DISCH_THEN(X_CHOOSE_THEN `e0:B` STRIP_ASSUME_TAC)] THEN
    MAP_EVERY EXISTS_TAC [`t0:B`; `u0:num->B`; `e0:B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!Q. Q IN Ps ==> (t:(B->bool)->B) Q IN ring_carrier s) /\
    (!Q i. Q IN Ps /\ i < (f:(B->bool)->num) Q
           ==> (u:(B->bool)->num->B) Q i IN ring_carrier s) /\
    (!Q. Q IN Ps ==> (eps:(B->bool)->B) Q IN ring_carrier s) /\
    (!Q. Q IN Ps
         ==> ring_sub s (eps Q) (ring_1 s) IN
             ideal_pow s Q ((e:(B->bool)->num) Q)) /\
    (!Q Q'. Q IN Ps /\ Q' IN Ps /\ ~(Q = Q')
            ==> eps Q IN ideal_pow s Q' (e Q'))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "loc" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Ps`))) THEN
    ASM_SIMP_TAC[] THENL
     [USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
        (ASSUME `(Q:B->bool) IN Ps`))) THEN
      ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
      FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `Q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_SUB_RZERO]];
    ALL_TAC] THEN
  (* the digits modulo Q^e_Q *)
  ABBREV_TAC
   `E = \Q (a:num->num->A).
          ring_sum s {j | j < (e:(B->bool)->num) Q}
           (\j. ring_mul s (ring_pow s ((t:(B->bool)->B) Q) j)
                 (ring_sum s {i | i < (f:(B->bool)->num) Q}
                   (\i. ring_mul s ((g:A->B)(a i j))
                                   ((u:(B->bool)->num->B) Q i))))` THEN
  SUBGOAL_THEN
   `!Q a. (E:(B->bool)->(num->num->A)->B) Q a IN ring_carrier s`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. Q IN Ps
        ==> (!y. y IN ring_carrier s
                 ==> ?a. (!i j. a i j IN ring_carrier r) /\
                         ring_sub s y ((E:(B->bool)->(num->num->A)->B) Q a)
                         IN ideal_pow s Q ((e:(B->bool)->num) Q)) /\
            (!a. (!i j. a i j IN ring_carrier r) /\
                 E Q a IN ideal_pow s Q (e Q)
                 ==> !i j. i < (f:(B->bool)->num) Q /\ j < e Q
                           ==> a i j IN P)`
  (LABEL_TAC "dig") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "psf" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Ps`))) THEN
    USE_THEN "loc" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Ps`))) THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `Q:B->bool`;
                   `P:A->bool`; `(e:(B->bool)->num) Q`;
                   `(f:(B->bool)->num) Q`; `(t:(B->bool)->B) Q`; `p:A`;
                   `(u:(B->bool)->num->B) Q`;
                   `(E:(B->bool)->(num->num->A)->B) Q`]
      DEDEKIND_EXTENSION_DIGITS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `1:num`)
      (MP_TAC o SPEC `1:num`)) THEN
    SIMP_TAC[MULT_CLAUSES; IDEAL_POW_1;
             ASSUME `ring_ideal r (P:A->bool)`];
    ALL_TAC] THEN
  (* the sum of the eps_Q E_Q is E_Q0 modulo Q0^e_Q0 *)
  SUBGOAL_THEN
   `!a Q0. (!Q i j. Q IN Ps ==> a Q i j IN ring_carrier r) /\ Q0 IN Ps
           ==> ring_sub s
                (ring_sum s Ps
                  (\Q. ring_mul s ((eps:(B->bool)->B) Q)
                         ((E:(B->bool)->(num->num->A)->B) Q (a Q))))
                (E Q0 (a Q0)) IN
               ideal_pow s Q0 ((e:(B->bool)->num) Q0)`
  (LABEL_TAC "mi") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`;
                   `\Q. ring_mul s ((eps:(B->bool)->B) Q)
                          ((E:(B->bool)->(num->num->A)->B) Q (a Q))`;
                   `Ps:(B->bool)->bool`; `Q0:B->bool`] RING_SUM_DELETE) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(LABEL_TAC "del") THEN
    SUBGOAL_THEN
     `ring_sub s
       (ring_sum s Ps (\Q. ring_mul s ((eps:(B->bool)->B) Q)
                             ((E:(B->bool)->(num->num->A)->B) Q (a Q))))
       (E Q0 (a Q0)) =
      ring_add s (ring_mul s (ring_sub s (eps Q0) (ring_1 s)) (E Q0 (a Q0)))
                 (ring_sum s (Ps DELETE Q0)
                   (\Q. ring_mul s (eps Q) (E Q (a Q))))`
    SUBST1_TAC THENL
     [REMOVE_THEN "del" SUBST1_TAC THEN
      MATCH_MP_TAC(RING_RULE
       `!r S x y:B. ring_sub r S x =
                    ring_add r (ring_mul r (ring_sub r y (ring_1 r)) x)
                               (ring_sub r S (ring_mul r y x))`) THEN
      ASM_SIMP_TAC[RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      MATCH_MP_TAC IN_RING_IDEAL_SUM THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_DELETE] THEN
      X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  (* the family, indexed by the pairs (Q,m) with m < f_Q e_Q *)
  ABBREV_TAC
   `b0 = \x:(B->bool)#num.
          ring_mul s ((eps:(B->bool)->B) (FST x))
           (ring_mul s
             (ring_pow s ((t:(B->bool)->B) (FST x))
                         (SND x DIV (f:(B->bool)->num) (FST x)))
             ((u:(B->bool)->num->B) (FST x) (SND x MOD f (FST x))))` THEN
  SUBGOAL_THEN
   `!x. FST x IN Ps ==> (b0:(B->bool)#num->B) x IN ring_carrier s`
  ASSUME_TAC THENL
   [EXPAND_TAC "b0" THEN CARRIER_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `Ix = {Q,m | Q IN Ps /\
                m IN {k:num | k < (f:(B->bool)->num) Q *
                                  (e:(B->bool)->num) Q}}` THEN
  SUBGOAL_THEN
   `!x. x IN Ix
        ==> FST x IN Ps /\
            SND x < (f:(B->bool)->num)(FST x) * (e:(B->bool)->num)(FST x)`
  (LABEL_TAC "Tfwd") THENL
   [EXPAND_TAC "Ix" THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Ix:(B->bool)#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Ix" THEN MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(Ix:(B->bool)#num->bool) =
    nsum Ps (\Q. (f:(B->bool)->num) Q * (e:(B->bool)->num) Q)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
    TRANS_TAC EQ_TRANS
     `nsum Ps (\Q. nsum {k:num | k < (f:(B->bool)->num) Q *
                                    (e:(B->bool)->num) Q} (\k. 1))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "Ix" THEN
      MP_TAC(ISPECL [`Ps:(B->bool)->bool`;
                     `\Q. {k:num | k < (f:(B->bool)->num) Q *
                                       (e:(B->bool)->num) Q}`;
                     `\(Q:B->bool) (k:num). 1`] NSUM_NSUM_PRODUCT) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      AP_TERM_TAC THEN GEN_REWRITE_TAC LAND_CONV [LAMBDA_PAIR_THM] THEN
      REWRITE_TAC[];
      MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]];
    ALL_TAC] THEN
  (* in s: the sum over Ix is the sum of the eps_Q E_Q *)
  SUBGOAL_THEN
   `!a Q. Q IN Ps /\ (!i j. a Q i j IN ring_carrier r)
          ==> ring_sum s {k | k < (f:(B->bool)->num) Q * (e:(B->bool)->num) Q}
                (\k. ring_mul s ((g:A->B)(a Q (k MOD f Q) (k DIV f Q)))
                                ((b0:(B->bool)#num->B)(Q,k))) =
              ring_mul s ((eps:(B->bool)->B) Q)
                         ((E:(B->bool)->(num->num->A)->B) Q (a Q))`
  (LABEL_TAC "kq") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXPAND_TAC "b0" THEN EXPAND_TAC "E" THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:B ring`; `(f:(B->bool)->num) Q`;
                   `(e:(B->bool)->num) Q`;
                   `\i j. ring_mul s ((g:A->B)(a (Q:B->bool) i j))
                           (ring_mul s ((eps:(B->bool)->B) Q)
                             (ring_mul s (ring_pow s ((t:(B->bool)->B) Q) j)
                               ((u:(B->bool)->num->B) Q i)))`]
      RING_SUM_MOD_DIV) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL [CARRIER_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o rand o snd) THEN
    ANTS_TAC THENL [CARRIER_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL [CARRIER_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a x y z:B. ring_mul r a (ring_mul r x (ring_mul r y z)) =
                    ring_mul r x (ring_mul r y (ring_mul r a z))`) THEN
    CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!Q i j. Q IN Ps ==> a Q i j IN ring_carrier r)
        ==> ring_sum s Ix
             (\x. ring_mul s
                   ((g:A->B)(a (FST x) (SND x MOD (f:(B->bool)->num)(FST x))
                                (SND x DIV f(FST x))))
                   ((b0:(B->bool)#num->B) x)) =
            ring_sum s Ps
             (\Q. ring_mul s ((eps:(B->bool)->B) Q)
                    ((E:(B->bool)->(num->num->A)->B) Q (a Q)))`
  (LABEL_TAC "ki") THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "Ix" THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LAMBDA_PAIR_THM] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`s:B ring`; `Ps:(B->bool)->bool`;
                   `\Q. {k:num | k < (f:(B->bool)->num) Q *
                                     (e:(B->bool)->num) Q}`;
                   `\(Q:B->bool) (k:num).
                       ring_mul s ((g:A->B)(a Q (k MOD f Q) (k DIV f Q)))
                                  ((b0:(B->bool)#num->B)(Q,k))`]
      RING_SUM_SUM_PRODUCT) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CARRIER_TAC; DISCH_THEN(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th])]
    THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "kq" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* in s/(g p) over kappa = r/(p) *)
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`; `n:num`; `w:num->B`; `p:A`]
    FREE_BASIS_QUOTIENT_RING_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(A->bool)->(B->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(quotient_ring r (P:A->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `n = extension_degree(quotient_ring r P,quotient_ring s J)
                        (G:(A->bool)->(B->bool))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `ring_coset s J o (w:num->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. (!Q i j. Q IN Ps ==> a Q i j IN ring_carrier r)
        ==> ring_sum (quotient_ring s J) Ix
             (\x. ring_mul (quotient_ring s J)
                   ((G:(A->bool)->(B->bool))
                     (ring_coset r P
                       (a (FST x) (SND x MOD (f:(B->bool)->num)(FST x))
                          (SND x DIV f(FST x)))))
                   (ring_coset s J ((b0:(B->bool)#num->B) x))) =
            ring_coset s J
             (ring_sum s Ps
               (\Q. ring_mul s ((eps:(B->bool)->B) Q)
                      ((E:(B->bool)->(num->num->A)->B) Q (a Q))))`
  (LABEL_TAC "kl") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "ki" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
     `!Q i j. Q IN Ps ==> (a:(B->bool)->num->num->A) Q i j IN
                          ring_carrier r`))]) THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      (MATCH_MP RING_HOMOMORPHISM_SUM (MATCH_MP RING_HOMOMORPHISM_RING_COSET
        (ASSUME `ring_ideal s (J:B->bool)`))) o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:(B->bool)#num` THEN
      DISCH_THEN(fun th -> USE_THEN "Tfwd" (fun th' ->
        STRIP_ASSUME_TAC(MP (SPEC `x:(B->bool)#num` th') th))) THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:(B->bool)#num` THEN
    DISCH_THEN(fun th -> USE_THEN "Tfwd" (fun th' ->
      STRIP_ASSUME_TAC(MP (SPEC `x:(B->bool)#num` th') th))) THEN
    REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[QUOTIENT_RING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `FINITE(Ps:(B->bool)->bool)`] THEN
  TRANS_TAC EQ_TRANS `CARD(Ix:(B->bool)#num->bool)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NSUM_EQ THEN
    REWRITE_TAC[MULT_SYM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_FAMILY_EXTENSION_DEGREE THEN
  EXISTS_TAC `\x. ring_coset s J ((b0:(B->bool)#num->B) x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:(B->bool)#num` THEN
    DISCH_THEN(fun th -> USE_THEN "Tfwd" (fun th' ->
      STRIP_ASSUME_TAC(MP (SPEC `x:(B->bool)#num` th') th))) THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_ELIM_THM] THEN
    EXISTS_TAC `(b0:(B->bool)#num->B) x` THEN ASM_SIMP_TAC[];
    (* spanning *)
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?A. !Q. Q IN Ps
              ==> (!i j. A Q i j IN ring_carrier r) /\
                  ring_sub s y ((E:(B->bool)->(num->num->A)->B) Q (A Q)) IN
                  ideal_pow s Q ((e:(B->bool)->num) Q)`
    (X_CHOOSE_THEN `A:(B->bool)->num->num->A` (LABEL_TAC "dA")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
      X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      USE_THEN "dig" (fun th -> MP_TAC(CONJUNCT1(MP (SPEC `Q:B->bool` th)
        (ASSUME `(Q:B->bool) IN Ps`)))) THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q i j. Q IN Ps ==> (A:(B->bool)->num->num->A) Q i j IN ring_carrier r`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "dA" (fun th -> MP_TAC(MP (SPEC `Q:B->bool` th)
        (ASSUME `(Q:B->bool) IN Ps`))) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC
     `\x:(B->bool)#num.
        ring_coset r P ((A:(B->bool)->num->num->A) (FST x)
          (SND x MOD (f:(B->bool)->num)(FST x)) (SND x DIV f(FST x)))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:(B->bool)#num` THEN
      DISCH_THEN(fun th -> USE_THEN "Tfwd" (fun th' ->
        STRIP_ASSUME_TAC(MP (SPEC `x:(B->bool)#num` th') th))) THEN
      ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_ELIM_THM] THEN
      EXISTS_TAC
       `(A:(B->bool)->num->num->A) (FST(x:(B->bool)#num))
          (SND x MOD (f:(B->bool)->num)(FST x)) (SND x DIV f(FST x))` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "kl" (fun th -> W(MP_TAC o PART_MATCH (lhand o rand) th o
      rand o snd)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(MESON[RING_COSET_EQ]
     `(ring_ideal s J \/ J subring_of s) /\ x IN ring_carrier s /\
      y IN ring_carrier s /\ ring_sub s x y IN J
      ==> ring_coset s J x = ring_coset s (J:B->bool) y`) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN
    USE_THEN "Jmem" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUM] THEN
    X_GEN_TAC `Q0:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_sub s y
       (ring_sum s Ps (\Q. ring_mul s ((eps:(B->bool)->B) Q)
          ((E:(B->bool)->(num->num->A)->B) Q (A Q)))) =
      ring_sub s (ring_sub s y (E Q0 (A Q0)))
                 (ring_sub s (ring_sum s Ps (\Q. ring_mul s (eps Q)
                    (E Q (A Q)))) (E Q0 (A Q0)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r y S x:B. ring_sub r y S =
                    ring_sub r (ring_sub r y x) (ring_sub r S x)`) THEN
      ASM_REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    CONJ_TAC THENL
     [USE_THEN "dA" (fun th -> MP_TAC(MP (SPEC `Q0:B->bool` th)
        (ASSUME `(Q0:B->bool) IN Ps`))) THEN SIMP_TAC[];
      USE_THEN "mi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    (* independence *)
    X_GEN_TAC `c:(B->bool)#num->A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "s0")) THEN
    SUBGOAL_THEN
     `?a0:(B->bool)#num->A.
        !x. a0 x IN ring_carrier r /\
            (x IN Ix ==> (c:(B->bool)#num->A->bool) x = ring_coset r P (a0 x))`
    (X_CHOOSE_THEN `a0:(B->bool)#num->A` (LABEL_TAC "a0")) THENL
     [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `x:(B->bool)#num` THEN
      ASM_CASES_TAC `(x:(B->bool)#num) IN Ix` THENL
       [FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(x:(B->bool)#num) IN Ix`) o
          SPEC `x:(B->bool)#num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `quotient_ring r (P:A->bool)`)) (concl th))) THEN
        ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IN_ELIM_THM] THEN MESON_TAC[];
        EXISTS_TAC `ring_0 r:A` THEN
        ASM_REWRITE_TAC[RING_0]];
      ALL_TAC] THEN
    ABBREV_TAC
     `a = \Q i j. (a0:(B->bool)#num->A) (Q,(f:(B->bool)->num) Q * j + i)` THEN
    SUBGOAL_THEN `!Q i j. (a:(B->bool)->num->num->A) Q i j IN ring_carrier r`
    ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN USE_THEN "a0" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN Ix
          ==> c x = ring_coset r P
                     ((a:(B->bool)->num->num->A) (FST x)
                       (SND x MOD (f:(B->bool)->num)(FST x))
                       (SND x DIV f(FST x)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:(B->bool)#num` THEN DISCH_TAC THEN
      EXPAND_TAC "a" THEN REWRITE_TAC[DIVISION_SIMP; PAIR] THEN
      USE_THEN "a0" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    REMOVE_THEN "a0" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `ring_coset s J
       (ring_sum s Ps (\Q. ring_mul s ((eps:(B->bool)->B) Q)
         ((E:(B->bool)->(num->num->A)->B) Q
           ((a:(B->bool)->num->num->A) Q)))) =
      ring_0(quotient_ring s J)`
    MP_TAC THENL
     [USE_THEN "kl" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
        (MESON[ASSUME `!Q i j. (a:(B->bool)->num->num->A) Q i j IN
                               ring_carrier r`]
          `!Q i j. Q IN Ps ==> (a:(B->bool)->num->num->A) Q i j IN
                               ring_carrier r`))]) THEN
      USE_THEN "s0" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:(B->bool)#num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_SUM] THEN
    USE_THEN "Jmem" (fun th -> REWRITE_TAC[th; RING_SUM]) THEN
    DISCH_THEN(LABEL_TAC "inq") THEN
    X_GEN_TAC `x:(B->bool)#num` THEN DISCH_TAC THEN
    USE_THEN "Tfwd" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `x:(B->bool)#num` th)
      (ASSUME `(x:(B->bool)#num) IN Ix`))) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL] THEN
    ABBREV_TAC `Q0 = FST(x:(B->bool)#num)` THEN
    USE_THEN "dig" (fun th -> MP_TAC(CONJUNCT2(MP (SPEC `Q0:B->bool` th)
      (ASSUME `(Q0:B->bool) IN Ps`)))) THEN
    DISCH_THEN(MP_TAC o SPEC `(a:(B->bool)->num->num->A) Q0`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(E:(B->bool)->(num->num->A)->B) Q0 ((a:(B->bool)->num->num->A) Q0) =
        ring_sub s
         (ring_sum s Ps (\Q. ring_mul s ((eps:(B->bool)->B) Q) (E Q (a Q))))
         (ring_sub s
           (ring_sum s Ps (\Q. ring_mul s (eps Q) (E Q (a Q))))
           (E Q0 (a Q0)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r S x:B. x = ring_sub r S (ring_sub r S x)`) THEN
        ASM_REWRITE_TAC[RING_SUM];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THENL
       [USE_THEN "inq" (fun th -> ACCEPT_TAC(MP (SPEC `Q0:B->bool` th)
          (ASSUME `(Q0:B->bool) IN Ps`)));
        USE_THEN "mi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MOD_LT_EQ; RDIV_LT_EQ]]);;

let INTEGRAL_CLOSURE_DVR_FUNDAMENTAL_IDENTITY = prove
 (`!(h:A->B) k l v m.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        maximal_ideal (subring_generated k v) m /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h
        ==> FINITE
             {Q | prime_ideal
                   (subring_generated l
                     {x | integral_element (subring_generated k v,l) h x}) Q /\
                  {y | y IN v /\ h y IN Q} = m} /\
            nsum
             {Q | prime_ideal
                   (subring_generated l
                     {x | integral_element (subring_generated k v,l) h x}) Q /\
                  {y | y IN v /\ h y IN Q} = m}
             (\Q. ramification_index
                   (subring_generated k v,
                    subring_generated l
                     {x | integral_element (subring_generated k v,l) h x})
                   h Q *
                  residue_degree
                   (subring_generated k v,
                    subring_generated l
                     {x | integral_element (subring_generated k v,l) h x})
                   h Q) =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `B = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `ring_monomorphism(subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_FROM_SUBRING_GENERATED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(subring_generated k v,l) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(B:B->bool) subring_of l /\ (!y:A. y IN v ==> h y IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated k v,subring_generated l B) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_domain(subring_generated l (B:B->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC DEDEKIND_INTEGRAL_CLOSURE_FINITE THEN
    ASM_SIMP_TAC[DVR_IMP_DEDEKIND] THEN
    UNDISCH_TAC
     `finite_algebra(subring_generated k v,subring_generated l B) (h:A->B)` THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`]
    VALUATION_SUBRING_INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` STRIP_ASSUME_TAC) THEN
  (* a uniformizer *)
  SUBGOAL_THEN
   `?p:A. p IN v /\ ideal_generated (subring_generated k v) {p} = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR(subring_generated k (v:A->bool))` THEN
    REWRITE_TAC[DVR; PID] THEN
    DISCH_THEN(MP_TAC o SPEC `m:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; principal_ideal;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0(subring_generated k (v:A->bool))})`
  ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `DVR(subring_generated k (v:A->bool))` THEN
    ASM_REWRITE_TAC[DVR; GSYM MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(m = {ring_0(subring_generated k (v:A->bool))})` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `m:A->bool`)) THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_EQ_0; CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                 `subring_generated l (B:B->bool)`; `h:A->B`;
                 `extension_degree(k,l) (h:A->B)`; `w:num->B`; `p:A`]
    DEDEKIND_FREE_FUNDAMENTAL_IDENTITY) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND; CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  MATCH_MP_TAC(MESON[]
   `(s:(B->bool)->bool) = t
    ==> (FINITE s /\ nsum s (f:(B->bool)->num) = n
         ==> FINITE t /\ nsum t f = n)`) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `Q:B->bool` THEN
  ASM_CASES_TAC `prime_ideal (subring_generated l (B:B->bool)) Q` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_ideal (subring_generated k v) {y:A | y IN v /\ h y IN Q} /\
    ~(ring_1 k IN {y:A | y IN v /\ (h:A->B) y IN Q})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                     `subring_generated l (B:B->bool)`; `h:A->B`; `Q:B->bool`]
        RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                   CARRIER_SUBRING_GENERATED_SUBRING];
      REWRITE_TAC[IN_ELIM_THM] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
      REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1]];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(m:A->bool) SUBSET C /\ ~(m PSUBSET C) ==> C = m`) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `m:A->bool`)) THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_ELIM_THM];
      DISCH_TAC] THEN
    UNDISCH_TAC `maximal_ideal (subring_generated k v) (m:A->bool)` THEN
    REWRITE_TAC[maximal_ideal; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `{y:A | y IN v /\ (h:A->B) y IN Q}` o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[PROPER_IDEAL; CONJUNCT2 SUBRING_GENERATED];
    DISCH_TAC THEN
    SUBGOAL_THEN `(p:A) IN m` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `m:A->bool` &&
        is_comb(lhs(concl th)) &&
        fst(dest_const(fst(strip_comb(lhs(concl th))))) =
        "ideal_generated")) THEN
      ASM_SIMP_TAC[IN_IDEAL_GENERATED_SELF;
                   CARRIER_SUBRING_GENERATED_SUBRING];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `m:A->bool`)) THEN
      SIMP_TAC[IN_ELIM_THM]]]);;

(* The main statement, with e and f of the maximal ideals of w and v.
   The w over v are the rings
   of the valuations at the primes Q of B over m: such a ring lies over v and
   has centre Q on B (DEDEKIND_VALUATION_RING_CENTRE), every w over v is the
   ring of its centre (VALUATION_SUBRING_INTEGRAL_CLOSURE_CENTRE), and e, f
   are local (DEDEKIND_VALUATION_RING_LOCAL_INDICES). *)
let VALUATION_SUBRING_FUNDAMENTAL_IDENTITY = prove
 (`!(h:A->B) k l v.
        finite_extension(k,l) h /\ valuation_subring k v /\
        DVR(subring_generated k v) /\
        finite_algebra
         (subring_generated k v,
          subring_generated l
           {x | integral_element (subring_generated k v,l) h x}) h
        ==> FINITE {w | valuation_subring l w /\
                        !y. y IN ring_carrier k ==> (h y IN w <=> y IN v)} /\
            (!w. valuation_subring l w /\
                 (!y. y IN ring_carrier k ==> (h y IN w <=> y IN v))
                 ==> DVR(subring_generated l w)) /\
            nsum {w | valuation_subring l w /\
                      !y. y IN ring_carrier k ==> (h y IN w <=> y IN v)}
                 (\w. ramification_index
                       (subring_generated k v,subring_generated l w) h
                       {x | x IN w /\ (x = ring_0 l \/ ~(ring_inv l x IN w))} *
                      residue_degree
                       (subring_generated k v,subring_generated l w) h
                       {x | x IN w /\
                            (x = ring_0 l \/ ~(ring_inv l x IN w))}) =
            extension_degree(k,l) h`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `B = {x | integral_element (subring_generated k v,l) (h:A->B) x}` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [finite_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring] o
    check (fun th -> concl th = `valuation_subring k (v:A->bool)`)) THEN
  SUBGOAL_THEN `!y:A. y IN v ==> y IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:A. y IN ring_carrier k ==> (h:A->B) y IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k ==> ((h:A->B) y = ring_0 l <=> y = ring_0 k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:A. y IN ring_carrier k ==> ring_inv l ((h:A->B) y) = h(ring_inv k y)) /\
    (!y:A. y IN ring_carrier k /\ ~(y = ring_0 k)
           ==> ring_inv k y IN ring_carrier k /\ ~(ring_inv k y = ring_0 k) /\
               ring_inv k (ring_inv k y) = y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN MATCH_MP_TAC RING_INV_INV THEN
      ASM_SIMP_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_extension(k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated k v,l) (h:A->B) /\
    ring_homomorphism(subring_generated k v,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_FROM_SUBRING_GENERATED;
                 RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(B:B->bool) subring_of l /\ (!y:A. y IN v ==> h y IN B)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `l:B ring`; `h:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN B ==> z IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_monomorphism(subring_generated k v,subring_generated l B) (h:A->B)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain(subring_generated l (B:B->bool)) /\
    field_of_fractions(subring_generated l B,l) I`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN CONJ_TAC THENL
     [MATCH_MP_TAC DEDEKIND_INTEGRAL_CLOSURE_FINITE THEN
      ASM_SIMP_TAC[DVR_IMP_DEDEKIND] THEN
      UNDISCH_TAC
       `finite_algebra(subring_generated k v,subring_generated l B)
                      (h:A->B)` THEN
      EXPAND_TAC "B" THEN REWRITE_TAC[];
      MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_CLOSURE_FRACTIONS THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the maximal ideal m of v *)
  ABBREV_TAC `m = {x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))}` THEN
  SUBGOAL_THEN `maximal_ideal (subring_generated k v) (m:A->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN EXPAND_TAC "m" THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `DVR(subring_generated k (v:A->bool))` THEN
    UNDISCH_TAC `maximal_ideal (subring_generated k v) (m:A->bool)` THEN
    ASM_REWRITE_TAC[DVR; GSYM MAXIMAL_IDEAL_0; CONJUNCT2 SUBRING_GENERATED] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `m:A->bool`]
    INTEGRAL_CLOSURE_DVR_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Qs = {Q | prime_ideal (subring_generated l B) Q /\
              {y | y IN v /\ (h:A->B) y IN Q} = m}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum")) THEN
  SUBGOAL_THEN `!Q. Q IN Qs ==> (Q:B->bool) SUBSET B` ASSUME_TAC THENL
   [EXPAND_TAC "Qs" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  ABBREV_TAC
   `WQ = \Q:B->bool.
          {x | x IN ring_carrier l /\
               (x = ring_0 l \/
                &0 <= dedekind_valuation (subring_generated l B,l) I Q x)}` THEN
  (* facts at each prime over m *)
  SUBGOAL_THEN
   `!Q. Q IN Qs
        ==> valuation_subring l ((WQ:(B->bool)->B->bool) Q) /\
            DVR(subring_generated l (WQ Q)) /\
            (!b. b IN B
                 ==> (b IN {x | x IN WQ Q /\
                                (x = ring_0 l \/ ~(ring_inv l x IN WQ Q))} <=>
                      b IN Q)) /\
            (!y. y IN ring_carrier k ==> ((h:A->B) y IN WQ Q <=> y IN v)) /\
            ramification_index
             (subring_generated k v,subring_generated l (WQ Q)) h
             {x | x IN WQ Q /\ (x = ring_0 l \/ ~(ring_inv l x IN WQ Q))} =
            ramification_index (subring_generated k v,subring_generated l B)
             h Q /\
            residue_degree
             (subring_generated k v,subring_generated l (WQ Q)) h
             {x | x IN WQ Q /\ (x = ring_0 l \/ ~(ring_inv l x IN WQ Q))} =
            residue_degree (subring_generated k v,subring_generated l B) h Q`
  (LABEL_TAC "atQ") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (subring_generated l B) (Q:B->bool) /\
      {y | y IN v /\ (h:A->B) y IN Q} = m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(Q:B->bool) IN Qs` THEN EXPAND_TAC "Qs" THEN
      REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(Q = {ring_0(subring_generated l (B:B->bool))})`
    ASSUME_TAC THENL
     [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(m = {ring_0(k:A ring)})` THEN REWRITE_TAC[] THEN
      SUBST1_TAC(SYM(ASSUME `{y | y IN v /\ (h:A->B) y IN Q} = m`)) THEN
      ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `y:A` THEN ASM_CASES_TAC `(y:A) IN v` THEN
      ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    ABBREV_TAC
     `n = {x | x IN (WQ:(B->bool)->B->bool) Q /\
               (x = ring_0 l \/ ~(ring_inv l x IN WQ Q))}` THEN
    SUBGOAL_THEN
     `valuation_subring l ((WQ:(B->bool)->B->bool) Q) /\
      DVR(subring_generated l (WQ Q))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "WQ" THEN CONJ_TAC THENL
       [MATCH_MP_TAC VALUATION_SUBRING_DEDEKIND_VALUATION;
        MATCH_MP_TAC DEDEKIND_VALUATION_RING_DVR] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `maximal_ideal (subring_generated l ((WQ:(B->bool)->B->bool) Q)) n`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN EXPAND_TAC "n" THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!b. b IN B ==> b IN (WQ:(B->bool)->B->bool) Q /\ (b IN n <=> b IN Q)`
    (LABEL_TAC "cen") THENL
     [X_GEN_TAC `b:B` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated l (B:B->bool)`; `l:B ring`;
                     `I:B->B`; `Q:B->bool`; `n:B->bool`; `b:B`]
        DEDEKIND_VALUATION_RING_CENTRE) THEN
      ASM_REWRITE_TAC[I_THM] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC
           `maximal_ideal (subring_generated l ((WQ:(B->bool)->B->bool) Q)) n`
          THEN EXPAND_TAC "WQ" THEN REWRITE_TAC[];
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]];
        EXPAND_TAC "WQ" THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:A` THEN DISCH_TAC THEN EQ_TAC THENL
       [ALL_TAC; ASM_SMT_TAC[]] THEN
      DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv k (y:A) IN v` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv k (y:A) IN m` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(ASSUME
         `{x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))} = m`)] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B)(ring_inv k y) IN Q` ASSUME_TAC THENL
       [SUBGOAL_THEN `ring_inv k (y:A) IN {y | y IN v /\ (h:A->B) y IN Q}`
        MP_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[IN_ELIM_THM]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B)(ring_inv k y) IN n` MP_TAC THENL
       [USE_THEN "cen" (fun th -> MP_TAC(SPEC `(h:A->B)(ring_inv k y)` th)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      EXPAND_TAC "n" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated k (v:A->bool)`;
                   `subring_generated l (B:B->bool)`; `l:B ring`; `h:A->B`;
                   `I:B->B`; `Q:B->bool`; `n:B->bool`]
      DEDEKIND_VALUATION_RING_LOCAL_INDICES) THEN
    ASM_SIMP_TAC[I_O_ID; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC
       `maximal_ideal (subring_generated l ((WQ:(B->bool)->B->bool) Q)) n`
      THEN EXPAND_TAC "WQ" THEN REWRITE_TAC[];
      EXPAND_TAC "WQ" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* every w over v is some w_Q *)
  SUBGOAL_THEN
   `{w | valuation_subring l w /\
         !y. y IN ring_carrier k ==> ((h:A->B) y IN w <=> y IN v)} =
    IMAGE (WQ:(B->bool)->B->bool) Qs`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `w:B->bool` THEN EQ_TAC THENL
     [STRIP_TAC;
      DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` (CONJUNCTS_THEN2 SUBST1_TAC
        ASSUME_TAC)) THEN
      USE_THEN "atQ" (fun th -> MP_TAC(MP (SPEC `Q:B->bool` th)
        (ASSUME `(Q:B->bool) IN Qs`))) THEN
      SIMP_TAC[]] THEN
    ABBREV_TAC
     `nw = {x:B | x IN (w:B->bool) /\ (x = ring_0 l \/ ~(ring_inv l x IN w))}`
    THEN
    SUBGOAL_THEN `maximal_ideal (subring_generated l w) (nw:B->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN EXPAND_TAC "nw" THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!b:B. b IN B ==> b IN w` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `b:B` THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `b:B`]
        VALUATION_SUBRING_INTEGRAL_EXTENSIONS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `{b:B | b IN B /\ b IN nw}` THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "Qs" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`subring_generated l (B:B->bool)`;
                       `subring_generated l (w:B->bool)`; `I:B->B`;
                       `nw:B->bool`] PRIME_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; I_THM;
                     MAXIMAL_IMP_PRIME_IDEAL] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                     RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
                     RING_HOMOMORPHISM_I; SUBSET; FORALL_IN_IMAGE; I_THM;
                     CARRIER_SUBRING_GENERATED_SUBRING];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM(ASSUME
         `{x:A | x IN v /\ (x = ring_0 k \/ ~(ring_inv k x IN v))} = m`)] THEN
      EXPAND_TAC "nw" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
      ASM_CASES_TAC `(y:A) IN v` THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `y = ring_0(k:A ring)` THEN ASM_SIMP_TAC[RING_INV];
      DISCH_TAC] THEN
    USE_THEN "atQ" (fun th -> MP_TAC(MP (SPEC `{b:B | b IN B /\ b IN nw}` th)
      (ASSUME `{b:B | b IN B /\ b IN nw} IN Qs`))) THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_CLOSURE_CENTRE THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `k:A ring`; `l:B ring`; `v:A->bool`; `nw:B->bool`;
      `{x | x IN (WQ:(B->bool)->B->bool) {b:B | b IN B /\ b IN nw} /\
            (x = ring_0 l \/
             ~(ring_inv l x IN WQ {b:B | b IN B /\ b IN nw}))}`] THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL] THEN
    X_GEN_TAC `b:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:B) IN B` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q Q'. Q IN Qs /\ Q' IN Qs /\
           (WQ:(B->bool)->B->bool) Q = WQ Q' ==> Q = Q'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "atQ" (fun th -> MP_TAC(MP (SPEC `Q:B->bool` th)
      (ASSUME `(Q:B->bool) IN Qs`))) THEN
    USE_THEN "atQ" (fun th -> MP_TAC(MP (SPEC `Q':B->bool` th)
      (ASSUME `(Q':B->bool) IN Qs`))) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `b:B` THEN
    ASM_CASES_TAC `(b:B) IN B` THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:B->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) IN IMAGE (WQ:(B->bool)->B->bool) Qs` MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rand(concl th)) &&
        rator(rand(concl th)) = `IMAGE (WQ:(B->bool)->B->bool)`)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` (CONJUNCTS_THEN2 SUBST1_TAC
        ASSUME_TAC)) THEN
      USE_THEN "atQ" (fun th -> MP_TAC(MP (SPEC `Q:B->bool` th)
        (ASSUME `(Q:B->bool) IN Qs`))) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "sum" (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  USE_THEN "atQ" (fun th -> MP_TAC(MP (SPEC `Q:B->bool` th)
    (ASSUME `(Q:B->bool) IN Qs`))) THEN
  SIMP_TAC[]);;
