(* ========================================================================= *)
(* Galois representations: representations of Galois groups in               *)
(* GL_N over rings with an ideal, in matrix form (the rank N is the          *)
(* dimension of the type; rank 2 is dimindex(:2)). G =                       *)
(* galois_group(k,l) h carries the Krull topology (infgalois.ml). For a ring *)
(* a with an ideal j and r: G -> GL_N(a): galois_rep_finite_level (r kills   *)
(* the pointwise stabilizer of a finite subset of l), the same as an open    *)
(* kernel (GALOIS_REP_FINITE_LEVEL_OPEN); galois_rep_adic_continuous (every  *)
(* reduction of r mod j^n is at finite level), the same as continuity into   *)
(* the j-adic topology of adicmatrixgroups.ml                                *)
(* (GALOIS_REP_ADIC_CONTINUOUS_MAP); galois_rep_adic (a homomorphism with    *)
(* adic continuity) and residual_galois_rep (field coefficients, finite      *)
(* level). Places: valuation_lies_over l (v,m) q (q                          *)
(* lies in the maximal ideal m of the valuation subring v of l); the inertia *)
(* group inertia_group(k,l) h (subring_generated l v) m and the              *)
(* decomposition group decomposition_group(k,l) h m of ANT/decomposition.ml  *)
(* (qbar.ml relates them to the prime m INTER O_l); galois_rep_unramified_at *)
(* (for every (v,m) over q the inertia group maps to 1, for a homomorphism   *)
(* into any group); is_frobenius_at (f is in the decomposition group and     *)
(* acts as x |-> x^q mod m on v). For l Galois over                          *)
(* its prime field (Q-bar), an unramified homomorphism takes one value on    *)
(* the Frobenius elements at a place (GALOIS_REP_FROBENIUS_UNIQUE, by        *)
(* QBAR_FROBENIUS_COSET), and for q prime lying over q in the sense of       *)
(* valuation_lies_over is                                                    *)
(* qbar.ml's (VALUATION_LIES_OVER_PRIME). Unramified at q needs only one     *)
(* place over q (GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE); Frobenius elements     *)
(* exist at every place (IS_FROBENIUS_AT_EXISTS), and for r unramified at q  *)
(* the images of Frobenius elements at places over q are conjugate by images *)
(* of elements of G (GALOIS_REP_FROBENIUS_CONJUGATE). ring_matrix_trace and  *)
(* ring_matrix_charpoly, the trace and the characteristic polynomial of a    *)
(* matrix, are in Library/matrix_groups.ml;                                  *)
(* with the determinant they are invariant under conjugation in GL_N(a), so  *)
(* for r: G -> GL_N(a) unramified at a prime p they take one value at all    *)
(* Frobenius elements over p (GALOIS_REP_FROBENIUS_CHARPOLY). Base change    *)
(* along a ring homomorphism f is \g. ring_matrix_map f (r g) (              *)
(* adic along f with f(j) in j',                                             *)
(* GALOIS_REP_ADIC_BASE_CHANGE), the residual representation is the base     *)
(* change along ring_coset a j (GALOIS_REP_ADIC_RESIDUAL), and               *)
(* galois_rep_equiv is conjugacy by one c in GL_N(a), with                   *)
(* its laws and compatibilities. Irreducibility: galois_rep_irreducible and  *)
(* galois_rep_absolutely_irreducible (                                       *)
(* the latter in its span form) for the matrix                               *)
(* action on the free module; absolute irreducibility is the span of the     *)
(* r(g) being all matrices (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION), so it     *)
(* survives base change (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE);     *)
(* characters are traces (GROUP_CHARACTER_MATRIX_ACTION), so the Library's   *)
(* CARAYOL_THEOREM and ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_CHARACTER give    *)
(* equivalence and absolute irreducibility from equal traces or              *)
(* characteristic polynomials. The l-adic cyclotomic character of            *)
(* ladicchar.ml is the case N = 1 (LADIC_CYCLOTOMIC_CHARACTER_GALOIS_REP). A *)
(* representation at finite level is unramified outside a finite set of      *)
(* primes (GALOIS_REP_FINITE_LEVEL_UNRAMIFIED_COFINITE), and the inflation   *)
(* of a representation of G_{Q,S} = Gal(K_S/Q) is unramified outside S       *)
(* (GALOIS_REP_INFLATION_UNRAMIFIED_OUTSIDE). frobenius_density l (each s in *)
(* Gal(l/Q) has, for primes p outside                                        *)
(* any finite set, a power prime to its order conjugate to the Frobenius     *)
(* element at every prime of O_l over p with finite residue field) is a      *)
(* named hypothesis for the theorems that need it, never                     *)
(* an axiom; under it for all finite Galois subfields, characteristic        *)
(* polynomials (or traces and determinants) at Frobenius elements determine  *)
(* those of rank-2 representations at finite level or adic everywhere        *)
(* (GALOIS_REP_CHARPOLY_EQ_OF_FROBENIUS,                                     *)
(* GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS), and values at Frobenius        *)
(* elements determine characters (GALOIS_CHARACTER_EQ_OF_FROBENIUS); a       *)
(* rank-2 representation over a field is not absolutely irreducible when its *)
(* Frobenius elements in a normal subgroup of G with abelian quotient are    *)
(* unipotent (GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS), *)
(* and under it rank-2 representations with equal characteristic polynomials *)
(* at Frobenius elements are equivalent, adic ones when the residual         *)
(* representation is absolutely irreducible                                  *)
(* (GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS,                             *)
(* GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS). galois_rep_det_cyclotomic (k,l)  *)
(* h a j r p: p is in j, and det r(g) - b is in                              *)
(* (p^n) whenever g acts on the p^n-th roots of unity of l as x |-> x^b;     *)
(* with cyclotomic_character it says det r(g) == chi_{p^n}(g) mod p^n        *)
(* (GALOIS_REP_DET_CYCLOTOMIC_CHARACTER). It holds when it holds modulo      *)
(* every power of j (GALOIS_REP_DET_CYCLOTOMIC_QUOTIENTS, by Krull's         *)
(* intersection theorem for the ideal (p^n)), and under frobenius_density    *)
(* when det r(Frob_q) = q outside a finite set                               *)
(* (GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS); at finite level in         *)
(* characteristic p, det r(Frob_q) = q^d gives det r = chi_p^d               *)
(* (GALOIS_REP_DET_CYCLOTOMIC_POW_OF_FROBENIUS). It survives base change and *)
(* equivalence, is detected along jointly injective maps to rings in which p *)
(* is nilpotent, and gives det 1 on inertia at primes q <> p. The inertia    *)
(* group at a place over an odd prime p acts nontrivially on the p-th roots  *)
(* of unity (QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT, Q(zeta_p) being totally *)
(* ramified at p). galois_rep_odd (det r(c) = -1 for every c                 *)
(* with c c = 1 and c <> 1) follows from a cyclotomic determinant when such  *)
(* c invert the p-power roots of unity (GALOIS_REP_DET_CYCLOTOMIC_ODD,       *)
(* _ODD_CHAR; GALOIS_REP_DET_CYCLOTOMIC_INVERSE: an element inverting them   *)
(* has det -1 mod p^n, exactly -1 over a local Noetherian ring or in         *)
(* characteristic p). Every nontrivial involution of an algebraically closed *)
(* field of characteristic 0 inverts the roots of unity (                    *)
(* GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY, FLT/conjugation.ml), so for such   *)
(* an l a cyclotomic determinant makes r odd                                 *)
(* (GALOIS_REP_DET_CYCLOTOMIC_IMP_ODD, _IMP_ODD_CHAR).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 81 of the 104 theorems of this file are kept. *)

needs "FLT/qbar.ml";;
needs "FLT/adicmatrixgroups.ml";;
needs "FLT/matrixdeformations.ml";;
needs "FLT/ladicchar.ml";;
needs "FLT/conjugation.ml";;
needs "Library/ring_det.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_split.ml";;

(* ------------------------------------------------------------------------- *)
(* Homomorphisms from a topological group into a discrete group are          *)
(* continuous iff their kernel is open                                       *)
(* (CONTINUOUS_MAP_GROUP_HOMOMORPHISM_DISCRETE; a coset of an open subgroup  *)
(* is open, OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES, and an open neighbourhood  *)
(* of 1 inside a subgroup makes it open, OPEN_IN_SUBGROUP_NEIGHBOURHOOD).    *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finite level and adic continuity. A homomorphism r from G to H is at      *)
(* finite level when r kills every g fixing a finite subset s of l; this is  *)
(* an open kernel in the Krull topology (GALOIS_REP_FINITE_LEVEL_OPEN, by    *)
(* OPEN_IN_KRULL_TOPOLOGY_SUBGROUP). r: G -> GL_N(a) is adically continuous  *)
(* for an ideal j when every reduction mod j^n is at finite level; for a     *)
(* homomorphism this is continuity into general_linear_adic_topology a j     *)
(* (GALOIS_REP_ADIC_CONTINUOUS_MAP, by                                       *)
(* CONTINUOUS_MAP_INTO_GENERAL_LINEAR_ADIC). galois_rep_adic (with free rank *)
(* N) and residual_galois_rep bundle the homomorphism property with these    *)
(* conditions. Composing with a homomorphism H -> H' keeps finite level      *)
(* (GALOIS_REP_FINITE_LEVEL_COMPOSE). For the zero ideal, adic continuity is *)
(* finite level (GALOIS_REP_ADIC_ZERO_IDEAL: the reduction mod {0}^0 is to   *)
(* the zero ring, and mod {0}^n for n >= 1 is injective), so a residual      *)
(* representation is an adic one over a field for its zero ideal             *)
(* (RESIDUAL_GALOIS_REP_ADIC).                                               *)
(* A homomorphism killing every g fixing s pointwise takes one value on      *)
(* elements of G that agree on s (GALOIS_REP_FIXED_SET_AGREE). An adic       *)
(* representation over a local Noetherian ring a, j proper, is at finite     *)
(* level modulo every ideal J with a/J finite                                *)
(* (GALOIS_REP_ADIC_FINITE_LEVEL_QUOTIENT), since J contains a power of j    *)
(* (IDEAL_POW_SUBSET_FINITE_QUOTIENT).                                       *)
(* ------------------------------------------------------------------------- *)

let galois_rep_finite_level = new_definition
 `galois_rep_finite_level (k:A ring,l:B ring) (h:A->B) (H:C group)
                          (r:(B->B)->C) <=>
        ?s. FINITE s /\ s SUBSET ring_carrier l /\
            !g. g IN group_carrier(galois_group(k,l) h) /\
                (!x. x IN s ==> g x = x)
                ==> r g = group_id H`;;

let GALOIS_REP_FINITE_LEVEL_OPEN = prove
 (`!(h:A->B) k l (H:C group) r.
        group_homomorphism (galois_group(k,l) h,H) r
        ==> (galois_rep_finite_level (k,l) h H r <=>
             open_in (krull_topology(k,l) h)
                     (group_kernel (galois_group(k,l) h,H) r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP OPEN_IN_KRULL_TOPOLOGY_SUBGROUP
                          (MATCH_MP SUBGROUP_GROUP_KERNEL th)]) THEN
  REWRITE_TAC[galois_rep_finite_level; SUBSET; group_kernel; IN_ELIM_THM] THEN
  REWRITE_TAC[TAUT `(p /\ q ==> p /\ r) <=> (p /\ q ==> r)`]);;

let GALOIS_REP_FINITE_LEVEL_COMPOSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (H:C group) (H':D group) r (f:C->D).
        galois_rep_finite_level (k,l) h H r /\ group_homomorphism(H,H') f
        ==> galois_rep_finite_level (k,l) h H' (\g. f(r g))`,
  REWRITE_TAC[galois_rep_finite_level; group_homomorphism] THEN
  SMT_TAC[]);;

let GALOIS_REP_FIXED_SET_AGREE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (H:C group) (r:(B->B)->C) s g g'.
        group_homomorphism(galois_group(k,l) h,H) r /\
        (!f. f IN group_carrier(galois_group(k,l) h) /\
             (!x. x IN s ==> f x = x)
             ==> r f = group_id H) /\
        g IN group_carrier(galois_group(k,l) h) /\
        g' IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN s ==> g x = g' x)
        ==> r g = r g'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `G = galois_group(k:A ring,l:B ring) h` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `group_mul G (group_inv G g') (g:B->B)`) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN ANTS_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(g':B->B) IN group_carrier G` THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[PERMUTES_INVERSES];
    DISCH_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(r:(B->B)->C) (group_mul G g' (group_mul G (group_inv G g') g))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                                       GROUP_MUL; GROUP_INV]) THEN
    MATCH_MP_TAC GROUP_MUL_RID THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism]) THEN ASM SET_TAC[]]);;

let galois_rep_adic_continuous = new_definition
 `galois_rep_adic_continuous (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                             (r:(B->B)->R^N^N) <=>
        !n. galois_rep_finite_level (k,l) h
              (general_linear_group(quotient_ring a (ideal_pow a j n)))
              (\g. ring_matrix_map (ring_coset a (ideal_pow a j n)) (r g))`;;

let galois_rep_adic = new_definition
 `galois_rep_adic (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                  (r:(B->B)->R^N^N) <=>
        group_homomorphism (galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_adic_continuous (k,l) h a j r`;;

let residual_galois_rep = new_definition
 `residual_galois_rep (k:A ring,l:B ring) (h:A->B) (a:R ring)
                      (r:(B->B)->R^N^N) <=>
        field a /\
        group_homomorphism (galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_finite_level (k,l) h (general_linear_group a) r`;;

let GALOIS_REP_ADIC_ZERO_IDEAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N).
        galois_rep_adic (k,l) h a {ring_0 a} r <=>
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_finite_level (k,l) h (general_linear_group a) r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  ASM_CASES_TAC
   `group_homomorphism(galois_group(k:A ring,l:B ring) h,
                       general_linear_group (a:R ring)) (r:(B->B)->R^N^N)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(k:A ring,l:B ring) h)
        ==> ring_matrix (a:R ring) ((r:(B->B)->R^N^N) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n g. g IN group_carrier(galois_group(k:A ring,l:B ring) h)
          ==> (ring_matrix_map (ring_coset a (ideal_pow a {ring_0 a} n))
                ((r:(B->B)->R^N^N) g) =
               ring_matrix_1 (quotient_ring a (ideal_pow a {ring_0 a} n)) <=>
               n = 0 \/ r g = ring_matrix_1 a)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`a:R ring`; `quotient_ring (a:R ring) (ideal_pow a {ring_0 a} n)`;
      `ring_coset (a:R ring) (ideal_pow a {ring_0 a} n)`]
     RING_MATRIX_MAP_1) THEN
    SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_RING_COSET_EQ; RING_IDEAL_IDEAL_POW;
                 RING_MATRIX_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `a:R ring` RING_MATRIX_1) THEN
    REWRITE_TAC[ring_matrix] THEN REPEAT DISCH_TAC THEN
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[IDEAL_POW_0; NOT_SUC] THENL
     [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN `ideal_pow (a:R ring) {ring_0 a} (SUC n') = {ring_0 a}`
    SUBST1_TAC THENL
     [REWRITE_TAC[IDEAL_POW_SUC] THEN MATCH_MP_TAC IDEAL_PROD_LZERO THEN
      MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_SING; RING_SUB_EQ_0; CART_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[] THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH_RULE `~(1 = 0)`];
    MESON_TAC[]]);;

let RESIDUAL_GALOIS_REP_ADIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N).
        residual_galois_rep (k,l) h a r <=>
        field a /\ galois_rep_adic (k,l) h a {ring_0 a} r`,
  REWRITE_TAC[residual_galois_rep; GALOIS_REP_ADIC_ZERO_IDEAL]);;

let GALOIS_REP_ADIC_FINITE_LEVEL_QUOTIENT = prove
 (`!(k:A ring) (l:B ring) h (a:R ring) j (r:(B->B)->R^N^N) J.
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        ring_ideal a J /\ FINITE(ring_carrier(quotient_ring a J)) /\
        galois_rep_adic (k,l) h a j r
        ==> galois_rep_finite_level (k,l) h
              (general_linear_group(quotient_ring a J))
              (\g. ring_matrix_map (ring_coset a J) (r g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `J:R->bool`]
    IDEAL_POW_SUBSET_FINITE_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
    GEN_REWRITE_RULE I [galois_rep_adic_continuous]) THEN
  REWRITE_TAC[galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k,l) (h:A->B)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (MATCH_MP
    RING_HOMOMORPHISM_RING_COSET (ASSUME `ring_ideal a (J:R->bool)`)))] THEN
  MP_TAC(ISPECL [`a:R ring`; `J:R->bool`; `(r:(B->B)->R^N^N) g`;
                 `ring_matrix_1 a:R^N^N`]
    RING_MATRIX_MAP_RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_MATRIX_1] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
    concl th = `ideal_pow a j n SUBSET (J:R->bool)`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ideal_pow a j n:R->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_1 (MATCH_MP
    RING_HOMOMORPHISM_RING_COSET
    (ISPECL [`a:R ring`; `j:R->bool`; `n:num`] RING_IDEAL_IDEAL_POW)))] THEN
  MP_TAC(ISPECL [`a:R ring`; `ideal_pow a j n:R->bool`;
                 `(r:(B->B)->R^N^N) g`; `ring_matrix_1 a:R^N^N`]
    RING_MATRIX_MAP_RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[RING_MATRIX_1; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Places, inertia and Frobenius elements. A valuation subring v of l with   *)
(* maximal ideal m lies over q when q is in m; r is unramified at q when it  *)
(* kills the inertia group of every such (v,m) (composing with a             *)
(* homomorphism H -> H' keeps it, GALOIS_REP_UNRAMIFIED_AT_COMPOSE); f is a  *)
(* Frobenius element at (v,m) for q when f is in the decomposition group of  *)
(* m and f(x) == x^q (mod m) on v. For l of characteristic 0 Galois over its *)
(* prime field, the Frobenius elements at (v,m) form one coset of the        *)
(* inertia group (QBAR_FROBENIUS_COSET, with                                 *)
(* ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA to pass between m and m *)
(* INTER O_l), so a homomorphism unramified at q takes the same value on all *)
(* of them (GALOIS_REP_FROBENIUS_UNIQUE). For q prime, lying over q is       *)
(* qbar.ml's form (!n. ring_of_int l n IN m <=> &q divides n)                *)
(* (VALUATION_LIES_OVER_PRIME: the residue field v/m has characteristic      *)
(* dividing q, and not 1), and for Q-bar a Frobenius element at (v,m) is one *)
(* in the decomposition group of m INTER O_l acting as x |-> x^q mod m on    *)
(* O_l, qbar.ml's form (IS_FROBENIUS_AT_RING_OF_INTEGERS: every residue      *)
(* class of v has a representative in O_l,                                   *)
(* QBAR_RESIDUE_FIELD_RING_OF_INTEGERS). All places over q are conjugate     *)
(* (QBAR_VALUATION_SUBRING_TRANSITIVE), and conjugation by f in G carries    *)
(* the inertia group at (v,m) to the one at the image place                  *)
(* (INERTIA_GROUP_VALUATION_CONJUGATE), so unramified at q needs only one    *)
(* place over q (GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE); it carries Frobenius   *)
(* elements to Frobenius elements (IS_FROBENIUS_AT_CONJUGATE), and these     *)
(* exist at every place over a prime (IS_FROBENIUS_AT_EXISTS, by             *)
(* QBAR_FROBENIUS_LIFT). So for r unramified at p the images of Frobenius    *)
(* elements at any two places over p are conjugate by the image of an        *)
(* element of G (GALOIS_REP_FROBENIUS_CONJUGATE).                            *)
(* ------------------------------------------------------------------------- *)

let valuation_lies_over = new_definition
 `valuation_lies_over (l:B ring) (v,m) q <=>
        valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
        ring_of_int l (&q) IN m`;;

let VALUATION_LIES_OVER_PRIME = prove
 (`!(l:B ring) v m p.
        prime p
        ==> (valuation_lies_over l (v,m) p <=>
             valuation_subring l v /\ maximal_ideal (subring_generated l v) m /\
             !n. ring_of_int l n IN m <=> &p divides n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[valuation_lies_over] THEN
  ASM_CASES_TAC `valuation_subring (l:B ring) v` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `maximal_ideal (subring_generated (l:B ring) v) m` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL
   [DISCH_TAC;
    DISCH_THEN(MP_TAC o SPEC `&p:int`) THEN
    REWRITE_TAC[INTEGER_RULE `!d:int. d divides d`]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN
   `!n. ring_of_int (l:B ring) n IN m <=>
        &(ring_char(quotient_ring (subring_generated l v) m)) divides n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:int` THEN REWRITE_TAC[GSYM RING_OF_INT_EQ_0] THEN
    SUBGOAL_THEN
     `ring_of_int (l:B ring) n = ring_of_int (subring_generated l v) n`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated (l:B ring) v`; `m:B->bool`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
                                                   th)]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_INT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_char(quotient_ring (subring_generated (l:B ring) v) m) = p`
   (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `ring_of_int (l:B ring) (&p) IN m` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM num_divides] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [prime]) THEN
  DISCH_THEN(MP_TAC o
    SPEC `ring_char(quotient_ring (subring_generated (l:B ring) v) m)` o
    CONJUNCT2) THEN
  MATCH_MP_TAC(TAUT `~q ==> (p ==> q \/ r) ==> p ==> r`) THEN
  REWRITE_TAC[RING_CHAR_EQ_1] THEN MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING]);;

let galois_rep_unramified_at = new_definition
 `galois_rep_unramified_at (k:A ring,l:B ring) (h:A->B) (H:C group)
                           (r:(B->B)->C) q <=>
        !v m g. valuation_lies_over l (v,m) q /\
                g IN group_carrier
                      (inertia_group(k,l) h (subring_generated l v) m)
                ==> r g = group_id H`;;

let GALOIS_REP_UNRAMIFIED_AT_COMPOSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (H:C group) (H':D group) r (f:C->D) q.
        galois_rep_unramified_at (k,l) h H r q /\ group_homomorphism(H,H') f
        ==> galois_rep_unramified_at (k,l) h H' (\g. f(r g)) q`,
  REWRITE_TAC[galois_rep_unramified_at; group_homomorphism] THEN
  MESON_TAC[]);;

let is_frobenius_at = new_definition
 `is_frobenius_at (k:A ring,l:B ring) (h:A->B) (v,m) q (f:B->B) <=>
        f IN group_carrier(decomposition_group(k,l) h m) /\
        !x. x IN v ==> ring_sub l (f x) (ring_pow l x q) IN m`;;

let IS_FROBENIUS_AT_RING_OF_INTEGERS = prove
 (`!(k:A ring) p v m q f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> (is_frobenius_at (subfield_generated k {},k) I (v,m) q f <=>
             f IN group_carrier
                   (decomposition_group(subfield_generated k {},k) I
                      (m INTER ring_carrier(ring_of_integers k))) /\
             !x. x IN ring_carrier(ring_of_integers k)
                 ==> ring_sub k (f x) (ring_pow k x q) IN m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[is_frobenius_at] THEN
  ASM_CASES_TAC
   `f IN group_carrier
          (decomposition_group(subfield_generated k {},k) (I:A->A) m)`
  THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  EQ_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET v` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
          (galois_group(subfield_generated k {},k) I) /\
    IMAGE f m = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier
            (decomposition_group(subfield_generated k {},k)
               (I:A->A) m)` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (f:A->A) v = v` ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier
            (decomposition_group(subfield_generated k {},k)
               (I:A->A) m)` THEN
    ASM_SIMP_TAC[VALUATION_SUBRING_DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
    REWRITE_RULE[ring_automorphism] o
    MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_RESIDUE_FIELD_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset (subring_generated k v) m (x:A) IN
    ring_carrier(quotient_ring (subring_generated k v) m)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `(y:A) IN v` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k x y IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`; `x:A`; `y:A`]
      RING_COSET_EQ) THEN
    ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN v ==> ring_pow k z q IN v` ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `z:A`; `q:num`]
        RING_POW) THEN
      ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED];
      ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k x q) (ring_pow k y q) IN (m:A->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated (k:A ring) v`; `m:A->bool`;
                   `ring_pow k (x:A) q`; `ring_pow k (y:A) q`]
      RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_SUB_SUBRING_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `!z:A. ring_pow k z q = ring_pow (subring_generated k v) z q`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[RING_POW_SUBRING_GENERATED]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k ((f:A->A) x) (f y) IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`] RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    UNDISCH_TAC `IMAGE (f:A->A) m = m` THEN
    UNDISCH_TAC `ring_sub k x (y:A) IN m` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k ((f:A->A) y) (ring_pow k y q) IN (m:A->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) x IN ring_carrier k /\ f y IN ring_carrier k /\
    ring_pow k x q IN ring_carrier k /\ ring_pow k y q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th -> concl th = `ring_homomorphism (k,k) (f:A->A)`)) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((f:A->A) x) (ring_pow k x q) =
    ring_sub k
     (ring_add k (ring_sub k (f y) (ring_pow k y q)) (ring_sub k (f x) (f y)))
     (ring_sub k (ring_pow k x q) (ring_pow k y q))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(f:A->A) x IN ring_carrier k` THEN
    UNDISCH_TAC `(f:A->A) y IN ring_carrier k` THEN
    UNDISCH_TAC `ring_pow k (x:A) q IN ring_carrier k` THEN
    UNDISCH_TAC `ring_pow k (y:A) q IN ring_carrier k` THEN
    SPEC_TAC(`ring_pow k (x:A) q`,`b:A`) THEN
    SPEC_TAC(`ring_pow k (y:A) q`,`d:A`) THEN
    SPEC_TAC(`(f:A->A) x`,`a:A`) THEN SPEC_TAC(`(f:A->A) y`,`c:A`) THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN m /\ b IN m ==> ring_sub k a b IN m /\ ring_add k a b IN m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `ring_sub k a b = ring_sub (subring_generated k v) a (b:A)`
      SUBST1_TAC THENL
       [REWRITE_TAC[RING_SUB_SUBRING_GENERATED];
        ASM_SIMP_TAC[IN_RING_IDEAL_SUB]];
      SUBGOAL_THEN `ring_add k a b = ring_add (subring_generated k v) a (b:A)`
      SUBST1_TAC THENL
       [REWRITE_TAC[SUBRING_GENERATED]; ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_FROBENIUS_UNIQUE = prove
 (`!(k:A ring) (H:C group) (r:(A->A)->C) p v m f g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,H) r /\
        galois_rep_unramified_at (subfield_generated k {},k) I H r p /\
        valuation_lies_over k (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p g
        ==> r f = r g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "unr")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC MP_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) (ASSUME_TAC o SYM)) THEN
  ASM_REWRITE_TAC[is_frobenius_at] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP VALUATION_SUBRING_RING_OF_INTEGERS) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `f:A->A`; `g:A->A`] QBAR_FROBENIUS_COSET) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "unr" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`;
                                      `inverse (f:A->A) o (g:A->A)`] o
    GEN_REWRITE_RULE I [galois_rep_unramified_at]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `f IN group_carrier
          (galois_group(subfield_generated k {},k) (I:A->A)) /\
    g IN group_carrier
          (galois_group(subfield_generated k {},k) (I:A->A))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `g = group_mul (galois_group(subfield_generated k {},k) (I:A->A))
          f (group_mul (galois_group(subfield_generated k {},k) I)
               (group_inv (galois_group(subfield_generated k {},k) I)
                  f) g)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k {},k) (I:A->A))
     (group_inv (galois_group(subfield_generated k {},k) I) f) g
    IN group_carrier (galois_group(subfield_generated k {},k) I)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[GALOIS_GROUP] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE; GALOIS_GROUP]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[GROUP_MUL_RID]);;

let INERTIA_GROUP_VALUATION_CONJUGATE = prove
 (`!(k:A ring) v m v' m' f.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        valuation_subring k v' /\ maximal_ideal (subring_generated k v') m' /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE f (m INTER ring_carrier(ring_of_integers k)) =
        m' INTER ring_carrier(ring_of_integers k)
        ==> group_carrier
             (inertia_group(subfield_generated k {},k) I
                (subring_generated k v') m') =
            IMAGE (\g. f o g o inverse f)
             (group_carrier
               (inertia_group(subfield_generated k {},k) I
                  (subring_generated k v) m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INERTIA_GROUP_CONJUGATE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED_BY_SUBRING_GENERATED];
    REWRITE_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
    MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
    EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[]]);;

let GALOIS_REP_UNRAMIFIED_AT_ONE_PLACE = prove
 (`!(k:A ring) (H:C group) (r:(A->A)->C) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,H) r /\
        valuation_lies_over k (v,m) p /\
        (!g. g IN group_carrier
                   (inertia_group(subfield_generated k {},k) I
                      (subring_generated k v) m)
             ==> r g = group_id H)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I H
              r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one")))))) THEN
  REWRITE_TAC[galois_rep_unramified_at] THEN
  MAP_EVERY X_GEN_TAC [`v':A->bool`; `m':A->bool`; `g':A->A`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`; `f:A->A`]
    INERTIA_GROUP_VALUATION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `g' IN group_carrier
          (inertia_group(subfield_generated k {},k) (I:A->A)
             (subring_generated k v') m')` THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(g:A->A) IN group_carrier
          (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `g IN group_carrier
            (inertia_group(subfield_generated k {},k) (I:A->A)
               (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated k {},k) (I:A->A)`]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "one" (MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) o g o inverse f =
    group_mul (galois_group(subfield_generated k {},k) I) f
     (group_mul (galois_group(subfield_generated k {},k) I) g
       (group_inv (galois_group(subfield_generated k {},k) I) f))`
  SUBST1_TAC THENL [REWRITE_TAC[GALOIS_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RINV]);;

let IS_FROBENIUS_AT_CONJUGATE = prove
 (`!(k:A ring) p v m v' m' f g q.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        valuation_lies_over k (v,m) p /\ valuation_lies_over k (v',m') p /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        IMAGE f (m INTER ring_carrier(ring_of_integers k)) =
        m' INTER ring_carrier(ring_of_integers k) /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q g
        ==> is_frobenius_at (subfield_generated k {},k) I (v',m') q
              (f o g o inverse f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `q:num`;
                 `g:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v':A->bool`; `m':A->bool`; `q:num`;
                 `(f:A->A) o g o inverse f`]
                IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fr")) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[DECOMPOSITION_GROUP_CONJUGATE] THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `g:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:A->A) IN group_carrier
       (decomposition_group (subfield_generated k {},k) I
          (m INTER ring_carrier (ring_of_integers k)))` THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`] GALOIS_GROUP_INVERSE) THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`] GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`] GALOIS_GROUP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP PERMUTES_INVERSES) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `inverse (f:A->A) x IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `inverse (f:A->A)`]
                  GALOIS_GROUP_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier(ring_of_integers k)
          ==> ring_sub k (f(g y)) (ring_pow k (f y) q) IN m'`
  (MP_TAC o SPEC `inverse (f:A->A) x`) THENL
   [ALL_TAC; ASM_REWRITE_TAC[o_THM]] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:A->A) y IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`; `g:A->A`] GALOIS_GROUP_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k ((g:A->A) y) (ring_pow k y q) IN
    m INTER ring_carrier(ring_of_integers k)`
  MP_TAC THENL
   [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [REMOVE_THEN "fr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `(g:A->A) y`;
                     `ring_pow k (y:A) q`] RING_SUB) THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `y:A`; `q:num`]
                    RING_POW) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPEC `f:A->A` o MATCH_MP FUN_IN_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(f:A->A) (ring_sub k ((g:A->A) y) (ring_pow k y q)) =
    ring_sub k (f(g y)) (ring_pow k (f y) q)`
  SUBST1_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
                  RING_HOMOMORPHISM_SUB) THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `f:A->A`]
                  RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[RING_POW];
    SIMP_TAC[IN_INTER]]);;

let IS_FROBENIUS_AT_EXISTS = prove
 (`!(k:A ring) p v m.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p
        ==> ?f. is_frobenius_at (subfield_generated k {},k) I
                  (v,m) p f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`]
    IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let GALOIS_REP_FROBENIUS_CONJUGATE = prove
 (`!(k:A ring) (H:C group) (r:(A->A)->C) p v m v' m' g g'.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,H) r /\
        galois_rep_unramified_at (subfield_generated k {},k) I H r p /\
        valuation_lies_over k (v,m) p /\ valuation_lies_over k (v',m') p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p g /\
        is_frobenius_at (subfield_generated k {},k) I (v',m') p g'
        ==> ?f. f IN group_carrier
                      (galois_group(subfield_generated k {},k) I) /\
                r g' = r(f o g o inverse f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  MP_TAC(ISPECL [`k:A ring`; `v':A->bool`; `m':A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`]
    QBAR_VALUATION_SUBRING_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `H:C group`; `r:(A->A)->C`; `p:num`;
                 `v':A->bool`; `m':A->bool`; `g':A->A`;
                 `(f:A->A) o g o inverse f`] GALOIS_REP_FROBENIUS_UNIQUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `v':A->bool`; `m':A->bool`; `f:A->A`; `g:A->A`; `p:num`]
    IS_FROBENIUS_AT_CONJUGATE) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unramified outside finite sets, and G_{Q,S}. An element of the inertia    *)
(* group at a place over p fixes a finite Galois subextension e pointwise    *)
(* when the inertia group of e at that place is trivial                      *)
(* (QBAR_INERTIA_GROUP_FIXES_SUBFIELD, by QBAR_INERTIA_GROUP_RESTRICTION),   *)
(* which holds when p is unramified in e                                     *)
(* (QBAR_INERTIA_GROUP_SUBFIELD_UNRAMIFIED, by                               *)
(* NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP), for example when p does not       *)
(* divide the discriminant of e (QBAR_INERTIA_GROUP_SUBFIELD_DISCRIMINANT,   *)
(* by UNRAMIFIED_DISCRIMINANT). So a homomorphism killing Gal(Q-bar/e) is    *)
(* unramified at every p unramified in e                                     *)
(* (GALOIS_REP_UNRAMIFIED_AT_FIXED_SUBFIELD), one at finite level is         *)
(* unramified outside the finitely many primes dividing the discriminant of  *)
(* a finite Galois e containing its finite set                               *)
(* (GALOIS_REP_FINITE_LEVEL_UNRAMIFIED_COFINITE;                             *)
(* FINITE_GALOIS_SUBFIELDS_FINITE, NUMBER_FIELD_FINITE_RAMIFIED_PRIMES), and *)
(* the inflation to G_Q of a representation of G_{Q,S} = galois_group(Q,     *)
(* subfield_generated k K_S) I, K_S = maximal_unramified_outside, through    *)
(* restriction to K_S is unramified at every prime whose ideal is not in S   *)
(* (GALOIS_REP_INFLATION_UNRAMIFIED_OUTSIDE), so mazurgalois.ml's universal  *)
(* representation inflates to one of G_Q unramified outside S. A Galois      *)
(* group over a ring k mapped into a field l by h is the Galois group over   *)
(* the subfield generated by h(k) (Library/galois.ml's                       *)
(* GALOIS_GROUP_SUBFIELD_GENERATED_IMAGE), also as a topological group       *)
(* (KRULL_TOPOLOGY_SUBFIELD_GENERATED_IMAGE), so local Galois groups         *)
(* galois_group(r,w) u over a DVR or a PID inside Q-bar are subgroups of     *)
(* G_Q; and for any e the restriction to K_S is a continuous homomorphism    *)
(* from galois_group(subfield_generated k e,k) I to G_{Q,S} for the Krull    *)
(* topologies (GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS:       *)
(* GALOIS_GROUP_RESTRICTION_NORMAL on GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE, and *)
(* CONTINUOUS_MAP_POINTWISE_TOPOLOGY), the map iv p : D_p -> G_{Q,S} of the  *)
(* local conditions at p.                                                    *)
(* ------------------------------------------------------------------------- *)

let QBAR_INERTIA_GROUP_FIXES_SUBFIELD = prove
 (`!(k:A ring) p v m e g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        group_carrier
         (inertia_group(subfield_generated k {},
                        subfield_generated k e) I
            (ring_of_integers(subfield_generated k e))
            (m INTER ring_carrier(ring_of_integers(subfield_generated k e)))) =
        {I} /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> !x. x IN e ==> g x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `e:A->bool`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A` o MATCH_MP (SET_RULE
   `!(f:(A->A)->(A->A)) s t. IMAGE f s = t ==> !x. x IN s ==> f x IN t`)) THEN
  ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY; FUN_EQ_THM; I_THM] THEN MESON_TAC[]);;

let QBAR_INERTIA_GROUP_SUBFIELD_UNRAMIFIED = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        weakly_unramified (ring_of_integers(subfield_generated k {}),
                    ring_of_integers(subfield_generated k e)) I
         (ideal_generated (ring_of_integers(subfield_generated k {}))
                          {ring_of_num k p})
        ==> group_carrier
             (inertia_group(subfield_generated k {},
                            subfield_generated k e) I
               (ring_of_integers(subfield_generated k e))
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e)))) =
            {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
    ASM_SIMP_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring) {}) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k e)
                     I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated (k:A ring) {}))
     (ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p}) /\
    ~(ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
     `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                      {ring_of_num k p}`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                    {ring_of_num k p} SUBSET
    m INTER ring_carrier(ring_of_integers(subfield_generated k e))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `{x | x IN ring_carrier(ring_of_integers
                              (subfield_generated (k:A ring) {})) /\
           I x IN m INTER
                  ring_carrier(ring_of_integers(subfield_generated k e))}` THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[SUBSET; IN_ELIM_THM; I_THM]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; I_THM; IN_INTER] THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN
      UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over];
      MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `ring_of_integers(subfield_generated (k:A ring) e)` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS; MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (k:A ring) {}`;
    `subfield_generated (k:A ring) e`;
    `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                     {ring_of_num k p}`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) e))`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IMAGE_I;
               CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC
   `weakly_unramified (ring_of_integers(subfield_generated k {}),
                ring_of_integers(subfield_generated k e)) (I:A->A)
     (ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                      {ring_of_num k p})` THEN
  REWRITE_TAC[weakly_unramified] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IMAGE_I]);;

let QBAR_INERTIA_GROUP_SUBFIELD_DISCRIMINANT = prove
 (`!(k:A ring) p v m e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ valuation_lies_over k (v,m) p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        ~(&p divides number_field_discriminant(subfield_generated k e))
        ==> group_carrier
             (inertia_group(subfield_generated k {},
                            subfield_generated k e) I
               (ring_of_integers(subfield_generated k e))
               (m INTER
                ring_carrier(ring_of_integers(subfield_generated k e)))) =
            {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC QBAR_INERTIA_GROUP_SUBFIELD_UNRAMIFIED THEN
  MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                   `k:A ring`] GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
    ASM_SIMP_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  MATCH_MP_TAC UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED THEN
  MATCH_MP_TAC UNRAMIFIED_DISCRIMINANT THEN EXISTS_TAC `p:num` THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY; GSYM RING_OF_INT_OF_NUM] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `&p:int`]
      RING_OF_INT_IN_RING_OF_INTEGERS) THEN
    REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED]]);;

let GALOIS_REP_UNRAMIFIED_AT_FIXED_SUBFIELD = prove
 (`!(k:A ring) (H:C group) (r:(A->A)->C) p e.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
             (!x. x IN e ==> g x = x)
             ==> r g = group_id H) /\
        (!v m. valuation_lies_over k (v,m) p
               ==> group_carrier
                    (inertia_group(subfield_generated k {},
                                   subfield_generated k e) I
                      (ring_of_integers(subfield_generated k e))
                      (m INTER
                       ring_carrier(ring_of_integers
                                     (subfield_generated k e)))) =
                   {I})
        ==> galois_rep_unramified_at (subfield_generated k {},k) I H
              r p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "fix") (LABEL_TAC "unr")))))) THEN
  REWRITE_TAC[galois_rep_unramified_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `g:A->A`] THEN STRIP_TAC THEN
  REMOVE_THEN "fix" MATCH_MP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `g IN group_carrier
            (inertia_group(subfield_generated k {},k) (I:A->A)
               (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated k {},k) (I:A->A)`]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN SET_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `e:A->bool`; `g:A->A`]
      QBAR_INERTIA_GROUP_FIXES_SUBFIELD) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REMOVE_THEN "unr" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
    ASM_SIMP_TAC[]]);;

let GALOIS_REP_FINITE_LEVEL_UNRAMIFIED_COFINITE = prove
 (`!(k:A ring) (H:C group) (r:(A->A)->C).
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        galois_rep_finite_level (subfield_generated k {},k) I H r
        ==> ?S. FINITE S /\
                !p. prime p /\ ~(p IN S)
                    ==> galois_rep_unramified_at
                         (subfield_generated k {},k) I H r p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `s:A->bool`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `{q | prime q /\
         &q divides
         number_field_discriminant(subfield_generated (k:A ring) e)}` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `subfield_generated (k:A ring) e`
      NUMBER_FIELD_FINITE_RAMIFIED_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `s:num->bool = t ==> FINITE s ==> FINITE t`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[NUMBER_FIELD_RAMIFIED_DISCRIMINANT];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_FIXED_SUBFIELD THEN
  EXISTS_TAC `e:A->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:A->A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[SUBSET];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_SUBFIELD_DISCRIMINANT THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

let GALOIS_REP_INFLATION_UNRAMIFIED_OUTSIDE = prove
 (`!(k:A ring) (H:C group) S (rs:(A->A)->C) p.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\
        ~(ideal_generated (ring_of_integers(subfield_generated k {}))
                          {ring_of_num k p} IN S) /\
        group_homomorphism
         (galois_group(subfield_generated k {},
                       subfield_generated k
                        (maximal_unramified_outside
                          (subfield_generated k {},k) I S)) I,H) rs
        ==> galois_rep_unramified_at (subfield_generated k {},k) I H
              (\g. rs (\x. if x IN maximal_unramified_outside
                                     (subfield_generated k {},k) I S
                           then g x else x)) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[galois_rep_unramified_at] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `g:A->A`] THEN STRIP_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN maximal_unramified_outside
                  (subfield_generated k {},k) I S
         then (g:A->A) x else x) = I`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:A) IN maximal_unramified_outside
                (subfield_generated k {},k) I S` THEN
    REWRITE_TAC[maximal_unramified_outside; IN_UNIONS; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                   `e:A->bool`; `g:A->A`]
      QBAR_INERTIA_GROUP_FIXES_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC QBAR_INERTIA_GROUP_SUBFIELD_UNRAMIFIED THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `unramified_outside (subfield_generated k {},k) (I:A->A)
          S e` THEN
      REWRITE_TAC[unramified_outside] THEN
      DISCH_THEN(fun th -> MATCH_MP_TAC UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED THEN
                           MATCH_MP_TAC th) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
      SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                       `k:A ring`] GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
        ASM_SIMP_TAC[algebraic_extension; field_extension];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`;
       `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                        {ring_of_num k p}`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism] o
    check (fun th -> can (find_term ((=) `rs:(A->A)->C`)) (concl th))) THEN
  REWRITE_TAC[GALOIS_GROUP]);;

let GALOIS_GROUP_RESTRICTION_UNRAMIFIED_OUTSIDE_CONTINUOUS = prove
 (`!(k:A ring) e S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e SUBSET ring_carrier k
        ==> group_homomorphism
             (galois_group(subfield_generated k e,k) I,
              galois_group(subfield_generated k {},
                           subfield_generated k
                            (maximal_unramified_outside
                              (subfield_generated k {},k) I S)) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated k {},k) I S
                    then f x else x) /\
            continuous_map
             (krull_topology(subfield_generated k e,k) I,
              krull_topology(subfield_generated k {},
                             subfield_generated k
                              (maximal_unramified_outside
                                (subfield_generated k {},k) I S)) I)
             (\f x. if x IN maximal_unramified_outside
                              (subfield_generated k {},k) I S
                    then f x else x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension(subfield_generated k {},k)
                   (I:A->A)` THEN SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(subfield_generated k e,k) I) SUBSET
    group_carrier(galois_group(subfield_generated (k:A ring) {},k) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; SUBSET; IN_ELIM_THM; I_THM] THEN
    X_GEN_TAC `f:A->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_carrier(subfield_generated k e):A->bool`;
                 `{}:A->bool`] SUBFIELD_GENERATED_MINIMAL) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; SING_SUBSET;
               EMPTY_SUBSET] THEN
  ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `S:(A->bool)->bool`]
    MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `S:(A->bool)->bool`]
    GALOIS_MAXIMAL_UNRAMIFIED_OUTSIDE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_PRIME_SUBFIELD] THEN
  REWRITE_TAC[galois_extension] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`;
                 `maximal_unramified_outside
                   (subfield_generated (k:A ring) {},k) I S`]
    GALOIS_GROUP_RESTRICTION_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      galois_group(subfield_generated k {},
                   subfield_generated k
                    (maximal_unramified_outside
                      (subfield_generated k {},k) I S)) I)
     (\f x. if x IN maximal_unramified_outside
                      (subfield_generated k {},k) I S
            then f x else x)` THEN
  REWRITE_TAC[group_homomorphism; GALOIS_GROUP] THEN
  UNDISCH_TAC
   `group_carrier(galois_group(subfield_generated k e,k) I) SUBSET
    group_carrier
     (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
  REWRITE_TAC[GALOIS_GROUP; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[];
    REWRITE_TAC[krull_topology; CONTINUOUS_MAP_POINTWISE_TOPOLOGY;
              TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `group_homomorphism
       (galois_group(subfield_generated (k:A ring) {},k) I,
        galois_group(subfield_generated k {},
                     subfield_generated k
                      (maximal_unramified_outside
                        (subfield_generated k {},k) I S)) I)
       (\f x. if x IN maximal_unramified_outside
                        (subfield_generated k {},k) I S
              then f x else x)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    UNDISCH_TAC
     `group_carrier(galois_group(subfield_generated k e,k) I) SUBSET
      group_carrier(galois_group(subfield_generated (k:A ring) {},k)
                     I)` THEN
    REWRITE_TAC[SUBSET] THEN SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_CASES_TAC
   `(x:A) IN maximal_unramified_outside
              (subfield_generated k {},k) I S` THEN
  ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL
     [`group_carrier(galois_group(subfield_generated k e,k) (I:A->A))`;
      `{x:A}`; `\z:A. (y:A)`] OPEN_IN_POINTWISE_TOPOLOGY_AGREE) THEN
    REWRITE_TAC[FINITE_SING; IN_SING; NOT_IN_EMPTY; FORALL_UNWIND_THM2];
    ASM_CASES_TAC `x:A = y` THEN
    ASM_REWRITE_TAC[SET_RULE `{g:A->A | g IN s} = s`; EMPTY_GSPEC;
                    OPEN_IN_EMPTY] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rator w)) OPEN_IN_TOPSPACE)) THEN
    REWRITE_TAC[TOPSPACE_POINTWISE_TOPOLOGY]] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rator w)) OPEN_IN_TOPSPACE)) THEN
  REWRITE_TAC[TOPSPACE_POINTWISE_TOPOLOGY]]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius elements and characteristic polynomials. The determinant,       *)
(* ring_matrix_trace and ring_matrix_charpoly (Library/matrix_groups.ml) are *)
(* invariant under conjugation by an invertible matrix, so for               *)
(* r: G -> GL_N(a) unramified at a prime p, the characteristic polynomial,   *)
(* trace and determinant of r at a Frobenius element over p depend neither   *)
(* on the place over p nor on the Frobenius element                          *)
(* (GALOIS_REP_FROBENIUS_CHARPOLY).                                          *)
(* The twist g |-> e(g) r(g) of r by a homomorphism e into the units is      *)
(* again a homomorphism into GL_N(a) (GROUP_HOMOMORPHISM_MATRIX_TWIST);      *)
(* scaling a matrix by c multiplies the trace by c and the determinant by    *)
(* c^N (RING_MATRIX_TRACE_DET_SCALAR_MUL), in rank 2 the coefficients of the *)
(* characteristic polynomial are det m, -tr m and 1                          *)
(* (RING_MATRIX_CHARPOLY_COEFF_2), and scaling by c multiplies coefficient i *)
(* by c^(2-i) (RING_MATRIX_CHARPOLY_SCALAR_MUL_2). The twist of an adic      *)
(* representation by a finite-level character is adic                        *)
(* (GALOIS_REP_ADIC_TWIST), so a twist scales the roots of every             *)
(* characteristic polynomial (GALOIS_REP_ADIC_TWIST_CHARPOLY_2).             *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_MATRIX_TWIST = prove
 (`!(G:H group) (a:R ring) (r:H->R^N^N) (e:H->R).
        group_homomorphism(G,general_linear_group a) r /\
        group_homomorphism(G,unit_group a) e
        ==> group_homomorphism(G,general_linear_group a)
              (\g. ring_matrix_mul a (ring_matrix_scalar a (e g)) (r g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_HOMOMORPHISM] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_scalar a ((e:H->R) g):R^N^N IN
            group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^N^N)group`;
                   `ring_matrix_scalar a ((e:H->R) g):R^N^N`;
                   `(r:H->R^N^N) g`] GROUP_MUL) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:H`; `h:H`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix a ((r:H->R^N^N) g) /\ ring_matrix a (r h) /\
    (e:H->R) g IN ring_carrier a /\ e h IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_SCALAR_MUL] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
               RING_MATRIX_MUL] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR; RING_MATRIX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_CENTRAL]);;

let RING_MATRIX_TRACE_DET_SCALAR_MUL = prove
 (`!(a:R ring) c (m:R^N^N).
        c IN ring_carrier a /\ ring_matrix a m
        ==> ring_matrix_trace a (ring_matrix_mul a (ring_matrix_scalar a c) m) =
            ring_mul a c (ring_matrix_trace a m) /\
            ring_matrix_det a (ring_matrix_mul a (ring_matrix_scalar a c) m) =
            ring_mul a (ring_pow a c (dimindex(:N))) (ring_matrix_det a m)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; ring_matrix_trace] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum a (1..dimindex(:N)) (\i. ring_mul a c ((m:R^N^N)$i$i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA];
      MATCH_MP_TAC RING_SUM_LMUL THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR;
                 RING_MATRIX_DET_SCALAR]]);;

let RING_MATRIX_CHARPOLY_COEFF_2 = prove
 (`!(a:R ring) (x:R^2^2).
        ring_matrix a x
        ==> coeff 0 (ring_matrix_charpoly a x) = ring_matrix_det a x /\
            coeff 1 (ring_matrix_charpoly a x) =
            ring_neg a (ring_matrix_trace a x) /\
            coeff 2 (ring_matrix_charpoly a x) = ring_1 a /\
            !d. 2 < d ==> coeff d (ring_matrix_charpoly a x) = ring_0 a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN DISCH_TAC THEN
  REWRITE_TAC[ring_matrix_charpoly; ring_matrix_trace; ring_matrix_det] THEN
  MP_TAC(ISPECL [`a:R ring`; `1..dimindex(:2)`; `\i j. (x:R^2^2)$i$j`]
    RING_CHARPOLY_COEFF_0) THEN
  MP_TAC(ISPECL [`a:R ring`; `1..dimindex(:2)`; `\i j. (x:R^2^2)$i$j`]
    RING_CHARPOLY_COEFF_TRACE) THEN
  MP_TAC(ISPECL [`a:R ring`; `1..dimindex(:2)`; `\i j. (x:R^2^2)$i$j`]
    RING_CHARPOLY_DEG_COEFF) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; NUMSEG_EMPTY; CARD_NUMSEG_1;
               DIMINDEX_2; ARITH] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(RING_RULE
      `!r x:R. x IN ring_carrier r
               ==> ring_mul r (ring_pow r (ring_neg r (ring_1 r)) 2) x =
                   x`) THEN
     REWRITE_TAC[RING_DET];
    MP_TAC(ISPECL [`a:R ring`; `ring_charpoly a (1..2) (\i j. (x:R^2^2)$i$j)`;
                    `2`] POLY_DEG_LE_COEFF_EQ) THEN
     REWRITE_TAC[RING_POLYNOMIAL; RING_CHARPOLY] THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
     ASM_MESON_TAC[ARITH_RULE `2 < d ==> ~(d <= 2)`]]);;

let RING_MATRIX_CHARPOLY_SCALAR_MUL_2 = prove
 (`!(a:R ring) c (m:R^2^2) i.
        c IN ring_carrier a /\ ring_matrix a m
        ==> coeff i (ring_matrix_charpoly a
                      (ring_matrix_mul a (ring_matrix_scalar a c) m)) =
            ring_mul a (ring_pow a c (2 - i))
                       (coeff i (ring_matrix_charpoly a m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix a (ring_matrix_mul a (ring_matrix_scalar a c) (m:R^2^2))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_SCALAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `c:R`; `m:R^2^2`]
    RING_MATRIX_TRACE_DET_SCALAR_MUL) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace a (m:R^2^2) IN ring_carrier a /\
    ring_matrix_det a m IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET]; ALL_TAC] THEN
  SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2 \/ 2 < i` STRIP_ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_COEFF_2] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[RING_POW_1; RING_POW_0; RING_MUL_LID; RING_MUL_RID;
               RING_MUL_RZERO; RING_1; RING_0; RING_MUL_RNEG; RING_POW;
               ARITH_RULE `2 < i ==> 2 - i = 0`]);;

let GALOIS_REP_ADIC_TWIST = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N)
    (e:(B->B)->R).
        galois_rep_adic (k,l) h a j r /\
        group_homomorphism(galois_group(k,l) h,unit_group a) e /\
        galois_rep_finite_level (k,l) h (unit_group a) e
        ==> galois_rep_adic (k,l) h a j
              (\g. ring_matrix_mul a (ring_matrix_scalar a (e g)) (r g))`,
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_TWIST THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  UNDISCH_TAC
   `galois_rep_finite_level (k:A ring,l:B ring) (h:A->B) (unit_group a)
      (e:(B->B)->R)` THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:B->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s1 UNION s2:B->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; IN_UNION] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:(B->B)->R) g = ring_1 a` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B` o check (fun th ->
      can (find_term ((=) `s1:B->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_1] THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_LID] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let GALOIS_REP_ADIC_TWIST_CHARPOLY_2 = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^2^2)
    (e:(B->B)->R).
        galois_rep_adic (k,l) h a j r /\
        group_homomorphism(galois_group(k,l) h,unit_group a) e /\
        galois_rep_finite_level (k,l) h (unit_group a) e
        ==> ?r':(B->B)->R^2^2.
                 galois_rep_adic (k,l) h a j r' /\
                 !g. g IN group_carrier(galois_group(k,l) h)
                     ==> ring_matrix_trace a (r' g) =
                         ring_mul a (e g) (ring_matrix_trace a (r g)) /\
                         ring_matrix_det a (r' g) =
                         ring_mul a (ring_pow a (e g) 2)
                                    (ring_matrix_det a (r g)) /\
                         !i. coeff i (ring_matrix_charpoly a (r' g)) =
                             ring_mul a (ring_pow a (e g) (2 - i))
                               (coeff i (ring_matrix_charpoly a (r g)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\g. ring_matrix_mul a (ring_matrix_scalar a ((e:(B->B)->R) g))
                    ((r:(B->B)->R^2^2) g)` THEN
  ASM_SIMP_TAC[GALOIS_REP_ADIC_TWIST] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(e:(B->B)->R) g IN ring_carrier a /\ ring_matrix a ((r:(B->B)->R^2^2) g)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(galois_group(k:A ring,l:B ring) h,unit_group a)
          (e:(B->B)->R)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B->B` o CONJUNCT1) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN
      ASM_MESON_TAC[galois_rep_adic]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_SCALAR_MUL;
               RING_MATRIX_CHARPOLY_SCALAR_MUL_2;
               DIMINDEX_2]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius's density theorem as a named hypothesis, never an axiom.        *)
(* frobenius_density l, for l over its prime field: for every s in Gal(l/Q)  *)
(* and finite set t of numbers there is a prime p outside t such that, at    *)
(* every prime ideal q of the ring of integers of l over p with finite       *)
(* residue field, some power s^e with e prime to the order of s is conjugate *)
(* to the Frobenius element at q (ANT/decomposition.ml's frobenius_element,  *)
(* chosen even where q is ramified). It has content for number fields Galois *)
(* over Q, and the theorems that need it assume it for the finite Galois     *)
(* subfields of k. It follows from the Chebotarev density theorem. Its form  *)
(* over k (FROBENIUS_DENSITY_GALOIS_GROUP): for finite Galois e, every s in  *)
(* G agrees on e with c f^j c^-1 for a Frobenius element f at a place over a *)
(* prime p outside t, with p unramified in e at every place over it          *)
(* (inverting e modulo the order of the restriction of s;                    *)
(* QBAR_FROBENIUS_LIFT); moreover some s^i agrees on e with c f c^-1         *)
(* (FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ), which puts f in every normal   *)
(* subgroup containing s and the pointwise stabilizer of e. Hence            *)
(* homomorphisms at finite level into an abelian group that agree at         *)
(* Frobenius elements outside a finite set agree everywhere                  *)
(* (GALOIS_CHARACTER_EQ_OF_FROBENIUS), and rank-2 representations at finite  *)
(* level with equal characteristic polynomials at those Frobenius elements   *)
(* have equal characteristic polynomials everywhere                          *)
(* (GALOIS_REP_CHARPOLY_EQ_OF_FROBENIUS, by                                  *)
(* GENERAL_LINEAR_GROUP_CHARPOLY_POW_2), as do adic ones over a local        *)
(* Noetherian ring for a proper ideal, by Krull's intersection theorem on    *)
(* the reductions (GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS).                *)
(* Equal traces and determinants at Frobenius elements suffice               *)
(* (GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS,                                    *)
(* GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS). So a representation at finite *)
(* level whose traces and determinants at Frobenius elements are the images  *)
(* of those of a residual representation along a ring homomorphism has the   *)
(* image characteristic polynomials                                          *)
(* (GALOIS_REP_CHARPOLY_EQ_MAP_OF_FROBENIUS, the Frobenius characteristic    *)
(* polynomial of the residual representation given by its trace and          *)
(* determinant).                                                             *)
(* ------------------------------------------------------------------------- *)

let frobenius_density = new_definition
 `frobenius_density (l:A ring) <=>
        !s t. s IN group_carrier
                    (galois_group(subfield_generated l {},l) I) /\
              FINITE t
              ==> ?p. ~(p IN t) /\ prime p /\
                      !q. prime_ideal (ring_of_integers l) q /\
                          ring_of_int l (&p) IN q /\
                          FINITE(ring_carrier
                                  (quotient_ring (ring_of_integers l) q))
                          ==> ?e c. coprime(e,group_element_order
                                      (galois_group
                                        (subfield_generated l {},l) I)
                                      s) /\
                                    c IN group_carrier
                                     (galois_group
                                       (subfield_generated l {},l) I) /\
                                    group_pow
                                     (galois_group
                                       (subfield_generated l {},l) I)
                                     s e =
                                    group_conjugation
                                     (galois_group
                                       (subfield_generated l {},l) I)
                                     c
                                     (frobenius_element
                                       (subfield_generated l {},l) I
                                       (ring_of_integers l) q)`;;

let FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ = prove
 (`!(k:A ring) e s t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        frobenius_density(subfield_generated k e) /\
        s IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        FINITE t
        ==> ?p v m f c j.
              prime p /\ ~(p IN t) /\ valuation_lies_over k (v,m) p /\
              is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
              c IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
              (!x. x IN e
                   ==> s x =
                       group_conjugation
                        (galois_group(subfield_generated k {},k) I) c
                        (group_pow
                          (galois_group(subfield_generated k {},k) I)
                          f j) x) /\
              (?i. !x. x IN e
                       ==> group_pow
                            (galois_group(subfield_generated k {},k) I)
                            s i x =
                           group_conjugation
                            (galois_group(subfield_generated k {},k) I)
                            c f x) /\
              (!v' m'. valuation_lies_over k (v',m') p
                       ==> group_carrier
                            (inertia_group(subfield_generated k {},
                                           subfield_generated k e) I
                              (ring_of_integers(subfield_generated k e))
                              (m' INTER
                               ring_carrier(ring_of_integers
                                             (subfield_generated k e)))) =
                           {I})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[galois_extension; normal_extension; algebraic_extension;
                  finite_extension; field_extension];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_epimorphism]) THEN
  SUBGOAL_THEN
   `FINITE {q | prime q /\
               &q divides
               number_field_discriminant(subfield_generated (k:A ring) e)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `subfield_generated (k:A ring) e`
      NUMBER_FIELD_FINITE_RAMIFIED_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `s:num->bool = t ==> FINITE s ==> FINITE t`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[NUMBER_FIELD_RAMIFIED_DISCRIMINANT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [frobenius_density]) THEN
  REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED;
              RING_OF_INT_SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(\x. if x IN e then (s:A->A) x else x)`;
    `t UNION {q | prime q /\
                  &q divides
                  number_field_discriminant
                   (subfield_generated (k:A ring) e)}`]) THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN ANTS_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `s:A->A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(&p divides number_field_discriminant(subfield_generated (k:A ring) e))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `e:A->bool`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `m INTER
    ring_carrier(ring_of_integers(subfield_generated (k:A ring) e))`) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      MP_TAC(ISPECL [`subfield_generated (k:A ring) e`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:num` (X_CHOOSE_THEN `c0:A->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `valuation_lies_over (k:A ring) (v,m) p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!v' m'. valuation_lies_over k (v',m') p
            ==> group_carrier
                 (inertia_group(subfield_generated k {},
                                subfield_generated k e) I
                   (ring_of_integers(subfield_generated k e))
                   (m' INTER
                    ring_carrier(ring_of_integers
                                  (subfield_generated (k:A ring) e)))) =
                {I}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QBAR_INERTIA_GROUP_SUBFIELD_DISCRIMINANT THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v':A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`]
    QBAR_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool`) THEN ASM_SIMP_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN e then (f:A->A) x else x) =
    frobenius_element(subfield_generated k {},
                      subfield_generated (k:A ring) e) I
     (ring_of_integers(subfield_generated k e))
     (m INTER ring_carrier(ring_of_integers(subfield_generated k e)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `is_frobenius_at (subfield_generated k {},k) I (v,m) p (f:A->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `p:num`;
                   `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(f:A->A) IN group_carrier
       (decomposition_group (subfield_generated k {},k) I
         (m INTER ring_carrier (ring_of_integers k)))` THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c. c IN
        group_carrier(galois_group(subfield_generated k {},k) I) /\
        (\x. if x IN e then c x else x) = (c0:A->A)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. if x IN e then (s:A->A) x else x) IN
    group_carrier(galois_group(subfield_generated k {},
                               subfield_generated k e) I) /\
    (\x. if x IN e then (f:A->A) x else x) IN
    group_carrier(galois_group(subfield_generated k {},
                               subfield_generated k e) I)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_element_order
       (galois_group(subfield_generated k {},
                     subfield_generated (k:A ring) e) I)
       (\x. if x IN e then (s:A->A) x else x) = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_ELEMENT_ORDER_NONZERO THEN
    ASM_SIMP_TAC[FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPECL [`e0:num`; `1`;
   `group_element_order
     (galois_group(subfield_generated k {},
                   subfield_generated (k:A ring) e) I)
     (\x. if x IN e then (s:A->A) x else x)`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `c:A->A`; `j:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frobenius_element(subfield_generated k {},
                      subfield_generated (k:A ring) e) I
     (ring_of_integers(subfield_generated k e))
     (m INTER ring_carrier(ring_of_integers(subfield_generated k e))) IN
    group_carrier(galois_group(subfield_generated k {},
                               subfield_generated k e) I)`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun th ->
    MP_TAC(CONV_RULE (DEPTH_CONV BETA_CONV) (ISPECL
     [`galois_group(subfield_generated (k:A ring) {},k) I`;
      `galois_group(subfield_generated (k:A ring) {},
                    subfield_generated k e) I`;
      `\f x. if x IN e then (f:A->A) x else x`] th)))
   [GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_INV; GROUP_HOMOMORPHISM_POW] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    EXISTS_TAC `e0:num` THEN
    SUBGOAL_THEN
     `(\x. if x IN e
           then group_pow
                 (galois_group(subfield_generated k {},k) I)
                 (s:A->A) e0 x
           else x) =
      (\x. if x IN e
           then group_conjugation
                 (galois_group(subfield_generated k {},k) I) c f x
           else x)`
    MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]] THEN
    REWRITE_TAC[group_conjugation] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
    REWRITE_TAC[GSYM group_conjugation] THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(\x. if x IN e
         then group_conjugation
               (galois_group(subfield_generated k {},k) I) c
               (group_pow (galois_group(subfield_generated k {},k) I)
                 f j) x
         else x) =
    (\x. if x IN e then (s:A->A) x else x)`
  MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]] THEN
  REWRITE_TAC[group_conjugation] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW] THEN
  REWRITE_TAC[GSYM group_conjugation] THEN
  MP_TAC(ISPECL
   [`galois_group(subfield_generated (k:A ring) {},
                  subfield_generated k e) I`;
    `galois_group(subfield_generated (k:A ring) {},
                  subfield_generated k e) I`;
    `group_conjugation
      (galois_group(subfield_generated (k:A ring) {},
                    subfield_generated k e) I) c0`]
   GROUP_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_CONJUGATION] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "group_pow"
     with Failure _ -> false))) THEN
  ASM_SIMP_TAC[GROUP_POW_POW] THEN
  TRANS_TAC EQ_TRANS
   `group_pow (galois_group(subfield_generated k {},
                            subfield_generated (k:A ring) e) I)
              (\x. if x IN e then (s:A->A) x else x) 1` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_POW_EQ]; ASM_SIMP_TAC[GROUP_POW_1]]);;

let FROBENIUS_DENSITY_GALOIS_GROUP = prove
 (`!(k:A ring) e s t.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        e IN finite_galois_subfields(subfield_generated k {},k) I /\
        frobenius_density(subfield_generated k e) /\
        s IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        FINITE t
        ==> ?p v m f c j.
              prime p /\ ~(p IN t) /\ valuation_lies_over k (v,m) p /\
              is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
              c IN group_carrier
                    (galois_group(subfield_generated k {},k) I) /\
              (!x. x IN e
                   ==> s x =
                       group_conjugation
                        (galois_group(subfield_generated k {},k) I) c
                        (group_pow
                          (galois_group(subfield_generated k {},k) I)
                          f j) x) /\
              (!v' m'. valuation_lies_over k (v',m') p
                       ==> group_carrier
                            (inertia_group(subfield_generated k {},
                                           subfield_generated k e) I
                              (ring_of_integers(subfield_generated k e))
                              (m' INTER
                               ring_carrier(ring_of_integers
                                             (subfield_generated k e)))) =
                           {I})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let GALOIS_REP_CHARPOLY_EQ_OF_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r1 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r2 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r1 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `galois_rep_finite_level (subfield_generated k {},k) I
      (general_linear_group a) (r2:(A->A)->R^2^2)` THEN
  UNDISCH_TAC
   `galois_rep_finite_level (subfield_generated k {},k) I
      (general_linear_group a) (r1:(A->A)->R^2^2)` THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `s1 UNION s2:A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `g:A->A`; `S:num->bool`]
    FROBENIUS_DENSITY_GALOIS_GROUP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))))) THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                      (f:A->A)` THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:(A->A)->R^2^2.
      group_homomorphism (G,general_linear_group a) r /\
      (!f. f IN group_carrier G /\ (!x. x IN e ==> f x = x)
           ==> r f = group_id(general_linear_group a))
      ==> ring_matrix_charpoly a (r g) =
          ring_matrix_charpoly a
           (group_pow (general_linear_group a) (r f) j)`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> MP_TAC(SPEC `r1:(A->A)->R^2^2` th) THEN
                         MP_TAC(SPEC `r2:(A->A)->R^2^2` th)) THEN
    REPEAT(ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A->A` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC]) THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_CHARPOLY_POW_2 THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `group_homomorphism (G,general_linear_group a)
                     (r1:(A->A)->R^2^2)` THEN
      REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
      UNDISCH_TAC `group_homomorphism (G,general_linear_group a)
                     (r2:(A->A)->R^2^2)` THEN
      REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
      ASM_REWRITE_TAC[]]] THEN
  X_GEN_TAC `r:(A->A)->R^2^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `general_linear_group(a:R ring):(R^2^2)group`; `r:(A->A)->R^2^2`;
    `e:A->bool`; `g:A->A`;
    `group_conjugation G c (group_pow G (f:A->A) j)`]
   GALOIS_REP_FIXED_SET_AGREE) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]) THEN
  REWRITE_TAC[group_conjugation] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
    MATCH_MP GROUP_HOMOMORPHISM_INV th; MATCH_MP GROUP_HOMOMORPHISM_POW th;
    GROUP_MUL; GROUP_INV; GROUP_POW]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  MATCH_MP_TAC RING_MATRIX_CHARPOLY_CONJUGATE THEN
  SUBGOAL_THEN
   `(r:(A->A)->R^2^2) c IN group_carrier(general_linear_group a) /\
    r f IN group_carrier(general_linear_group a)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,general_linear_group a)
                   (r:(A->A)->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^2^2)group`;
                 `(r:(A->A)->R^2^2) f`; `j:num`] GROUP_POW) THEN
  UNDISCH_TAC
   `(r:(A->A)->R^2^2) c IN group_carrier(general_linear_group a)` THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[]);;

let GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `galois_rep_adic (subfield_generated k {},k) I a j
      (r2:(A->A)->R^2^2)` THEN
  UNDISCH_TAC
   `galois_rep_adic (subfield_generated k {},k) I a j
      (r1:(A->A)->R^2^2)` THEN
  REWRITE_TAC[galois_rep_adic] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix a ((r1:(A->A)->R^2^2) g) /\
            ring_matrix a ((r2:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> can (term_match [] `group_homomorphism (G,G') (f:B->C)`)
                           (concl th)))) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n g. g IN group_carrier G
          ==> ring_coset a (ideal_pow a j n) o
              ring_matrix_charpoly a ((r1:(A->A)->R^2^2) g) =
              ring_coset a (ideal_pow a j n) o
              ring_matrix_charpoly a ((r2:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`a:R ring`; `ideal_pow a (j:R->bool) n`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `quotient_ring a (ideal_pow a (j:R->bool) n)`;
      `\g. ring_matrix_map (ring_coset a (ideal_pow a j n))
                           ((r1:(A->A)->R^2^2) g)`;
      `\g. ring_matrix_map (ring_coset a (ideal_pow a j n))
                           ((r2:(A->A)->R^2^2) g)`;
      `S:num->bool`] GALOIS_REP_CHARPOLY_EQ_OF_FROBENIUS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
        EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
        EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `galois_rep_adic_continuous
          (subfield_generated k {},k) I a j (r1:(A->A)->R^2^2)` THEN
        REWRITE_TAC[galois_rep_adic_continuous] THEN SIMP_TAC[];
        UNDISCH_TAC `galois_rep_adic_continuous
          (subfield_generated k {},k) I a j (r2:(A->A)->R^2^2)` THEN
        REWRITE_TAC[galois_rep_adic_continuous] THEN SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `(f:A->A) IN group_carrier G` ASSUME_TAC THENL
         [UNDISCH_TAC
           `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                            (f:A->A)` THEN
          EXPAND_TAC "G" THEN
          REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
          SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_MAP] THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_TAC THEN X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN
      ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_MAP]];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `mo:1->num` THEN
  SUBGOAL_THEN
   `ring_matrix_charpoly a ((r1:(A->A)->R^2^2) g) mo IN ring_carrier a /\
    ring_matrix_charpoly a ((r2:(A->A)->R^2^2) g) mo IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_matrix_charpoly] THEN
    MP_TAC(ISPECL [`a:R ring`; `1..dimindex(:2)`;
                   `\i j. ((r1:(A->A)->R^2^2) g)$i$j`] RING_CHARPOLY) THEN
    MP_TAC(ISPECL [`a:R ring`; `1..dimindex(:2)`;
                   `\i j. ((r2:(A->A)->R^2^2) g)$i$j`] RING_CHARPOLY) THEN
    REWRITE_TAC[IN_POLY_RING_CARRIER; ring_polynomial; ring_powerseries] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`;
                 `ring_matrix_charpoly a ((r1:(A->A)->R^2^2) g) mo`;
                 `ring_matrix_charpoly a ((r2:(A->A)->R^2^2) g) mo`]
    RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC I [GSYM IN_SING; NOT_IN_EMPTY] THEN
                       REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `g:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `mo:1->num`) THEN
  ASM_SIMP_TAC[o_THM; RING_COSET_EQ; RING_IDEAL_IDEAL_POW]);;

let GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r1 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r2 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r1 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
                ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g) /\
                    ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g) /\
                    ring_matrix_det a (r1 g) = ring_matrix_det a (r2 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix a ((r1:(A->A)->R^2^2) g) /\
            ring_matrix a ((r2:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> can (term_match [] `group_homomorphism (G,G') (f:B->C)`)
                           (concl th)))) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_charpoly a ((r1:(A->A)->R^2^2) g) =
            ring_matrix_charpoly a ((r2:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_CHARPOLY_EQ_OF_FROBENIUS THEN
    EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                        (f:A->A)` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_EQ_2] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:R ring`; `(r1:(A->A)->R^2^2) g`;
                 `(r2:(A->A)->R^2^2) g`] RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_ADIC_TRACE_DET_EQ_OF_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_trace a (r1 f) = ring_matrix_trace a (r2 f) /\
                ring_matrix_det a (r1 f) = ring_matrix_det a (r2 f))
        ==> !g. g IN group_carrier
                      (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_charpoly a (r1 g) =
                    ring_matrix_charpoly a (r2 g) /\
                    ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g) /\
                    ring_matrix_det a (r1 g) = ring_matrix_det a (r2 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group a) (r1:(A->A)->R^2^2) /\
    group_homomorphism
     (galois_group(subfield_generated k {},k) I,
      general_linear_group a) (r2:(A->A)->R^2^2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix a ((r1:(A->A)->R^2^2) g) /\
            ring_matrix a ((r2:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> can (term_match [] `group_homomorphism (G,G') (f:B->C)`)
                           (concl th)))) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix_charpoly a ((r1:(A->A)->R^2^2) g) =
            ring_matrix_charpoly a ((r2:(A->A)->R^2^2) g)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS THEN
    MAP_EVERY EXISTS_TAC [`j:R->bool`; `S:num->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN
      group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                        (f:A->A)` THEN
      REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_EQ_2] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A->A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`a:R ring`; `(r1:(A->A)->R^2^2) g`;
                 `(r2:(A->A)->R^2^2) g`] RING_MATRIX_CHARPOLY_EQ_2) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Base change, the residual representation and equivalence. The base change *)
(* of r: G -> GL_N(a) along a ring homomorphism f: a -> b is \g.             *)
(* ring_matrix_map f (r g). If f(j) is in j' it is adic for j' when r is     *)
(* adic for j (GALOIS_REP_ADIC_BASE_CHANGE: reductions mod j^n go to         *)
(* reductions mod j'^n, RING_MATRIX_MAP_RING_COSET_HOMOMORPHISM with         *)
(* IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET), the residual representation, the     *)
(* base change along ring_coset a j to the residue field, is residual for j  *)
(* maximal (GALOIS_REP_ADIC_RESIDUAL), residual representations base change  *)
(* along field homomorphisms (RESIDUAL_GALOIS_REP_BASE_CHANGE), and the      *)
(* residual representation of a base change is the base change of the        *)
(* residual representation along the induced map of residue rings,           *)
(* ring_quotient_lift (GALOIS_REP_RESIDUAL_BASE_CHANGE, here an equality).   *)
(* Base change keeps unramified (GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE);      *)
(* trace, determinant and characteristic polynomial of a base change are the *)
(* images (RING_MATRIX_TRACE_MAP, Library's RING_MATRIX_DET_MAP,             *)
(* RING_MATRIX_CHARPOLY_MAP). galois_rep_equiv (k,l) h a r1 r2 says that one *)
(* c in GL_N(a) conjugates r1 to r2 on G; for homomorphisms that is the      *)
(* intertwining form c r1(g) = r2(g) c (GALOIS_REP_EQUIV_INTERTWINING). It   *)
(* is an equivalence relation (GALOIS_REP_EQUIV_REFL, GALOIS_REP_EQUIV_SYM,  *)
(* GALOIS_REP_EQUIV_TRANS, by GROUP_RULE in GL_N(a)), keeps characteristic   *)
(* polynomials, traces and determinants (GALOIS_REP_EQUIV_CHARPOLY) and      *)
(* unramified (GALOIS_REP_UNRAMIFIED_AT_EQUIV), and is kept by base change   *)
(* (GALOIS_REP_EQUIV_BASE_CHANGE).                                           *)
(* Base change along f and then f' is equivalent to base change along f' o f *)
(* (GALOIS_REP_EQUIV_BASE_CHANGE_COMPOSE, the base-change composites); an    *)
(* element whose residual image is not 1 keeps a residual image other than 1 *)
(* after base change into any ring with a proper ideal j', since units go to *)
(* units (GALOIS_REP_RESIDUAL_BASE_CHANGE_NE_1); and for an adic             *)
(* representation and each n some finite set s has r(g) going to 1 under     *)
(* every ring homomorphism killing j^n, for every g fixing s                 *)
(* (GALOIS_REP_ADIC_LEVEL_BASE_CHANGE).                                      *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_RING_COSET_HOMOMORPHISM = prove
 (`!(a:A ring) (b:B ring) (f:A->B) j j' (x:A^N^M) y.
        ring_homomorphism(a,b) f /\ ring_ideal a j /\ ring_ideal b j' /\
        IMAGE f j SUBSET j' /\ ring_matrix a x /\ ring_matrix a y /\
        ring_matrix_map (ring_coset a j) x = ring_matrix_map (ring_coset a j) y
        ==> ring_matrix_map (ring_coset b j') (ring_matrix_map f x) =
            ring_matrix_map (ring_coset b j') (ring_matrix_map f y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_RING_COSET_EQ] THEN
  SUBGOAL_THEN `ring_matrix b (ring_matrix_map (f:A->B) (x:A^N^M)) /\
                ring_matrix b (ring_matrix_map f (y:A^N^M))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_RING_COSET_EQ; RING_MATRIX_MAP_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_ADIC_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^N^N).
        galois_rep_adic (k,l) h a j r /\ ring_homomorphism(a,b) f /\
        ring_ideal a j /\ ring_ideal b j' /\ IMAGE f j SUBSET j'
        ==> galois_rep_adic (k,l) h b j' (\g. ring_matrix_map f (r g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous;
              galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s:B->bool` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  EXISTS_TAC `s:B->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix (a:R ring) ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B->B`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `quotient_ring (a:R ring) (ideal_pow a j n)`;
                 `ring_coset (a:R ring) (ideal_pow a j n)`]
                RING_MATRIX_MAP_1) THEN
  MP_TAC(ISPECL [`b:S ring`; `quotient_ring (b:S ring) (ideal_pow b j' n)`;
                 `ring_coset (b:S ring) (ideal_pow b j' n)`]
                RING_MATRIX_MAP_1) THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`] RING_MATRIX_MAP_1) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_COSET_HOMOMORPHISM THEN
  MAP_EVERY EXISTS_TAC [`a:R ring`; `ideal_pow (a:R ring) j n`] THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET;
               RING_MATRIX_1]);;

let GALOIS_REP_ADIC_RESIDUAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N).
        galois_rep_adic (k,l) h a j r /\ maximal_ideal a j
        ==> residual_galois_rep (k,l) h (quotient_ring a j)
              (\g. ring_matrix_map (ring_coset a j) (r g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_adic; residual_galois_rep;
              galois_rep_adic_continuous] THEN
  STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN ASM_SIMP_TAC[IDEAL_POW_1]]);;

let RESIDUAL_GALOIS_REP_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N).
        residual_galois_rep (k,l) h a r /\ field b /\ ring_homomorphism(a,b) f
        ==> residual_galois_rep (k,l) h b (\g. ring_matrix_map f (r g))`,
  REWRITE_TAC[residual_galois_rep] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_FINITE_LEVEL_COMPOSE THEN
    EXISTS_TAC `general_linear_group(a:R ring):(R^N^N)group` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]]);;

let GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N) q.
        ring_homomorphism(a,b) f /\
        galois_rep_unramified_at (k,l) h (general_linear_group a) r q
        ==> galois_rep_unramified_at (k,l) h (general_linear_group b)
              (\g. ring_matrix_map f (r g)) q`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_REP_UNRAMIFIED_AT_COMPOSE THEN
  EXISTS_TAC `general_linear_group(a:R ring):(R^N^N)group` THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]);;

let galois_rep_equiv = new_definition
 `galois_rep_equiv (k:A ring,l:B ring) (h:A->B) (a:R ring)
                   (r1:(B->B)->R^N^N) r2 <=>
        ?c. c IN group_carrier(general_linear_group a) /\
            !g. g IN group_carrier(galois_group(k,l) h)
                ==> r2 g = ring_matrix_mul a c
                            (ring_matrix_mul a (r1 g) (ring_matrix_inv a c))`;;

let GALOIS_REP_EQUIV_INTERTWINING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2
        ==> (galois_rep_equiv (k,l) h a r1 r2 <=>
             ?c. c IN group_carrier(general_linear_group a) /\
                 !g. g IN group_carrier(galois_group(k,l) h)
                     ==> ring_matrix_mul a c (r1 g) =
                         ring_matrix_mul a (r2 g) c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism])) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[galois_rep_equiv; GSYM GENERAL_LINEAR_GROUP] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
  DISCH_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> ((p ==> q) <=> (p ==> r))`) THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G:(R^N^N)group c x y.
        c IN group_carrier G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> (y = group_mul G c (group_mul G x (group_inv G c)) <=>
             group_mul G c x = group_mul G y c)`) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_EQUIV_REFL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N).
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r
        ==> galois_rep_equiv (k,l) h a r r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  REWRITE_TAC[galois_rep_equiv; GSYM GENERAL_LINEAR_GROUP] THEN
  EXISTS_TAC `group_id(general_linear_group(a:R ring)):R^N^N` THEN
  ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_INV_ID]);;

let GALOIS_REP_EQUIV_SYM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2
        ==> galois_rep_equiv (k,l) h a r2 r1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_equiv; GSYM GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
   (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  EXISTS_TAC `group_inv(general_linear_group(a:R ring)) (c:R^N^N)` THEN
  ASM_SIMP_TAC[GROUP_INV] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G:(R^N^N)group c x.
        c IN group_carrier G /\ x IN group_carrier G
        ==> x = group_mul G (group_inv G c)
                 (group_mul G (group_mul G c (group_mul G x (group_inv G c)))
                   (group_inv G (group_inv G c)))`) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_EQUIV_TRANS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2 r3.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\ galois_rep_equiv (k,l) h a r2 r3
        ==> galois_rep_equiv (k,l) h a r1 r3`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_equiv; GSYM GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC)
                    (X_CHOOSE_THEN `d:R^N^N` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  EXISTS_TAC `group_mul (general_linear_group(a:R ring)) d (c:R^N^N)` THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G:(R^N^N)group c d x.
        c IN group_carrier G /\ d IN group_carrier G /\ x IN group_carrier G
        ==> group_mul G d
             (group_mul G (group_mul G c (group_mul G x (group_inv G c)))
               (group_inv G d)) =
            group_mul G (group_mul G d c)
             (group_mul G x (group_inv G (group_mul G d c)))`) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_EQUIV_CHARPOLY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2 g.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_charpoly a (r2 g) = ring_matrix_charpoly a (r1 g) /\
            ring_matrix_trace a (r2 g) = ring_matrix_trace a (r1 g) /\
            ring_matrix_det a (r2 g) = ring_matrix_det a (r1 g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC)
                    ASSUME_TAC)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[RING_MATRIX_CHARPOLY_CONJUGATE; RING_MATRIX_TRACE_CONJUGATE;
               RING_MATRIX_DET_CONJUGATE]);;

let GALOIS_REP_UNRAMIFIED_AT_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2 q.
        galois_rep_equiv (k,l) h a r1 r2 /\
        galois_rep_unramified_at (k,l) h (general_linear_group a) r1 q
        ==> galois_rep_unramified_at (k,l) h (general_linear_group a) r2 q`,
  REWRITE_TAC[galois_rep_equiv; galois_rep_unramified_at] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC)
                             ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `g:B->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k:A ring,l) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:B->B) IN group_carrier
        (inertia_group(k,l) (h:A->B) (subring_generated l v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`]
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`; `g:B->B`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RINV; GROUP_INV]);;

let GALOIS_REP_EQUIV_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r1:(B->B)->R^N^N) r2.
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2
        ==> galois_rep_equiv (k,l) h b (\g. ring_matrix_map f (r1 g))
                                       (\g. ring_matrix_map f (r2 g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
   (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `b:S ring`; `f:R->S`]
    GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_map (f:R->S) (c:R^N^N)` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM GENERAL_LINEAR_GROUP] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]);;

let GALOIS_REP_EQUIV_BASE_CHANGE_COMPOSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (c:T ring)
    (f:R->S) (f':S->T) (r:(B->B)->R^N^N).
        ring_homomorphism(a,b) f /\ ring_homomorphism(b,c) f' /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r
        ==> galois_rep_equiv (k,l) h c
              (\g. ring_matrix_map f' (ring_matrix_map f (r g)))
              (\g. ring_matrix_map (f' o f) (r g))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\g. ring_matrix_map (f':S->T)
           (ring_matrix_map (f:R->S) ((r:(B->B)->R^N^N) g))) =
    (\g. ring_matrix_map (f' o f) (r g))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN
    SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_REFL THEN
  MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
  EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `b:S ring` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Irreducibility. galois_rep_irreducible and                                *)
(* galois_rep_absolutely_irreducible are Library/representations.ml's        *)
(* irreducible_group_module and absolutely_irreducible_group_module of the   *)
(* matrix action on free_module a {i | i < N}; the latter is the span form.  *)
(* Coordinates of sums and of the matrix action                              *)
(* (FREE_MODULE_GROUP_SUM_COMPONENT, MATRIX_ACTION_COMPONENT) give the       *)
(* matrix form: absolutely irreducible iff every matrix is a combination of  *)
(* the r(g) (ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION), so absolute              *)
(* irreducibility survives base change along any ring homomorphism           *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE: expand a matrix over b in *)
(* elementary matrices, RING_SUM_DOUBLE_DELTA and RING_SUM_MUL_DOUBLE_SUM).  *)
(* The character of the matrix action is the trace                           *)
(* (GROUP_CHARACTER_MATRIX_ACTION, by FREE_MODULE_TRACE), and an isomorphism *)
(* of matrix actions is conjugation by an invertible matrix                  *)
(* (GROUP_MODULE_ISOMORPHISM_MATRIX_ACTION), so the Library's                *)
(* CARAYOL_THEOREM gives equivalence from equal traces when the residual     *)
(* representation is absolutely irreducible                                  *)
(* (GALOIS_REP_EQUIV_OF_RESIDUAL_ABSOLUTELY_IRREDUCIBLE) and, over a field,  *)
(* from equal traces or characteristic polynomials                           *)
(* (GALOIS_REP_EQUIV_OF_ABSOLUTELY_IRREDUCIBLE, _CHARPOLY);                  *)
(* ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_CHARACTER gives absolute              *)
(* irreducibility from equal traces or characteristic polynomials            *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE, _OF_CHARPOLY) and so under   *)
(* equivalence (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_EQUIV); and absolutely     *)
(* irreducible is irreducible                                                *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE). If r is absolutely   *)
(* irreducible and tr(w r(g)) = 0 for all g then w = 0                       *)
(* (GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_TRACE_FORM, any group and rank: tr(w   *)
(* E_ji) = w_ij on the elementary matrices of the span). Hence a rank-2      *)
(* representation over a field whose values on a normal subgroup N with      *)
(* abelian quotient are unipotent is not absolutely irreducible              *)
(* (GROUP_REP_UNIPOTENT_NORMAL_NOT_ABSOLUTELY_IRREDUCIBLE: if some u = r(n0) *)
(* is not 1, w = u - 1 has tr(w r(g)) = 0, by UNIPOTENT_CONJUGATE_TRACE_2 at *)
(* g^-1 n0 g; if r(N) = 1 the image is abelian and w = r(g) E_12 - E_12      *)
(* r(g), then w = E_12, give the contradiction), and so is one whose         *)
(* Frobenius elements in such an N open in G are unipotent, under            *)
(* frobenius_density                                                         *)
(* (GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS, the        *)
(* shrinking lemma SL of the audit of the e = 1 users;                       *)
(* FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ puts the Frobenius elements in    *)
(* N). With frobenius_density, equal characteristic polynomials at Frobenius *)
(* elements outside a finite set give equivalence for rank-2 representations *)
(* at finite level over a field, one of them absolutely irreducible          *)
(* (GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS), and for adic ones over a local  *)
(* Noetherian ring whose first residual representation is absolutely         *)
(* irreducible (GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS, without its     *)
(* completeness and finiteness hypotheses).                                  *)
(* ------------------------------------------------------------------------- *)

(* An alias of FREE_MODULE_GROUP_SUM_APPLY of Library/modules.ml (an         *)
(* alpha-equivalent statement).                                              *)

let FREE_MODULE_GROUP_SUM_COMPONENT = FREE_MODULE_GROUP_SUM_APPLY;;

let MATRIX_ACTION_COMPONENT = prove
 (`!(a:A ring) (r:H->A^N^N) g v i.
        i < dimindex(:N)
        ==> matrix_action a r g v i =
            ring_sum a (1..dimindex(:N))
             (\l. ring_mul a ((r g)$(i + 1)$l) (v(l - 1)))`,
  SIMP_TAC[matrix_action; unshift_vector; RESTRICTION; IN_ELIM_THM] THEN
  SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; ARITH_RULE `1 <= i + 1`;
           ARITH_RULE `i < n ==> i + 1 <= n`] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  SIMP_TAC[IN_NUMSEG; SHIFT_VECTOR_COMPONENT]);;

let GROUP_CHARACTER_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N) g.
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism (G,general_linear_group a) r /\
        g IN group_carrier G
        ==> group_character a G (free_module a {i | i < dimindex(:N)})
              (matrix_action a r) g =
            ring_matrix_trace a (r g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[group_character] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
  REWRITE_TAC[group_module] THEN
  DISCH_THEN(MP_TAC o SPEC `g:H` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[FREE_MODULE_TRACE; FINITE_NUMSEG_LT] THEN
  SUBGOAL_THEN `ring_matrix (a:A ring) ((r:H->A^N^N) g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  REWRITE_TAC[ring_matrix_trace] THEN
  SUBGOAL_THEN
   `1..dimindex(:N) = IMAGE (\i. i + 1) {i | i < dimindex(:N)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_NUMSEG; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SIMP_TAC[RING_SUM_IMAGE; EQ_ADD_RCANCEL; o_DEF] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[matrix_action; unshift_vector; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `shift_vector(free_module_basis (a:A ring) {i | i < dimindex(:N)} i):A^N =
    ring_vector_basis a (i + 1)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; SHIFT_VECTOR_COMPONENT; ring_vector_basis; LAMBDA_BETA;
             free_module_basis; RESTRICTION; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= j /\ j <= n ==> j - 1 < n`] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; ARITH_RULE `1 <= i + 1`;
               ARITH_RULE `i < n ==> i + 1 <= n`]);;

let GROUP_MODULE_ISOMORPHISM_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) (r1:H->A^N^N) r2 f.
        group_homomorphism (G,general_linear_group a) r1 /\
        group_homomorphism (G,general_linear_group a) r2 /\
        group_module_homomorphism a G
         (free_module a {i | i < dimindex(:N)},
          free_module a {i | i < dimindex(:N)})
         (matrix_action a r1,matrix_action a r2) f /\
        module_isomorphism a
         (free_module a {i | i < dimindex(:N)},
          free_module a {i | i < dimindex(:N)}) f
        ==> ?c. c IN group_carrier(general_linear_group a) /\
                !g. g IN group_carrier G
                    ==> ring_matrix_mul a c (r1 g) =
                        ring_matrix_mul a (r2 g) c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[group_module_homomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eqv")) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_ISOMORPHISM_FREE_MODULE_MATRIX) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A^N^N` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f")) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix a (c:A^N^N) /\ ring_matrix a ((r1:H->A^N^N) g) /\
    ring_matrix a ((r2:H->A^N^N) g)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
  EXISTS_TAC `a:A ring` THEN ASM_SIMP_TAC[RING_MATRIX_MUL] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_VECTOR_RING_VECTOR_BASIS] THEN
  ABBREV_TAC `v = unshift_vector(ring_vector_basis (a:A ring) j:A^N)` THEN
  SUBGOAL_THEN
   `v IN group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)})) /\
    shift_vector v:A^N = ring_vector_basis a j`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN
    SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS;
             SHIFT_VECTOR_UNSHIFT_VECTOR];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION o
    check (fun th -> concl th = `group_homomorphism
      (G:H group,general_linear_group (a:A ring)) (r1:H->A^N^N)`)) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(MP_TAC o SPECL [`g:H`; `v:num->A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REMOVE_THEN "eqv" (MP_TAC o SPECL [`g:H`; `v:num->A`]) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `(f:(num->A)->num->A) v = unshift_vector(ring_matrix_vector_mul a (c:A^N^N)
                                (shift_vector v:A^N))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^N`) THEN
  REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR]);;

let ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N).
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism (G,general_linear_group a) r
        ==> (absolutely_irreducible_group_module a G
              (free_module a {i | i < dimindex(:N)}) (matrix_action a r) <=>
             !m:A^N^N.
                 ring_matrix a m
                 ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                           (!g. g IN s ==> c g IN ring_carrier a) /\
                           !i j. 1 <= i /\ i <= dimindex(:N) /\
                                 1 <= j /\ j <= dimindex(:N)
                                 ==> m$i$j =
                                     ring_sum a s
                                      (\g. ring_mul a (c g) ((r g)$i$j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[absolutely_irreducible_group_module] THEN
  ASM_SIMP_TAC[GROUP_MODULE_MATRIX_ACTION] THEN
  SUBGOAL_THEN
   `~trivial_group(FST(free_module (a:A ring) {i | i < dimindex(:N)}))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[trivial_group; FREE_MODULE_OPERATIONS] THEN
    DISCH_THEN(MP_TAC o SPEC
     `free_module_basis (a:A ring) {i | i < dimindex(:N)} 0` o
     MATCH_MP (SET_RULE
      `(s:(num->A)->bool) = {z} ==> !x. x IN s ==> x = z`)) THEN
    SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM; LT_NZ;
             DIMINDEX_NONZERO] THEN
    DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
    ASM_SIMP_TAC[free_module_basis; RESTRICTION; IN_ELIM_THM; LT_NZ;
                 DIMINDEX_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g x. g IN group_carrier G /\
           x IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
           ==> matrix_action (a:A ring) (r:H->A^N^N) g x IN
               group_carrier(FST(free_module a {i | i < dimindex(:N)}))) /\
    (!c x. c IN ring_carrier a /\
           x IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))
           ==> SND(free_module a {i | i < dimindex(:N)}) c x IN
               group_carrier(FST(free_module a {i | i < dimindex(:N)})))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP
        GROUP_MODULE_ACTION o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
      REWRITE_TAC[];
      MP_TAC(ISPECL [`a:A ring`;
                     `FST(free_module (a:A ring) {i:num | i < dimindex(:N)})`;
                     `SND(free_module (a:A ring) {i:num | i < dimindex(:N)})`]
        MODULE_SMUL) THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s c x i.
      FINITE s /\ s SUBSET group_carrier G /\
      (!g. g IN s ==> c g IN ring_carrier a) /\
      x IN group_carrier(FST(free_module a {i | i < dimindex(:N)})) /\
      i < dimindex(:N)
      ==> group_sum (FST(free_module a {i | i < dimindex(:N)})) s
            (\g. SND(free_module a {i | i < dimindex(:N)}) (c g)
                  (matrix_action a r g x)) i =
          ring_sum (a:A ring) s
           (\g. ring_mul a (c g) (matrix_action a (r:H->A^N^N) g x i))`
  (LABEL_TAC "coord") THENL
   [REPEAT STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) FREE_MODULE_GROUP_SUM_COMPONENT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[FREE_MODULE_OPERATIONS; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN X_GEN_TAC `m:A^N^N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `unshift_vector o ring_matrix_vector_mul a (m:A^N^N) o shift_vector`) THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_MATRIX_SHIFT] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:H->bool` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:H->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `unshift_vector(ring_vector_basis (a:A ring) j:A^N)`) THEN
    SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE; RING_VECTOR_RING_VECTOR_BASIS] THEN
    DISCH_THEN(MP_TAC o C AP_THM `i - 1`) THEN
    SUBGOAL_THEN `i - 1 < dimindex(:N)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[UNSHIFT_VECTOR_IN_FREE_MODULE;
                 RING_VECTOR_RING_VECTOR_BASIS] THEN
    REWRITE_TAC[o_THM; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    ASM_SIMP_TAC[unshift_vector; RESTRICTION; IN_ELIM_THM; SUB_ADD;
                 matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS;
                 GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_BASIS THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX; SUBSET];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `f:(num->A)->num->A` THEN DISCH_TAC THEN
  ABBREV_TAC
   `fv = (shift_vector:(num->A)->A^N) o (f:(num->A)->num->A) o
        (unshift_vector:A^N->num->A)` THEN
  SUBGOAL_THEN
   `module_homomorphism (a:A ring)
     (ring_vector_module a:(A^N)group#(A->A^N->A^N),ring_vector_module a)
     (fv:A^N->A^N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "fv" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (a:A ring) {i | i < dimindex(:N)}` THEN
    REWRITE_TAC[MODULE_HOMOMORPHISM_SHIFT_VECTOR] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `free_module (a:A ring) {i | i < dimindex(:N)}` THEN
    ASM_REWRITE_TAC[MODULE_HOMOMORPHISM_UNSHIFT_VECTOR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_of (a:A ring) (fv:A^N->A^N)`) THEN
  ASM_SIMP_TAC[RING_MATRIX_RING_MATRIX_OF] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:H->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:H->A` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))
        ==> unshift_vector(shift_vector y:A^N) = y /\
            (f:(num->A)->num->A) y IN
            group_carrier(FST(free_module a {i | i < dimindex(:N)}))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE THEN
      EXISTS_TAC `a:A ring` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(num->A)->num->A) x =
    unshift_vector(ring_matrix_vector_mul a (ring_matrix_of a (fv:A^N->A^N))
                    (shift_vector x))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_MATRIX_OF;
                 SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE] THEN
    EXPAND_TAC "fv" THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `m = ring_matrix_of (a:A ring) (fv:A^N->A^N)` THEN
  SUBGOAL_THEN `!i j. 1 <= i /\ i <= dimindex(:N) /\
                      1 <= j /\ j <= dimindex(:N)
                      ==> (m:A^N^N)$i$j IN ring_carrier a`
  ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    MP_TAC(ISPECL [`a:A ring`; `fv:A^N->A^N`] RING_MATRIX_RING_MATRIX_OF) THEN
    ASM_REWRITE_TAC[ring_matrix];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `unshift_vector(ring_matrix_vector_mul a (m:A^N^N) (shift_vector x:A^N))
    IN group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
    REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    ASM_SIMP_TAC[ring_matrix; SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(free_module a {i | i < dimindex(:N)})) (s:H->bool)
     (\g. SND(free_module a {i | i < dimindex(:N)}) ((c:H->A) g)
           (matrix_action a (r:H->A^N^N) g x)) IN
    group_carrier(FST(free_module (a:A ring) {i | i < dimindex(:N)}))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `!P (u:num->A) v.
        (!x y. P x /\ P y /\ (!i. i < dimindex(:N) ==> x i = y i)
               ==> x = y) /\
        P u /\ P v /\ (!i. i < dimindex(:N) ==> u i = v i) ==> u = v`) THEN
  EXISTS_TAC
   `\y. y IN group_carrier
             (FST(free_module (a:A ring) {i | i < dimindex(:N)}))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL; IN_ELIM_THM] THEN
    REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= i + 1 /\ i + 1 <= dimindex(:N)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "coord"
   (MP_TAC o SPECL [`s:H->bool`; `c:H->A`; `x:num->A`; `i:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[MATRIX_ACTION_COMPONENT; unshift_vector; RESTRICTION;
               IN_ELIM_THM; RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  SUBGOAL_THEN
   `!g. g IN s ==> ring_matrix (a:A ring) ((r:H->A^N^N) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. 1 <= l /\ l <= dimindex(:N)
                    ==> (x:num->A)(l - 1) IN ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < dimindex(:N)}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum a (1..dimindex(:N))
     (\l. ring_sum a s (\g. ring_mul a (c g)
            (ring_mul a (((r:H->A^N^N) g)$(i + 1)$l)
                        ((x:num->A)(l - 1)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC(GSYM RING_MUL_ASSOC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_LMUL THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL]);;

let RING_SUM_DOUBLE_DELTA = prove
 (`!r s t (x:A) (i:K) (j:L).
        i IN s /\ j IN t /\ x IN ring_carrier r
        ==> ring_sum r s
             (\p. ring_sum r t (\q. if p = i /\ q = j then x else ring_0 r)) =
            x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r s (\p:K. if p = i then (x:A) else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_CASES_TAC `p:K = i` THEN
    ASM_REWRITE_TAC[RING_SUM_0; RING_SUM_DELTA];
    ASM_REWRITE_TAC[RING_SUM_DELTA]]);;

let RING_SUM_MUL_DOUBLE_SUM = prove
 (`!r s t u (x:K->L->A) (y:K->L->M->A) (z:M->A).
        FINITE s /\ FINITE t /\ FINITE u /\
        (!p q. p IN s /\ q IN t ==> x p q IN ring_carrier r) /\
        (!p q g. p IN s /\ q IN t /\ g IN u ==> y p q g IN ring_carrier r) /\
        (!g. g IN u ==> z g IN ring_carrier r)
        ==> ring_sum r u
             (\g. ring_mul r
                   (ring_sum r s
                     (\p. ring_sum r t (\q. ring_mul r (x p q) (y p q g))))
                   (z g)) =
            ring_sum r s
             (\p. ring_sum r t
                   (\q. ring_mul r (x p q)
                         (ring_sum r u (\g. ring_mul r (y p q g) (z g)))))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r u
     (\g. ring_sum r s
           (\p. ring_sum r t
                 (\q. ring_mul r (x p q)
                       (ring_mul r ((y:K->L->M->A) p q g) ((z:M->A) g)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:M` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ASM_SIMP_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_RMUL o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:L` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[RING_SUM] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:L` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUM_LMUL THEN ASM_SIMP_TAC[RING_MUL]);;

let galois_rep_irreducible = new_definition
 `galois_rep_irreducible (k:A ring,l:B ring) (h:A->B) (a:R ring)
                         (r:(B->B)->R^N^N) <=>
        irreducible_group_module a (galois_group(k,l) h)
         (free_module a {i | i < dimindex(:N)}) (matrix_action a r)`;;

let galois_rep_absolutely_irreducible = new_definition
 `galois_rep_absolutely_irreducible (k:A ring,l:B ring) (h:A->B) (a:R ring)
                                    (r:(B->B)->R^N^N) <=>
        absolutely_irreducible_group_module a (galois_group(k,l) h)
         (free_module a {i | i < dimindex(:N)}) (matrix_action a r)`;;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r:(B->B)->R^N^N).
        field a /\ galois_rep_absolutely_irreducible (k,l) h a r
        ==> galois_rep_irreducible (k,l) h a r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_absolutely_irreducible; galois_rep_irreducible] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `galois_group(k:A ring,l:B ring) h`;
                 `FST(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
                 `SND(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
                 `matrix_action (a:R ring) (r:(B->B)->R^N^N)`]
    ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE_GROUP_MODULE) THEN
  ASM_SIMP_TAC[PAIR; FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT]);;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (b:S ring) (f:R->S)
    (r:(B->B)->R^N^N).
        ~(ring_1 a = ring_0 a) /\ ~(ring_1 b = ring_0 b) /\
        ring_homomorphism(a,b) f /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_absolutely_irreducible (k,l) h a r
        ==> galois_rep_absolutely_irreducible (k,l) h b
              (\g. ring_matrix_map f (r g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_absolutely_irreducible] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism(galois_group(k:A ring,l:B ring) h,general_linear_group b)
      (\g. ring_matrix_map (f:R->S) ((r:(B->B)->R^N^N) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION] THEN
  UNDISCH_TAC
   `absolutely_irreducible_group_module (a:R ring) (galois_group(k:A ring,l) h)
     (free_module a {i | i < dimindex(:N)})
     (matrix_action a (r:(B->B)->R^N^N))` THEN
  ASM_SIMP_TAC[ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p q. ?s c. FINITE s /\
                s SUBSET group_carrier(galois_group(k:A ring,l:B ring) h) /\
                (!g. g IN s ==> c g IN ring_carrier a) /\
                !i j. 1 <= i /\ i <= dimindex(:N) /\
                      1 <= j /\ j <= dimindex(:N)
                      ==> (if p = i /\ q = j then ring_1 a else ring_0 a) =
                          ring_sum (a:R ring) s
                           (\g. ring_mul a (c g)
                                 (((r:(B->B)->R^N^N) g)$i$j))`
  MP_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(lambda i j. if p = i /\ q = j then ring_1 a else ring_0 a):R^N^N`) THEN
    ANTS_TAC THENL
     [SIMP_TAC[ring_matrix; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      SIMP_TAC[LAMBDA_BETA]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`ss:num->num->(B->B)->bool`; `cc:num->num->(B->B)->R`] THEN
  DISCH_TAC THEN X_GEN_TAC `m:S^N^N` THEN DISCH_TAC THEN
  EXISTS_TAC
   `UNIONS {(ss:num->num->(B->B)->bool) p q |
            p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)}` THEN
  EXISTS_TAC
   `\g. ring_sum (b:S ring) (1..dimindex(:N))
         (\p. ring_sum b (1..dimindex(:N))
               (\q. ring_mul b ((m:S^N^N)$p$q)
                     ((f:R->S) (if g IN (ss:num->num->(B->B)->bool) p q
                                then (cc:num->num->(B->B)->R) p q g
                                else ring_0 a))))` THEN
  ABBREV_TAC
   `t = UNIONS {(ss:num->num->(B->B)->bool) p q |
                p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)}` THEN
  SUBGOAL_THEN
   `FINITE (t:(B->B)->bool) /\
    t SUBSET group_carrier(galois_group(k:A ring,l:B ring) h) /\
    !p q. p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)
          ==> (ss:num->num->(B->B)->bool) p q SUBSET t`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REPEAT CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) FINITE_FINITE_UNIONS o snd) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN
        REWRITE_TAC[FINITE_NUMSEG];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC[];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN t ==> ring_matrix (a:R ring) ((r:(B->B)->R^N^N) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX; SUBSET];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q. p IN 1..dimindex(:N) /\ q IN 1..dimindex(:N)
          ==> ring_sum (b:S ring) t
               (\g. ring_mul b
                     ((f:R->S) (if g IN (ss:num->num->(B->B)->bool) p q
                                then (cc:num->num->(B->B)->R) p q g
                                else ring_0 a))
                     (f(((r:(B->B)->R^N^N) g)$i$j))) =
              (if p = i /\ q = j then ring_1 b else ring_0 b)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`p:num`; `q:num`] o check (fun th ->
      can (find_term ((=) `cc:num->num->(B->B)->R`)) (concl th))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`i:num`; `j:num`])))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(f:R->S)
       (ring_sum a t
         (\g. ring_mul a
               (if g IN (ss:num->num->(B->B)->bool) p q
                then (cc:num->num->(B->B)->R) p q g else ring_0 a)
               (((r:(B->B)->R^N^N) g)$i$j)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand)
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(a:R ring,b:S ring) f`)) o
        rand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MUL THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(a:R ring,b:S ring) f`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum a t
       (\g. ring_mul a
             (if g IN (ss:num->num->(B->B)->bool) p q
              then (cc:num->num->(B->B)->R) p q g else ring_0 a)
             (((r:(B->B)->R^N^N) g)$i$j)) =
      ring_sum a (ss p q)
       (\g. ring_mul a (cc p q g) ((r g)$i$j))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum a ((ss:num->num->(B->B)->bool) p q)
         (\g. ring_mul a
               (if g IN ss p q then (cc:num->num->(B->B)->R) p q g
                else ring_0 a)
               (((r:(B->B)->R^N^N) g)$i$j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN ASM_SIMP_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
        REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  SUBGOAL_THEN
   `!g p q. (if g IN (ss:num->num->(B->B)->bool) p q
             then (cc:num->num->(B->B)->R) p q g else ring_0 a)
            IN ring_carrier a`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier a ==> (f:R->S) x IN ring_carrier b`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism] o
      check (fun th ->
        concl th = `ring_homomorphism(a:R ring,b:S ring) f`)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_MUL_DOUBLE_SUM o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum b (1..dimindex(:N))
     (\p. ring_sum b (1..dimindex(:N))
           (\q. if p = i /\ q = j then (m:S^N^N)$i$j else ring_0 b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    MATCH_MP_TAC RING_SUM_DOUBLE_DELTA THEN ASM_SIMP_TAC[IN_NUMSEG]]);;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N)
    (r2:(B->B)->R^N^N).
        field a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (k,l) h a r1 /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g))
        ==> galois_rep_absolutely_irreducible (k,l) h a r2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_absolutely_irreducible] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `galois_group(k:A ring,l:B ring) h`;
                 `FST(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
                 `SND(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
                 `matrix_action (a:R ring) (r1:(B->B)->R^N^N)`;
                 `FST(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
                 `SND(free_module (a:R ring) {i:num | i < dimindex(:N)})`;
                 `matrix_action (a:R ring) (r2:(B->B)->R^N^N)`]
    ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE_CHARACTER) THEN
  REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITELY_GENERATED_FREE_MODULE; FINITE_NUMSEG_LT;
               GROUP_MODULE_MATRIX_ACTION; GROUP_CHARACTER_MATRIX_ACTION;
               FIELD_NONTRIVIAL]);;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_CHARPOLY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N)
    (r2:(B->B)->R^N^N).
        field a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (k,l) h a r1 /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_charpoly a (r1 g) = ring_matrix_charpoly a (r2 g))
        ==> galois_rep_absolutely_irreducible (k,l) h a r2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE THEN
  EXISTS_TAC `r1:(B->B)->R^N^N` THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RING_MATRIX_TRACE_CHARPOLY;
                GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]);;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2.
        field a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2 /\
        galois_rep_equiv (k,l) h a r1 r2 /\
        galois_rep_absolutely_irreducible (k,l) h a r1
        ==> galois_rep_absolutely_irreducible (k,l) h a r2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_TRACE THEN
  EXISTS_TAC `r1:(B->B)->R^N^N` THEN ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`;
                 `r1:(B->B)->R^N^N`; `r2:(B->B)->R^N^N`; `g:B->B`]
    GALOIS_REP_EQUIV_CHARPOLY) THEN
  ASM_SIMP_TAC[]);;

let GALOIS_REP_EQUIV_OF_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2.
        field a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (k,l) h a r1 /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g))
        ==> galois_rep_equiv (k,l) h a r1 r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GALOIS_REP_EQUIV_INTERTWINING] THEN
  MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_MATRIX_ACTION THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`a:R ring`; `a:R ring`; `I:R->R`;
    `galois_group(k:A ring,l:B ring) h`; `{i:num | i < dimindex(:N)}`;
    `matrix_action (a:R ring) (r1:(B->B)->R^N^N)`;
    `matrix_action (a:R ring) (r2:(B->B)->R^N^N)`;
    `matrix_action (a:R ring) (r1:(B->B)->R^N^N)`] CARAYOL_THEOREM) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[galois_rep_absolutely_irreducible]) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_EPIMORPHISM_I; GROUP_MODULE_MATRIX_ACTION;
               GROUP_CHARACTER_MATRIX_ACTION; FIELD_NONTRIVIAL; I_O_ID] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_kernel; EXTENSION; IN_ELIM_THM; I_THM] THEN
    ASM_SMT_TAC[FIELD_UNIT; RING_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:B->B`; `x:num->R`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP GROUP_MODULE_ACTION o
    MATCH_MP GROUP_MODULE_MATRIX_ACTION o
    check (fun th -> concl th = `group_homomorphism
      (galois_group(k:A ring,l:B ring) h,general_linear_group (a:R ring))
      (r1:(B->B)->R^N^N)`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`g:B->B`; `x:num->R`]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(x:num->R) IN group_carrier(FST(free_module a {i | i < dimindex(:N)}))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
  SIMP_TAC[MESON[RESTRICTION_FIXPOINT; IN]
    `!s (f:num->R). EXTENSIONAL s f ==> RESTRICTION s f = f`]);;

let GALOIS_REP_EQUIV_OF_ABSOLUTELY_IRREDUCIBLE_CHARPOLY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) (r1:(B->B)->R^N^N) r2.
        field a /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (k,l) h a r1 /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_charpoly a (r1 g) = ring_matrix_charpoly a (r2 g))
        ==> galois_rep_equiv (k,l) h a r1 r2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_OF_ABSOLUTELY_IRREDUCIBLE THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[RING_MATRIX_TRACE_CHARPOLY;
                GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]);;

let GALOIS_REP_EQUIV_OF_RESIDUAL_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r1:(B->B)->R^N^N) r2.
        local_ring a /\ maximal_ideal a j /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (k,l) h (quotient_ring a j)
          (\g. ring_matrix_map (ring_coset a j) (r1 g)) /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> ring_matrix_trace a (r1 g) = ring_matrix_trace a (r2 g))
        ==> galois_rep_equiv (k,l) h a r1 r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GALOIS_REP_EQUIV_INTERTWINING] THEN
  MATCH_MP_TAC GROUP_MODULE_ISOMORPHISM_MATRIX_ACTION THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `~(ring_1 a = ring_0 (a:R ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[LOCAL_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:R ring`; `quotient_ring (a:R ring) j`; `ring_coset (a:R ring) j`;
    `galois_group(k:A ring,l:B ring) h`; `{i:num | i < dimindex(:N)}`;
    `matrix_action (a:R ring) (r1:(B->B)->R^N^N)`;
    `matrix_action (a:R ring) (r2:(B->B)->R^N^N)`;
    `matrix_action (quotient_ring a j)
       (\g. ring_matrix_map (ring_coset (a:R ring) j)
              ((r1:(B->B)->R^N^N) g))`] CARAYOL_THEOREM) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[galois_rep_absolutely_irreducible]) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_EPIMORPHISM_RING_COSET;
               RING_KERNEL_RING_COSET; GROUP_MODULE_MATRIX_ACTION] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`g:B->B`; `x:num->R`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `quotient_ring (a:R ring) j`;
                   `ring_coset (a:R ring) j`; `r1:(B->B)->R^N^N`;
                   `g:B->B`; `x:num->R`] MATRIX_ACTION_RESIDUE) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; residue_vector] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    ASM_SIMP_TAC[GROUP_CHARACTER_MATRIX_ACTION]]);;

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_TRACE_FORM = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N) (w:A^N^N).
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism (G,general_linear_group a) r /\
        absolutely_irreducible_group_module a G
         (free_module a {i | i < dimindex(:N)}) (matrix_action a r) /\
        ring_matrix a w /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace a (ring_matrix_mul a w (r g)) = ring_0 a)
        ==> !i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                  ==> w$i$j = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g. g IN group_carrier G ==> ring_matrix a ((r:H->A^N^N) g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,general_linear_group a)
                   (r:H->A^N^N)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN
  SUBGOAL_THEN
   `ring_matrix_trace a
     (ring_matrix_mul a w (ring_matrix_single a j i (ring_1 a):A^N^N)) =
    (w:A^N^N)$i$j`
  (SUBST1_TAC o SYM) THENL
   [REWRITE_TAC[ring_matrix_trace] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum a (1..dimindex(:N))
       (\k. ring_sum a (1..dimindex(:N))
             (\l. if k = i /\ l = j then (w:A^N^N)$i$j else ring_0 a))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SINGLE_COMPONENT] THEN
      ASM_CASES_TAC `k:num = i` THEN ASM_CASES_TAC `l:num = j` THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
      MATCH_MP_TAC RING_SUM_DOUBLE_DELTA THEN
      ASM_SIMP_TAC[IN_NUMSEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^N^N`]
    ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_matrix_single a j i (ring_1 a):A^N^N`) THEN
  ANTS_TAC THENL
   [SIMP_TAC[ring_matrix; RING_MATRIX_SINGLE_COMPONENT] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:H->bool` (X_CHOOSE_THEN `c:H->A`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[ring_matrix_trace] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum a (1..dimindex(:N))
     (\p. ring_sum a (1..dimindex(:N))
           (\q. ring_mul a ((w:A^N^N)$p$q)
                 (ring_sum a s
                   (\g. ring_mul a (((r:H->A^N^N) g)$q$p) (c g)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `q:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `1..dimindex(:N)`; `1..dimindex(:N)`; `s:H->bool`;
                 `\p q. (w:A^N^N)$p$q`; `\p q g. ((r:H->A^N^N) g)$q$p`;
                 `c:H->A`] RING_SUM_MUL_DOUBLE_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `g:H` THEN BETA_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(g:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:H` o check (fun th ->
    can (find_term ((=) `ring_matrix_trace:A ring->A^N^N->A`)) (concl th))) THEN
  ASM_REWRITE_TAC[ring_matrix_trace] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum a (1..dimindex(:N))
     (\p. ring_sum a (1..dimindex(:N))
           (\q. ring_mul a ((w:A^N^N)$p$q) (((r:H->A^N^N) g)$q$p))) =
    ring_0 a`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT];
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[]]);;

let GROUP_REP_UNIPOTENT_NORMAL_NOT_ABSOLUTELY_IRREDUCIBLE = prove
 (`!(a:A ring) (G:H group) (r:H->A^2^2) N.
        field a /\
        group_homomorphism (G,general_linear_group a) r /\
        N normal_subgroup_of G /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> group_mul G (group_mul G x y) (group_inv G (group_mul G y x))
                   IN N) /\
        (!n. n IN N
             ==> ring_matrix_trace a (r n) = ring_add a (ring_1 a) (ring_1 a) /\
                 ring_matrix_det a (r n) = ring_1 a)
        ==> ~(absolutely_irreducible_group_module a G
               (free_module a {i | i < dimindex(:2)}) (matrix_action a r))`,
  let tac th =
    REPEAT(W(fun (asl,w) ->
      let t = find_term (can (PART_MATCH (lhand o rand) th)) w in
      MP_TAC(PART_MATCH (lhand o rand) th t) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
                      DISCH_THEN SUBST1_TAC])) in
  let memb g =
    FIRST_ASSUM(MP_TAC o C MP (ASSUME (vsubst [g,`g:H`]
                                 `(g:H) IN group_carrier G`)) o
      SPEC g o check (fun th ->
      can (find_term ((=) `ring_unit:A ring->A->bool`)) (concl th))) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC in
  let carriers =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `(x:A) IN ring_carrier a`) (concl th)))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_1 a:A = ring_0 a) /\ integral_domain a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL; FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `(N:H->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMAL_SUBGROUP_OF_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix a ((r:H->A^2^2) g) /\
            ring_unit a (ring_matrix_det a (r g))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (G,general_linear_group a)
                   (r:H->A^2^2)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^2^2`]
    GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_TRACE_FORM) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2] THEN DISCH_TAC THEN
  ASM_CASES_TAC `!n. n IN N ==> (r:H->A^2^2) n = ring_matrix_1 a` THENL
   [SUBGOAL_THEN
     `!x y. x IN group_carrier G /\ y IN group_carrier G
            ==> ring_matrix_mul a ((r:H->A^2^2) x) (r y) =
                ring_matrix_mul a (r y) (r x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ABBREV_TAC
       `c = group_mul G (group_mul G x y)
                        (group_inv G (group_mul G y (x:H)))` THEN
      SUBGOAL_THEN `(c:H) IN N` ASSUME_TAC THENL
       [EXPAND_TAC "c" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(c:H) IN group_carrier G` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul G x y = group_mul G c (group_mul G y (x:H))`
      ASSUME_TAC THENL
       [EXPAND_TAC "c" THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GSYM GROUP_MUL_ASSOC;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        let hm = REWRITE_RULE[GENERAL_LINEAR_GROUP]
                  (MATCH_MP GROUP_HOMOMORPHISM_MUL th) in
        TRANS_TAC EQ_TRANS `(r:H->A^2^2) (group_mul G x y)` THEN
        CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[hm]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `(r:H->A^2^2) (group_mul G y x)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[hm; GROUP_MUL] THEN
          MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
          ASM_SIMP_TAC[GROUP_MUL; RING_MATRIX_MUL];
          ASM_SIMP_TAC[hm]]);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G ==> ((r:H->A^2^2) g)$2$1 = ring_0 a`
    ASSUME_TAC THENL
     [X_GEN_TAC `g0:H` THEN DISCH_TAC THEN memb `g0:H` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
       `ring_mat2 (ring_neg a (((r:H->A^2^2) g0)$2$1))
                  (ring_sub a ((r g0)$1$1) ((r g0)$2$2))
                  (ring_0 a) ((r g0)$2$1)` o check (fun th ->
        can (find_term ((=) `ring_matrix_trace:A ring->A^2^2->A`))
            (concl th) && is_forall(concl th))) THEN
      REWRITE_TAC[RING_MAT2_COMPONENT; RING_MATRIX_MAT2] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
        X_GEN_TAC `g:H` THEN DISCH_TAC THEN memb `g:H` THEN
        FIRST_ASSUM(MP_TAC o
          C MP (CONJ (ASSUME `(g0:H) IN group_carrier G`)
                     (ASSUME `(g:H) IN group_carrier G`)) o
          SPECL [`g0:H`; `g:H`] o check (fun th ->
          is_forall(concl th) &&
          can (find_term
            ((=) `ring_matrix_mul:A ring->A^2^2->A^2^2->A^2^2`)) (concl th) &&
          not(can (find_term ((=) `ring_matrix_trace:A ring->A^2^2->A`))
                  (concl th)))) THEN
        MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
         [`(r:H->A^2^2) g0`; `(r:H->A^2^2) g`] THEN
        REWRITE_TAC[RING_MAT2_COMPONENT] THEN
        tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_TRACE_MAT2 THEN
        REWRITE_TAC[RING_MAT2_EQ] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
        carriers THEN RING_TAC;
        SIMP_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_mat2 (ring_0 a) (ring_1 a) (ring_0 a) (ring_0 a):A^2^2` o
      check (fun th ->
      can (find_term ((=) `ring_matrix_trace:A ring->A^2^2->A`)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; RING_MATRIX_MAT2; RING_0; RING_1] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN memb `g:H` THEN
    SUBST1_TAC(ISPEC `(r:H->A^2^2) g` RING_MAT2_EXPAND) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_TRACE_MAT2 THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:H) IN group_carrier G`) o
      SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (term_match []
        `!g. g IN group_carrier G ==> (r:H->A^2^2) g$2$1 = ring_0 a`)
        (concl th))) THEN
    DISCH_THEN SUBST1_TAC THEN carriers THEN RING_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n0:H` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  SUBGOAL_THEN `(n0:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `u = (r:H->A^2^2) n0` THEN
  SUBGOAL_THEN
   `ring_matrix a (u:A^2^2) /\
    ring_matrix_trace a u = ring_add a (ring_1 a) (ring_1 a) /\
    ring_matrix_det a u = ring_1 a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(n0:H) IN group_carrier G`) o
      SPEC `n0:H` o check (fun th ->
      can (find_term ((=) `ring_unit:A ring->A->bool`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(n0:H) IN N`) o
      SPEC `n0:H` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_matrix_det:A ring->A^2^2->A`)) (concl th) &&
      can (find_term ((=) `N:H->bool`)) (concl th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_trace a (ring_matrix_mul a u ((r:H->A^2^2) g)) =
            ring_matrix_trace a (r g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:H` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:H) IN group_carrier G`) o
      SPEC `g:H` o check (fun th ->
      can (find_term ((=) `ring_unit:A ring->A->bool`)) (concl th))) THEN
    STRIP_TAC THEN
    MATCH_MP_TAC UNIPOTENT_CONJUGATE_TRACE_2 THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `n1 = group_mul G (group_inv G g) (group_mul G n0 (g:H))` THEN
    SUBGOAL_THEN `(n1:H) IN N` ASSUME_TAC THENL
     [UNDISCH_TAC `(N:H->bool) normal_subgroup_of G` THEN
      REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
      DISCH_THEN(MP_TAC o SPEC `group_inv G (g:H)` o CONJUNCT2) THEN
      ASM_SIMP_TAC[GROUP_INV] THEN
      MATCH_MP_TAC(ISPEC `n0:H` (SET_RULE
       `!x:H. x IN s /\ (f:H->H) x = y ==> IMAGE f s SUBSET t ==> y IN t`)) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[group_conjugation; GROUP_INV_INV; GROUP_MUL_ASSOC;
                   GROUP_MUL; GROUP_INV] THEN
      EXPAND_TAC "n1" THEN
      SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV;
               ASSUME `(g:H) IN group_carrier G`;
               ASSUME `(n0:H) IN group_carrier G`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(n1:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G n0 (n1:H) IN N` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      let hm = REWRITE_RULE[GENERAL_LINEAR_GROUP]
                (MATCH_MP GROUP_HOMOMORPHISM_MUL th)
      and hi = REWRITE_RULE[GENERAL_LINEAR_GROUP]
                (MATCH_MP GROUP_HOMOMORPHISM_INV th) in
      SUBGOAL_THEN
       `ring_matrix_mul a (ring_matrix_inv a ((r:H->A^2^2) g))
          (ring_matrix_mul a u (r g)) = r n1 /\
        ring_matrix_mul a u (r n1) = r (group_mul G n0 n1)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [EXPAND_TAC "n1" THEN EXPAND_TAC "u" THEN
        ASM_SIMP_TAC[hm; hi; GROUP_MUL; GROUP_INV];
        ALL_TAC]) THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(C MP (ASSUME `group_mul G n0 (n1:H) IN N`)
               (SPEC `group_mul G n0 (n1:H)` th)) THEN
      MP_TAC(C MP (ASSUME `(n1:H) IN N`) (SPEC `n1:H` th))) o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ring_matrix_det:A ring->A^2^2->A`)) (concl th) &&
        can (find_term ((=) `N:H->bool`)) (concl th))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mat2 (ring_sub a ((u:A^2^2)$1$1) (ring_1 a)) (u$1$2) (u$2$1)
              (ring_sub a (u$2$2) (ring_1 a))` o check (fun th ->
    can (find_term ((=) `ring_matrix_trace:A ring->A^2^2->A`)) (concl th) &&
    is_forall(concl th) &&
    can (find_term ((=) `w:A^2^2`)) (concl th))) THEN
  SUBGOAL_THEN
   `(u:A^2^2)$1$1 IN ring_carrier a /\ u$1$2 IN ring_carrier a /\
    u$2$1 IN ring_carrier a /\ u$2$2 IN ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (u:A^2^2)` THEN
    SIMP_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `g:H` THEN DISCH_TAC THEN memb `g:H` THEN
    FIRST_ASSUM(MP_TAC o C MP (ASSUME `(g:H) IN group_carrier G`) o
      SPEC `g:H` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `u:A^2^2`)) (concl th) &&
      can (find_term ((=) `ring_matrix_trace:A ring->A^2^2->A`)) (concl th) &&
      not(can (find_term ((=) `w:A^2^2`)) (concl th)))) THEN
    MAP_EVERY (fun t -> SUBST1_TAC(ISPEC t RING_MAT2_EXPAND))
     [`u:A^2^2`; `(r:H->A^2^2) g`] THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    tac RING_MATRIX_MUL_MAT2 THEN tac RING_MATRIX_TRACE_MAT2 THEN
    carriers THEN RING_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET] THEN REWRITE_TAC[ring_matrix_trace; RING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
  UNDISCH_TAC `~((u:A^2^2) = ring_matrix_1 a)` THEN
  REWRITE_TAC[RING_MATRIX_1_MAT2] THEN
  SUBST1_TAC(ISPEC `u:A^2^2` RING_MAT2_EXPAND) THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  SUBGOAL_THEN `(u:A^2^2)$1$1 = ring_1 a /\ u$2$2 = ring_1 a`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`a:A ring`; lhand w; `ring_1 a:A`]
                     RING_SUB_EQ_0)) THEN
    ASM_REWRITE_TAC[RING_1];
    ASM_REWRITE_TAC[]]);;

let GALOIS_REP_NOT_ABSOLUTELY_IRREDUCIBLE_OF_UNIPOTENT_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) (r:(A->A)->R^2^2) N s S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        field a /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r /\
        N normal_subgroup_of
          galois_group(subfield_generated k {},k) I /\
        FINITE s /\ s SUBSET ring_carrier k /\
        (!g. g IN group_carrier
                   (galois_group(subfield_generated k {},k) I) /\
             (!x. x IN s ==> g x = x)
             ==> g IN N) /\
        (!x y. x IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               y IN group_carrier
                     (galois_group(subfield_generated k {},k) I)
               ==> group_mul (galois_group(subfield_generated k {},k) I)
                    (group_mul
                      (galois_group(subfield_generated k {},k) I) x y)
                    (group_inv
                      (galois_group(subfield_generated k {},k) I)
                      (group_mul
                        (galois_group(subfield_generated k {},k) I)
                        y x)) IN N) /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f /\
            f IN N
            ==> ring_matrix_trace a (r f) = ring_add a (ring_1 a) (ring_1 a) /\
                ring_matrix_det a (r f) = ring_1 a)
        ==> ~galois_rep_absolutely_irreducible
              (subfield_generated k {},k) I a r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_absolutely_irreducible] THEN
  MATCH_MP_TAC GROUP_REP_UNIPOTENT_NORMAL_NOT_ABSOLUTELY_IRREDUCIBLE THEN
  EXISTS_TAC `N:(A->A)->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(n:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NORMAL_SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC
   `galois_rep_finite_level (subfield_generated k {},k) I
      (general_linear_group a) (r:(A->A)->R^2^2)` THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `s UNION s1:A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `n:A->A`; `S:num->bool`]
    FROBENIUS_DENSITY_GALOIS_GROUP_POW_CONJ) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier
                 (galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) p
                      (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:(A->A)->bool) subgroup_of
                galois_group(subfield_generated k {},k) I`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow (galois_group(subfield_generated k {},k) I)
              (n:A->A) i IN N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN e
        ==> inverse
             (group_pow (galois_group(subfield_generated k {},k) I)
                        (n:A->A) i)
             (group_conjugation
               (galois_group(subfield_generated k {},k) I) c f x) = x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `(x:A) IN e`) o SPEC `x:A` o
      check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `i:num`)) (concl th))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`galois_group(subfield_generated (k:A ring) {},k) I`;
                   `n:A->A`; `i:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[PERMUTES_INVERSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (galois_group(subfield_generated k {},k) I)
     (group_inv (galois_group(subfield_generated k {},k) I)
       (group_pow (galois_group(subfield_generated k {},k) I)
         (n:A->A) i))
     (group_conjugation
       (galois_group(subfield_generated k {},k) I) c f) IN N`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `s:A->bool`)) (concl th) &&
      can (find_term ((=) `N:(A->A)->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_CONJUGATION] THEN
    REWRITE_TAC[GALOIS_GROUP; o_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation (galois_group(subfield_generated k {},k) I)
      c (f:A->A) IN N`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_conjugation (galois_group(subfield_generated k {},k) I)
        c (f:A->A) =
      group_mul (galois_group(subfield_generated k {},k) I)
       (group_pow (galois_group(subfield_generated k {},k) I) n i)
       (group_mul (galois_group(subfield_generated k {},k) I)
         (group_inv (galois_group(subfield_generated k {},k) I)
           (group_pow (galois_group(subfield_generated k {},k) I)
             n i))
         (group_conjugation
           (galois_group(subfield_generated k {},k) I) c f))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_POW; GROUP_INV; GROUP_CONJUGATION;
                   GROUP_MUL_RINV; GROUP_MUL_LID];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->A) IN N` ASSUME_TAC THENL
   [UNDISCH_TAC `(N:(A->A)->bool) normal_subgroup_of
                 galois_group(subfield_generated k {},k) I` THEN
    REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION] THEN
    DISCH_THEN(MP_TAC o SPEC
      `group_inv (galois_group(subfield_generated k {},k) I)
                 (c:A->A)` o CONJUNCT2) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MATCH_MP_TAC(ISPEC
     `group_conjugation (galois_group(subfield_generated k {},k) I)
        c (f:A->A)` (SET_RULE
       `!x:A->A. x IN s /\ (g:(A->A)->(A->A)) x = y
                 ==> IMAGE g s SUBSET t ==> y IN t`)) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION_CONJUGATION; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_CONJUGATION_BY_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o
    check (fun th -> is_forall(concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "is_frobenius_at"
                             with Failure _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `general_linear_group(a:R ring):(R^2^2)group`; `r:(A->A)->R^2^2`;
    `s1:A->bool`; `n:A->A`;
    `group_conjugation (galois_group(subfield_generated k {},k) I) c
       (group_pow (galois_group(subfield_generated k {},k) I)
         (f:A->A) j)`] GALOIS_REP_FIXED_SET_AGREE) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `j:num`)) (concl th))) THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (galois_group(subfield_generated k {},k) I)
        ==> (r:(A->A)->R^2^2) g IN group_carrier(general_linear_group a)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism
      (galois_group(subfield_generated k {},k) I,
       general_linear_group a) (r:(A->A)->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_charpoly a
     ((r:(A->A)->R^2^2)
       (group_conjugation (galois_group(subfield_generated k {},k) I) c
         (group_pow (galois_group(subfield_generated k {},k) I) f j))) =
    ring_matrix_charpoly a (ring_matrix_1 a:R^2^2)`
  MP_TAC THENL
   [REWRITE_TAC[group_conjugation] THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th; MATCH_MP GROUP_HOMOMORPHISM_POW th;
      GROUP_MUL; GROUP_INV; GROUP_POW]) o check (fun th ->
      can (term_match [] `group_homomorphism (G,general_linear_group a)
                            (r:(A->A)->R^2^2)`) (concl th))) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
       RING_MATRIX_CHARPOLY_CONJUGATE (lhand w))) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^2^2)group`;
                     `(r:(A->A)->R^2^2) f`; `j:num`] GROUP_POW) THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME
        `(c:A->A) IN group_carrier
          (galois_group(subfield_generated k {},k) I)`) o
        SPEC `c:A->A` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `general_linear_group:R ring->(R^2^2)group`))
            (concl th))) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_charpoly a
       (group_pow (general_linear_group a)
         (group_id(general_linear_group a)) j:R^2^2)` THEN
    CONJ_TAC THENL
     [ALL_TAC; REWRITE_TAC[GROUP_POW_ID; GENERAL_LINEAR_GROUP]] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_CHARPOLY_POW_2 THEN
    ASM_SIMP_TAC[GROUP_ID] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 GENERAL_LINEAR_GROUP)] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
       RING_MATRIX_CHARPOLY_EQ_2 w)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_MATRIX_1]] THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME
        `(f:A->A) IN group_carrier
          (galois_group(subfield_generated k {},k) I)`) o
        SPEC `f:A->A` o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `general_linear_group:R ring->(R^2^2)group`))
            (concl th))) THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1; RING_MATRIX_1_MAT2] THEN
    SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_0; RING_1];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand)
     RING_MATRIX_CHARPOLY_EQ_2 (lhand w))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_MATRIX_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_conjugation (galois_group(subfield_generated k {},k) I) c
       (group_pow (galois_group(subfield_generated k {},k) I)
         (f:A->A) j)` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `general_linear_group:R ring->(R^2^2)group`))
          (concl th))) THEN
    ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[RING_MATRIX_DET_1; RING_MATRIX_1_MAT2] THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_0; RING_1]);;

let GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        field a /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r1 /\
        group_homomorphism
         (galois_group(subfield_generated k {},k) I,
          general_linear_group a) r2 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r1 /\
        galois_rep_finite_level (subfield_generated k {},k) I
          (general_linear_group a) r2 /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          a r1 /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> galois_rep_equiv (subfield_generated k {},k) I a r1 r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_OF_ABSOLUTELY_IRREDUCIBLE_CHARPOLY THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GALOIS_REP_CHARPOLY_EQ_OF_FROBENIUS THEN
  EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[]);;

let GALOIS_REP_ADIC_EQUIV_OF_CHARPOLY_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) j (r1:(A->A)->R^2^2) (r2:(A->A)->R^2^2) S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        local_ring a /\ noetherian_ring a /\ maximal_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r1 /\
        galois_rep_adic (subfield_generated k {},k) I a j r2 /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring a j) (\g. ring_matrix_map (ring_coset a j) (r1 g)) /\
        FINITE S /\
        (!p v m f.
            prime p /\ ~(p IN S) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p f
            ==> ring_matrix_charpoly a (r1 f) = ring_matrix_charpoly a (r2 f))
        ==> galois_rep_equiv (subfield_generated k {},k) I a r1 r2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:R ring`; `j:R->bool`; `r1:(A->A)->R^2^2`;
                 `r2:(A->A)->R^2^2`; `S:num->bool`]
    GALOIS_REP_ADIC_CHARPOLY_EQ_OF_FROBENIUS) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN DISCH_TAC THEN
  MATCH_MP_TAC GALOIS_REP_EQUIV_OF_RESIDUAL_ABSOLUTELY_IRREDUCIBLE THEN
  EXISTS_TAC `j:R->bool` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[galois_rep_adic]) THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix a ((r1:(A->A)->R^2^2) g) /\
    ring_matrix a ((r2:(A->A)->R^2^2) g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_CHARPOLY] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cyclotomic determinant. Congruent numbers or integers differ by a     *)
(* multiple of n in any ring (RING_OF_NUM_SUB_IN_IDEAL_CONG,                 *)
(* RING_OF_INT_SUB_IN_IDEAL_CONG), and in a local Noetherian ring every      *)
(* ideal i is closed for a proper ideal j: x in i + j^n for all n puts x in  *)
(* i (KRULL_INTERSECTION_RING_LOCAL_IDEAL, KRULL_INTERSECTION_RING_LOCAL in  *)
(* quotient_ring r i). galois_rep_det_cyclotomic (k,l) h a j r p:            *)
(* ring_of_num a p is in j, and det r(g) - b is in the ideal (p^n) whenever  *)
(* g acts on the p^n-th roots of unity of l as x |-> x^b. If l is a domain   *)
(* with elements of every order p^n, this says det r(g) == chi_{p^n}(g) mod  *)
(* p^n with cyclotomic_character (GALOIS_REP_DET_CYCLOTOMIC_CHARACTER, by    *)
(* CYCLOTOMIC_CHARACTER and RING_POW_EQ_GEN). It holds when it holds for     *)
(* every reduction mod j^(m+1) (GALOIS_REP_DET_CYCLOTOMIC_QUOTIENTS, by      *)
(* QUOTIENT_RING_PREIMAGE_IDEAL_GENERATED), it is kept by base change along  *)
(* f with f(j) in j' (GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) and by          *)
(* equivalence (GALOIS_REP_DET_CYCLOTOMIC_EQUIV), and it is detected along a *)
(* jointly injective pair of maps into rings in which p is nilpotent, the    *)
(* first reflecting the ideals (GALOIS_REP_DET_CYCLOTOMIC_JOINT: det r(g) =  *)
(* chi_{p^M}(g) for M large, then CYCLOTOMIC_CHARACTER_CONG). Over a local   *)
(* Noetherian ring the determinant is 1 on the inertia groups at primes q <> *)
(* p, which fix the p-power roots of unity                                   *)
(* (GALOIS_REP_DET_CYCLOTOMIC_INERTIA;                                       *)
(* QBAR_CYCLOTOMIC_INERTIA and KRULL_INTERSECTION_RING_LOCAL), so delta(res  *)
(* g) = 1 on the inertia group at q <> p when delta o res is the determinant *)
(* of a representation with cyclotomic determinant                           *)
(* (QBAR_DETERMINANT_CHARACTER_INERTIA). If f acts on the N-th roots of      *)
(* unity as x |-> x^q, so does c f^i c^-1 as x |-> x^(q^i)                   *)
(* (GALOIS_GROUP_CONJUGATION_POW_ROOT_OF_UNITY). Hence, under                *)
(* frobenius_density, an adic representation over a local Noetherian ring    *)
(* with det r(Frob_q) = q at the Frobenius elements over primes q outside a  *)
(* finite set has cyclotomic determinant                                     *)
(* (GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS, in any rank: for each m,    *)
(* FROBENIUS_DENSITY_GALOIS_GROUP at a finite Galois e containing the finite *)
(* level of r mod j^m and a primitive p^n-th root z gives det r(g) == q^i    *)
(* mod j^m and q^i == b mod p^n, QBAR_CYCLOTOMIC_CONGRUENCE on z), and one   *)
(* at finite level over a ring of characteristic p with det r(Frob_q) = q^d  *)
(* outside a finite set has det r(g) = chi_p(g)^d                            *)
(* (GALOIS_REP_DET_CYCLOTOMIC_POW_OF_FROBENIUS, by                           *)
(* GALOIS_CHARACTER_EQ_OF_FROBENIUS in the units of a). At a place over an   *)
(* odd prime p the inertia group contains an element acting on the p-th      *)
(* roots of unity as x |-> x^e with e <> 1 mod p                             *)
(* (QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT: Q(zeta_p) has ramification index *)
(* p - 1 at p, CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION with                     *)
(* RAMIFICATION_INDEX_PRIME_SUBFIELD, so its inertia group is not trivial,   *)
(* NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP, and QBAR_INERTIA_GROUP_RESTRICTION *)
(* lifts a nontrivial element). galois_rep_odd (k,l) h a r: det r(c) = -1    *)
(* for every c in G with c c = 1 and c <> 1. If c inverts the p^n-th roots   *)
(* of unity, it acts on them as x |-> x^(p^n - 1), so a cyclotomic           *)
(* determinant gives det r(c) + 1 in (p^n)                                   *)
(* (GALOIS_REP_DET_CYCLOTOMIC_INVERSE_CONG), hence det r(c) = -1 over a      *)
(* local Noetherian ring when c inverts all p-power roots of unity           *)
(* (GALOIS_REP_DET_CYCLOTOMIC_INVERSE, Krull) and in characteristic p when c *)
(* inverts the p-th roots (GALOIS_REP_DET_CYCLOTOMIC_INVERSE_CHAR); so r is  *)
(* odd when the nontrivial involutions of G invert the roots of unity        *)
(* (GALOIS_REP_DET_CYCLOTOMIC_ODD, GALOIS_REP_DET_CYCLOTOMIC_ODD_CHAR). They *)
(* do when l is an algebraically closed field of characteristic 0            *)
(* (GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY), so there a cyclotomic            *)
(* determinant makes r odd, over a local Noetherian ring                     *)
(* (GALOIS_REP_DET_CYCLOTOMIC_IMP_ODD) and in characteristic p               *)
(* (GALOIS_REP_DET_CYCLOTOMIC_IMP_ODD_CHAR). There a nontrivial involution c *)
(* has cyclotomic character n - 1 modulo every n <> 0                        *)
(* (CYCLOTOMIC_CHARACTER_INVOLUTION).                                        *)
(* ------------------------------------------------------------------------- *)

let RING_OF_NUM_SUB_IN_IDEAL_CONG = prove
 (`!(r:A ring) x y n.
        (x == y) (mod n)
        ==> ring_sub r (ring_of_num r x) (ring_of_num r y) IN
            ideal_generated r {ring_of_num r n}`,
  REWRITE_TAC[num_congruent; int_congruent] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_SUB] THEN
  ASM_REWRITE_TAC[RING_OF_INT_MUL] THEN
  MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
  MATCH_MP_TAC RING_DIVIDES_RMUL THEN
  REWRITE_TAC[RING_DIVIDES_REFL; RING_OF_INT]);;

let RING_OF_INT_SUB_IN_IDEAL_CONG = prove
 (`!(r:A ring) x y n.
        (x == y) (mod &n)
        ==> ring_sub r (ring_of_int r x) (ring_of_int r y) IN
            ideal_generated r {ring_of_num r n}`,
  REWRITE_TAC[int_congruent] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM RING_OF_INT_SUB] THEN ASM_REWRITE_TAC[RING_OF_INT_MUL] THEN
  REWRITE_TAC[RING_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
  MATCH_MP_TAC RING_DIVIDES_RMUL THEN
  REWRITE_TAC[RING_DIVIDES_REFL; RING_OF_NUM; RING_OF_INT]);;

let galois_rep_det_cyclotomic = new_definition
 `galois_rep_det_cyclotomic (k:A ring,l:B ring) (h:A->B) (a:R ring) j
                            (r:(B->B)->R^N^N) p <=>
        ring_of_num a p IN j /\
        !n g b. g IN group_carrier(galois_group(k,l) h) /\
                (!x. x IN ring_carrier l /\
                     ring_pow l x (p EXP n) = ring_1 l
                     ==> g x = ring_pow l x b)
                ==> ring_sub a (ring_matrix_det a (r g)) (ring_of_num a b) IN
                    ideal_generated a {ring_of_num a (p EXP n)}`;;

let GALOIS_REP_DET_CYCLOTOMIC_CHARACTER = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) p.
        integral_domain l /\ prime p /\
        (!n. ?z. z IN ring_carrier l /\ ring_order l z = p EXP n)
        ==> (galois_rep_det_cyclotomic (k,l) h a j r p <=>
             ring_of_num a p IN j /\
             !n g. g IN group_carrier(galois_group(k,l) h)
                   ==> ring_sub a (ring_matrix_det a (r g))
                         (ring_of_int a (cyclotomic_character l (p EXP n) g)) IN
                       ideal_generated a {ring_of_num a (p EXP n)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!n g. g IN group_carrier(galois_group(k,l) (h:A->B))
          ==> &0 <= cyclotomic_character l (p EXP n) g /\
              (!x. x IN ring_carrier l /\ ring_pow l x (p EXP n) = ring_1 l
                   ==> g x = ring_pow l x
                         (num_of_int(cyclotomic_character l (p EXP n) g))) /\
              !b. (!x. x IN ring_carrier l /\
                       ring_pow l x (p EXP n) = ring_1 l
                       ==> g x = ring_pow l x b)
                  ==> (num_of_int(cyclotomic_character l (p EXP n) g) == b)
                      (mod (p EXP n))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `g:B->B`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `p EXP n`; `z:B`; `g:B->B`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `cyclotomic_character l (p EXP n) (g:B->B) IN
        group_carrier(unit_group(integer_mod_ring(p EXP n)))` THEN
      REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `z:B`;
                   `num_of_int(cyclotomic_character l (p EXP n) (g:B->B))`;
                   `b:num`] RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_pow l (z:B) (p EXP n) = ring_1 l` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_POW_RING_ORDER]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n g. g IN group_carrier(galois_group(k,l) (h:A->B))
          ==> ring_of_int a (cyclotomic_character l (p EXP n) g) =
              ring_of_num (a:R ring)
                (num_of_int(cyclotomic_character l (p EXP n) g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`n:num`; `g:B->B`] THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    X_GEN_TAC `b:num` THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(num_of_int(cyclotomic_character l (p EXP n) (g:B->B)) == b)
    (mod (p EXP n))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `g:B->B`] o
    check (fun th -> is_forall(concl th) &&
                     is_forall(snd(dest_forall(concl th))))) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC RING_IDEAL_SUB_TRANS THEN
  EXISTS_TAC `ring_of_num (a:R ring)
                (num_of_int(cyclotomic_character l (p EXP n) (g:B->B)))` THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; RING_MATRIX_DET; RING_OF_NUM] THEN
  MATCH_MP_TAC RING_OF_NUM_SUB_IN_IDEAL_CONG THEN ASM_SMT_TAC[CONG_SYM]);;

let GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (b:S ring) j' (f:R->S)
    (r:(B->B)->R^N^N) p.
        ring_homomorphism(a,b) f /\ IMAGE f j SUBSET j' /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        galois_rep_det_cyclotomic (k,l) h a j r p
        ==> galois_rep_det_cyclotomic (k,l) h b j'
              (\g. ring_matrix_map f (r g)) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:B->B`; `c:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `g:B->B`; `c:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_matrix a ((r:(B->B)->R^N^N) g)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_DET_MAP
    (CONJ th (ASSUME `ring_matrix a ((r:(B->B)->R^N^N) g)`))]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  FIRST_ASSUM(fun th -> SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th);
    RING_MATRIX_DET; RING_OF_NUM]) THEN
  SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; RING_OF_NUM] THEN
  DISCH_TAC THEN MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
  MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[]);;

let GALOIS_REP_DET_CYCLOTOMIC_EQUIV = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r1:(B->B)->R^N^N) r2 p.
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r1 /\
        galois_rep_equiv (k,l) h a r1 r2 /\
        galois_rep_det_cyclotomic (k,l) h a j r1 p
        ==> galois_rep_det_cyclotomic (k,l) h a j r2 p`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[galois_rep_det_cyclotomic; galois_rep_equiv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c:R^N^N` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:B->B`; `b:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det a ((r2:(B->B)->R^N^N) g) =
    ring_matrix_det a ((r1:(B->B)->R^N^N) g)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MATRIX_DET_CONJUGATE THEN
    UNDISCH_TAC `(c:R^N^N) IN group_carrier(general_linear_group a)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[] THEN
    ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let GALOIS_REP_DET_CYCLOTOMIC_INERTIA = prove
 (`!(k:A ring) (a:R ring) j (r:(A->A)->R^N^N) p q v m g.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_det_cyclotomic (subfield_generated k {},k) I
          a j r p /\
        prime p /\ prime q /\ ~(q = p) /\ valuation_lies_over k (v,m) q /\
        g IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> ring_matrix_det a (r g) = ring_1 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
    ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `(g:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_VALUATION) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->A` o REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `galois_rep_det_cyclotomic (subfield_generated k {},k) I a j
      (r:(A->A)->R^N^N) p` THEN
  REWRITE_TAC[galois_rep_det_cyclotomic] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal a (j:R->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) g)) (ring_1 a) IN
        ideal_pow a j n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `g:A->A`; `1`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_POW_1] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `q:num`;
                     `p EXP n`; `g:A->A`] QBAR_CYCLOTOMIC_INERTIA) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]; ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_OF_NUM_1]] THEN
    MATCH_MP_TAC(SET_RULE `(s:R->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET; EMPTY_SUBSET;
                 RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) g)) (ring_1 a)` o
   MATCH_MP (SET_RULE
   `!s (a:B). INTERS s = {a} ==> !x. (!t. t IN s ==> x IN t) ==> x = a`)) THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN
  SIMP_TAC[RING_SUB_EQ_0; RING_MATRIX_DET; RING_1]);;

let GALOIS_GROUP_CONJUGATION_POW_ROOT_OF_UNITY = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f c N q i z.
        f IN group_carrier(galois_group(k,l) h) /\
        c IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier l /\ ring_pow l x N = ring_1 l
             ==> f x = ring_pow l x q) /\
        z IN ring_carrier l /\ ring_pow l z N = ring_1 l
        ==> group_conjugation (galois_group(k,l) h) c
              (group_pow (galois_group(k,l) h) f i) z =
            ring_pow l z (q EXP i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y. y IN ring_carrier l /\ ring_pow l y N = ring_1 l
          ==> group_pow (galois_group(k,l) (h:A->B)) f i y =
              ring_pow l y (q EXP i)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SIMP_TAC[group_pow; GALOIS_GROUP; I_THM; EXP; RING_POW_1; o_THM] THEN
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow l (ring_pow l (y:B) (q EXP i)) N = ring_1 l`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    MP_TAC(SPEC `ring_pow l (y:B) (q EXP i)` (ASSUME
     `!x:B. x IN ring_carrier l /\ ring_pow l x N = ring_1 l
            ==> (f:B->B) x = ring_pow l x q`)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,l) (c:B->B)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
  REWRITE_TAC[group_conjugation; GALOIS_GROUP; o_THM] THEN
  UNDISCH_TAC `(c:B->B) IN group_carrier(galois_group(k,l) (h:A->B))` THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  SUBGOAL_THEN `inverse (c:B->B) z IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[PERMUTES_INVERSE; PERMUTES_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (inverse (c:B->B) z) N = ring_1 l` ASSUME_TAC THENL
   [SUBGOAL_THEN `!u v:B. (c:B->B) u = c v ==> u = v` MATCH_MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                                       MATCH_MP RING_HOMOMORPHISM_1 th]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

let GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS = prove
 (`!(k:A ring) (a:R ring) j (r:(A->A)->R^N^N) p S.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        (!e. e IN finite_galois_subfields(subfield_generated k {},k) I
             ==> frobenius_density(subfield_generated k e)) /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = p EXP n) /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r /\
        prime p /\ ring_of_num a p IN j /\ FINITE S /\
        (!q v m f.
            prime q /\ ~(q IN S) /\ valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q f
            ==> ring_matrix_det a (r f) = ring_of_num a q)
        ==> galois_rep_det_cyclotomic (subfield_generated k {},k) I
              a j r p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `g:A->A`; `b:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `ring_pow k (z:A) (p EXP n) = ring_1 k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  UNDISCH_TAC
   `galois_rep_adic (subfield_generated k {},k) I a j
      (r:(A->A)->R^N^N)` THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal a (j:R->bool) /\ j SUBSET ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[proper_ideal; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix a ((r:(A->A)->R^N^N) g)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  MATCH_MP_TAC KRULL_INTERSECTION_RING_LOCAL_IDEAL THEN
  MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  CONJ_TAC THENL
   [SIMP_TAC[RING_SUB; RING_MATRIX_DET; RING_OF_NUM]; ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o
    check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "galois_rep_finite_level")) (concl th))) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `(z:A) INSERT s`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `g:A->A`; `(p:num) INSERT S`]
    FROBENIUS_DENSITY_GALOIS_GROUP) THEN
  ASM_SIMP_TAC[FINITE_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `mm:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,mm) q
                      (f:A->A)` THEN
    REWRITE_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(A->A)->R^N^N) c IN group_carrier(general_linear_group a) /\
    r f IN group_carrier(general_linear_group a)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group a) (r:(A->A)->R^N^N)` THEN
    REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det a ((r:(A->A)->R^N^N)
      (group_conjugation
        (galois_group(subfield_generated k {},k) I) c
        (group_pow (galois_group(subfield_generated k {},k) I)
           f i))) =
    ring_of_num a (q EXP i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_conjugation] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th; MATCH_MP GROUP_HOMOMORPHISM_POW th;
      GROUP_MUL; GROUP_INV; GROUP_POW]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_CONJUGATE o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^N^N)group`;
                     `(r:(A->A)->R^N^N) f`; `i:num`] GROUP_POW) THEN
      UNDISCH_TAC
       `(r:(A->A)->R^N^N) c IN group_carrier(general_linear_group a)` THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_DET_POW; RING_OF_NUM_EXP] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`v:A->bool`; `mm:A->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix a ((r:(A->A)->R^N^N)
      (group_conjugation
        (galois_group(subfield_generated k {},k) I) c
        (group_pow (galois_group(subfield_generated k {},k) I)
           f i)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `general_linear_group(quotient_ring (a:R ring) (ideal_pow a j m))
       :((R->bool)^N^N)group`;
    `\g. ring_matrix_map (ring_coset (a:R ring) (ideal_pow a j m))
                         ((r:(A->A)->R^N^N) g)`;
    `s:A->bool`; `g:A->A`;
    `group_conjugation (galois_group(subfield_generated k {},k) I)
       c (group_pow (galois_group(subfield_generated k {},k) I)
            (f:A->A) i)`]
   GALOIS_REP_FIXED_SET_AGREE) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
      EXISTS_TAC `a:R ring` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_det (quotient_ring (a:R ring) (ideal_pow a j m))
      :(R->bool)^N^N->(R->bool)`) THEN
  MP_TAC(ISPECL [`a:R ring`; `quotient_ring (a:R ring) (ideal_pow a j m)`;
                 `ring_coset (a:R ring) (ideal_pow a j m)`]
    RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW; RING_MATRIX_DET;
               RING_OF_NUM] THEN
  DISCH_TAC THEN
  EXISTS_TAC `ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) g))
                (ring_of_num a (q EXP i))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub a (ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) g))
                           (ring_of_num a b))
               (ring_sub a (ring_matrix_det a (r g))
                           (ring_of_num a (q EXP i))) =
    ring_sub a (ring_of_num a (q EXP i)) (ring_of_num a b)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_matrix_det a ((r:(A->A)->R^N^N) g) IN ring_carrier a`
    MP_TAC THENL
     [REWRITE_TAC[RING_MATRIX_DET];
      RING_TAC THEN REWRITE_TAC[RING_MATRIX_DET]];
    MATCH_MP_TAC RING_OF_NUM_SUB_IN_IDEAL_CONG] THEN
  SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `q EXP i`; `b:num`] RING_POW_EQ_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `q:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `v:A->bool`; `mm:A->bool`; `q:num`;
                 `f:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mm:A->bool`; `q:num`; `p EXP n`;
                 `f:A->A`; `q:num`] QBAR_CYCLOTOMIC_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                 `I:A->A`; `f:A->A`; `c:A->A`; `p EXP n`; `q:num`; `i:num`;
                 `z:A`] GALOIS_GROUP_CONJUGATION_POW_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[]);;

let QBAR_INERTIA_GROUP_CYCLOTOMIC_EXPONENT = prove
 (`!(k:A ring) p v m (n:(A->A)->num).
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime p /\ ~(p = 2) /\
        (?z. z IN ring_carrier k /\ ring_order k z = p) /\
        valuation_lies_over k (v,m) p /\
        (!g x. g IN group_carrier
                     (galois_group(subfield_generated k {},k) I) /\
               x IN ring_carrier k /\ ring_pow k x p = ring_1 k
               ==> g x = ring_pow k x (n g))
        ==> ?g. g IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m) /\
                ~((n g == 1) (mod p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_IMP_ALGEBRAIC_EXTENSION) THEN
    SIMP_TAC[algebraic_extension; field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] QBAR_CYCLOTOMIC_SUBFIELD) THEN
  ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`]
    VALUATION_LIES_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`;
                 `ring_carrier(subfield_generated (k:A ring) {z})`]
    QBAR_PRIME_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `ring_carrier(subfield_generated (k:A ring) {z})`]
    QBAR_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring) {}) /\
    ring_homomorphism(subfield_generated k {},subfield_generated k {z})
                     I`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION o
      check (fun th -> can (term_match [] `finite_extension(a,b) (h:A->A)`)
                        (concl th))) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(subfield_generated (k:A ring) {}))
     (ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p}) /\
    ~(ideal_generated (ring_of_integers(subfield_generated k {}))
                      {ring_of_num k p} = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
     `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                      {ring_of_num k p}`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                    {ring_of_num k p} SUBSET
    m INTER ring_carrier(ring_of_integers(subfield_generated k {z}))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `{x | x IN ring_carrier(ring_of_integers
                              (subfield_generated (k:A ring) {})) /\
           I x IN m INTER
                  ring_carrier(ring_of_integers
                                (subfield_generated k {z}))}` THEN
    CONJ_TAC THENL [ALL_TAC; SIMP_TAC[SUBSET; IN_ELIM_THM; I_THM]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; I_THM; IN_INTER] THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      MP_TAC(ISPECL [`subfield_generated (k:A ring) {z}`; `&p:int`]
        RING_OF_INT_IN_RING_OF_INTEGERS) THEN
      REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED] THEN
      UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
      SIMP_TAC[valuation_lies_over];
      MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `ring_of_integers(subfield_generated (k:A ring) {z})` THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_OF_INTEGERS; MAXIMAL_IMP_RING_IDEAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:A->A`; `subfield_generated (k:A ring) {}`;
    `subfield_generated (k:A ring) {z}`;
    `ideal_generated (ring_of_integers(subfield_generated (k:A ring) {}))
                     {ring_of_num k p}`;
    `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) {z}))`]
    NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IMAGE_I;
               CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  SUBGOAL_THEN
   `ramification_index
      (ring_of_integers(subfield_generated (k:A ring) {}),
       ring_of_integers(subfield_generated k {z})) I
      (m INTER ring_carrier(ring_of_integers(subfield_generated k {z}))) =
    p - 1`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {z}`;
                   `m INTER ring_carrier(ring_of_integers
                                          (subfield_generated (k:A ring) {z}))`]
      RAMIFICATION_INDEX_PRIME_SUBFIELD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; MAXIMAL_IMP_RING_IDEAL];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
    SUBGOAL_THEN
     `subfield_generated (subfield_generated (k:A ring) {z}) {} =
      subfield_generated k {}`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN
      REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_0; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {z}`; `z:A`; `p:num`; `p:num`;
                   `1`; `1`] CYCLOTOMIC_FIELD_PRIME_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[EXP_1; MULT_CLAUSES; DIVIDES_ONE] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[PRIME_1]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC
     `m INTER ring_carrier(ring_of_integers(subfield_generated (k:A ring) {z}))`
     o CONJUNCT1) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; IN_INTER] THEN
      REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; RING_OF_INT_SUBFIELD_GENERATED] THEN
      CONJ_TAC THENL
       [UNDISCH_TAC `valuation_lies_over (k:A ring) (v,m) p` THEN
        SIMP_TAC[valuation_lies_over];
        MP_TAC(ISPECL [`subfield_generated (k:A ring) {z}`; `&p:int`]
          RING_OF_INT_IN_RING_OF_INTEGERS) THEN
        REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED]];
      ASM_SIMP_TAC[PHI_PRIME]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p - 1 = 1)` (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?t. t IN group_carrier
              (inertia_group(subfield_generated (k:A ring) {},
                             subfield_generated k {z}) I
                (ring_of_integers(subfield_generated k {z}))
                (m INTER ring_carrier(ring_of_integers
                                       (subfield_generated k {z})))) /\
        ~(t = I)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(x:A->A) IN s /\ ~(s = {x}) ==> ?y. y IN s /\ ~(y = x)`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC
     `inertia_group(subfield_generated (k:A ring) {},
                    subfield_generated k {z}) I
        (ring_of_integers(subfield_generated k {z}))
        (m INTER ring_carrier(ring_of_integers(subfield_generated k {z})))`
     GROUP_ID) THEN
    REWRITE_TAC[CONJUNCT1(CONJUNCT2 INERTIA_GROUP)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:num`; `v:A->bool`; `m:A->bool`;
                 `ring_carrier(subfield_generated (k:A ring) {z})`]
    QBAR_INERTIA_GROUP_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A->A` o MATCH_MP (SET_RULE
   `!(f:(A->A)->(A->A)) s u.
      IMAGE f s = u ==> !y. y IN u ==> ?x. x IN s /\ y = f x`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A->A`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `(g:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      QBAR_INERTIA_GROUP_VALUATION) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->A` o REWRITE_RULE[EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `g:A->A` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`]
      ALGEBRAIC_VALUATION_SUBRING_DECOMPOSITION_INERTIA) THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `~((\x. if x IN ring_carrier(subfield_generated (k:A ring) {z})
           then (g:A->A) x else x) = I)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:A->A) z = z` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_pow k (z:A) p = ring_1 k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_pow k (z:A) (n(g:A->A))` THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_pow k (z:A) 1` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[RING_POW_1]] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `n(g:A->A):num`; `1`]
      RING_POW_EQ_GEN) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:A->A) IN
    group_carrier(galois_group(subfield_generated k {z},k) I)`
  MP_TAC THENL
   [ASM_SIMP_TAC[IN_GALOIS_GROUP_SUBFIELD_GENERATED; IN_SING;
                 NOT_IN_EMPTY] THEN
    ASM_SMT_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; I_THM] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let galois_rep_odd = new_definition
 `galois_rep_odd (k:A ring,l:B ring) (h:A->B) (a:R ring)
                 (r:(B->B)->R^N^N) <=>
        !c. c IN group_carrier(galois_group(k,l) h) /\
            group_mul (galois_group(k,l) h) c c =
            group_id (galois_group(k,l) h) /\
            ~(c = group_id (galois_group(k,l) h))
            ==> ring_matrix_det a (r c) = ring_neg a (ring_1 a)`;;

let GALOIS_REP_DET_CYCLOTOMIC_INVERSE_CONG = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) p n c.
        galois_rep_det_cyclotomic (k,l) h a j r p /\ ~(p = 0) /\
        c IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier l /\ ring_pow l x (p EXP n) = ring_1 l
             ==> c x = ring_inv l x)
        ==> ring_add a (ring_matrix_det a (r c)) (ring_1 a) IN
            ideal_generated a {ring_of_num a (p EXP n)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[galois_rep_det_cyclotomic] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `1 <= p EXP n` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= x <=> ~(x = 0)`; EXP_EQ_0] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `c:B->B`; `p EXP n - 1`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_matrix_det:R ring->R^N^N->R`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
    SUBGOAL_THEN
     `ring_mul l (x:B) (ring_pow l x (p EXP n - 1)) =
      ring_pow l x (1 + (p EXP n - 1))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]; ALL_TAC] THEN
    SUBGOAL_THEN `1 + (p EXP n - 1) = p EXP n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_add a (ring_matrix_det a ((r:(B->B)->R^N^N) c)) (ring_1 a) =
    ring_add a (ring_sub a (ring_matrix_det a (r c))
                           (ring_of_num a (p EXP n - 1)))
               (ring_of_num a (p EXP n))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ring_of_num (a:R ring) (p EXP n) =
                  ring_add a (ring_of_num a (p EXP n - 1)) (ring_1 a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det a ((r:(B->B)->R^N^N) c) IN ring_carrier a`
    MP_TAC THENL [REWRITE_TAC[RING_MATRIX_DET]; ALL_TAC] THEN
    SPEC_TAC(`ring_matrix_det a ((r:(B->B)->R^N^N) c)`,`d:R`) THEN
    REWRITE_TAC[RING_OF_NUM] THEN RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IN_IDEAL_GENERATED_SELF;
                    RING_OF_NUM]]);;

let GALOIS_REP_DET_CYCLOTOMIC_INVERSE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) p c.
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_det_cyclotomic (k,l) h a j r p /\ ~(p = 0) /\
        c IN group_carrier(galois_group(k,l) h) /\
        (!n x. x IN ring_carrier l /\ ring_pow l x (p EXP n) = ring_1 l
               ==> c x = ring_inv l x)
        ==> ring_matrix_det a (r c) = ring_neg a (ring_1 a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_add a (ring_matrix_det a ((r:(B->B)->R^N^N) c)) (ring_1 a) IN
        ideal_pow a j n`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`; `j:R->bool`;
                   `r:(B->B)->R^N^N`; `p:num`; `n:num`; `c:B->B`]
      GALOIS_REP_DET_CYCLOTOMIC_INVERSE_CONG) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(s:R->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    SUBGOAL_THEN `ring_ideal a (j:R->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[proper_ideal]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET; RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    UNDISCH_TAC
     `galois_rep_det_cyclotomic (k:A ring,l:B ring) (h:A->B) a j
        (r:(B->B)->R^N^N) p` THEN
    ASM_SIMP_TAC[galois_rep_det_cyclotomic];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `ring_add a (ring_matrix_det a ((r:(B->B)->R^N^N) c)) (ring_1 a)` o
   MATCH_MP (SET_RULE
   `!s (a:B). INTERS s = {a} ==> !x. (!t. t IN s ==> x IN t) ==> x = a`)) THEN
  ASM_REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN
  SIMP_TAC[RING_ADD_EQ_0; RING_MATRIX_DET; RING_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[RING_NEG_NEG; RING_MATRIX_DET]);;

let GALOIS_REP_DET_CYCLOTOMIC_ODD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) p.
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_det_cyclotomic (k,l) h a j r p /\ ~(p = 0) /\
        (!c n x. c IN group_carrier(galois_group(k,l) h) /\
                 group_mul (galois_group(k,l) h) c c =
                 group_id (galois_group(k,l) h) /\
                 ~(c = group_id (galois_group(k,l) h)) /\
                 x IN ring_carrier l /\ ring_pow l x (p EXP n) = ring_1 l
                 ==> c x = ring_inv l x)
        ==> galois_rep_odd (k,l) h a r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[galois_rep_odd] THEN
  X_GEN_TAC `c:B->B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a:R ring`; `j:R->bool`;
                 `r:(B->B)->R^N^N`; `p:num`; `c:B->B`]
    GALOIS_REP_DET_CYCLOTOMIC_INVERSE) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let GALOIS_REP_DET_CYCLOTOMIC_IMP_ODD = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (a:R ring) j (r:(B->B)->R^N^N) p.
        algebraically_closed_field l /\ ring_char l = 0 /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_det_cyclotomic (k,l) h a j r p /\ ~(p = 0)
        ==> galois_rep_odd (k,l) h a r`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_ODD THEN
  MAP_EVERY EXISTS_TAC [`j:R->bool`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c:B->B`; `n:num`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `c:B->B`; `x:B`;
                 `p EXP n`] GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[EXP_EQ_0]);;

let CYCLOTOMIC_CHARACTER_INVOLUTION = prove
 (`!(k:A ring) n c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        c IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        group_mul (galois_group(subfield_generated k {},k) I) c c =
        group_id (galois_group(subfield_generated k {},k) I) /\
        ~(c = group_id (galois_group(subfield_generated k {},k) I)) /\
        ~(n = 0)
        ==> cyclotomic_character k n c = &n - &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `ring_pow k (z:A) n = ring_1 k` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_order k (z:A) = n`)) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `c:A->A`; `&n - &1:int`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(c:A->A) IN group_carrier
          (galois_group(subfield_generated (k:A ring) {},k) I)` THEN
      SIMP_TAC[IN_GALOIS_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING_CLAUSES; LE_1; IN_ELIM_THM] THEN
    REWRITE_TAC[INT_ARITH `&n - &1:int < &n`] THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`;
                 `k:A ring`; `c:A->A`; `z:A`; `n:num`]
    GALOIS_GROUP_INVOLUTION_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&n - &1:int = &(n - 1)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB; LE_1]; ALL_TAC] THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM] THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC[RING_POW] THEN
  ASM_SIMP_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> SUC(n - 1) = n`]);;
