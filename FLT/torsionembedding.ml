(* ========================================================================= *)
(* Torsion embeddings of a mod-p Galois representation into the Hecke        *)
(* torsion of a Galois module, from Frobenius congruences: the elliptic      *)
(* curve statement (a Boston-Lenstra-Ribet block from                        *)
(* FLT/modcurve_blrblock.ml applied to the mod-p representation of an        *)
(* elliptic curve over Q with integral Weierstrass coefficients).            *)
(* Numeral priority: num, pinned after the needs; prioritize_real at         *)
(* the end and the interface is restored as the last line.                   *)
(* ========================================================================= *)

let torsionembedding_saved_interface = !the_interface;;

needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "Multivariate/gamma.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/sqrt.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/fourier.ml";;
needs "Elliptic/ecgalrep.ml";;
needs "Elliptic/ecgalq.ml";;
needs "Elliptic/ecgalfrob.ml";;
needs "Elliptic/ecoddtame.ml";;
needs "FLT/ecnotions.ml";;
needs "FLT/modcurve_specialization.ml";;
needs "FLT/modcurve_eisannihil.ml";;
needs "FLT/modcurve_blrblock.ml";;
needs "FLT/frobpowerdenseker.ml";;
needs "FLT/complexconj.ml";;

prioritize_num();;

(* ========================================================================= *)
(* General: an irreducible matrix action on the standard free module gives   *)
(* the submodule form of irreducibility on ring_vector_module (only the      *)
(* zero submodule and the whole module are stable).                          *)
(* ========================================================================= *)

let IRREDUCIBLE_MATRIX_ACTION_RING_VECTOR_SUBMODULES = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N).
        irreducible_group_module a G (free_module a {i | i < dimindex(:N)})
          (matrix_action a r)
        ==> !W. submodule a (ring_vector_module a) W /\
                (!g x. g IN group_carrier G /\ x IN W
                       ==> ring_matrix_vector_mul a (r g) x IN W)
                ==> W = {group_id(FST(ring_vector_module a))} \/
                    W = group_carrier(FST(ring_vector_module a))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `W:A^N->bool` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `W = IMAGE (shift_vector:(num->A)->A^N) (IMAGE unshift_vector W)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; SHIFT_VECTOR_UNSHIFT_VECTOR; IMAGE_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (unshift_vector:A^N->num->A) W` o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_submodule] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `ring_vector_module a:(A^N)group#(A->A^N->A^N)` THEN
      ASM_REWRITE_TAC[MODULE_RING_VECTOR_MODULE; MODULE_FREE_MODULE;
                      MODULE_HOMOMORPHISM_UNSHIFT_VECTOR];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IMAGE_CLAUSES] THENL
   [DISJ1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL
     [`a:A ring`; `FST(free_module (a:A ring) {i | i < dimindex(:N)})`;
      `SND(free_module (a:A ring) {i | i < dimindex(:N)})`;
      `FST(ring_vector_module a:(A^N)group#(A->A^N->A^N))`;
      `SND(ring_vector_module a:(A^N)group#(A->A^N->A^N))`;
      `shift_vector:(num->A)->A^N`]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM) THEN
    REWRITE_TAC[PAIR; MODULE_HOMOMORPHISM_SHIFT_VECTOR] THEN
    SIMP_TAC[group_homomorphism];
    DISJ2_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    X_GEN_TAC `x:A^N` THEN
    REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE];
      DISCH_TAC THEN EXISTS_TAC `unshift_vector(x:A^N)` THEN
      ASM_SIMP_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR;
          UNSHIFT_VECTOR_IN_FREE_MODULE]]]);;

(* ========================================================================= *)
(* An irreducible odd 2-dimensional representation of the absolute Galois    *)
(* group of Q over a field of characteristic not 2 is absolutely             *)
(* irreducible (the eigenvalues +1 and -1 of complex conjugation).           *)
(* ========================================================================= *)

let GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_IRREDUCIBLE_OF_ODD = prove
 (`!(K:A ring) (a:R ring) (r:(A->A)->R^2^2).
        algebraically_closed_field K /\ ring_char K = 0 /\
        algebraic_extension(subfield_generated K {},K) I /\
        field a /\ ~(ring_of_num a 2 = ring_0 a) /\
        group_homomorphism
         (galois_group(subfield_generated K {},K) I,
          general_linear_group a) r /\
        galois_rep_irreducible (subfield_generated K {},K) I a r /\
        galois_rep_odd (subfield_generated K {},K) I a r
        ==> galois_rep_absolutely_irreducible
              (subfield_generated K {},K) I a r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `K:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `e:A->complex`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC FRD_GALOIS_REP_ABSOLUTELY_IRREDUCIBLE THEN
  EXISTS_TAC `c:A->A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_char(a:R ring) = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ring_of_num (a:R ring) 2 = ring_0 a)` THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (a:R ring) ((r:(A->A)->R^2^2) c) =
    ring_neg a (ring_1 a)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [galois_rep_odd]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QGD_MAT2_INVOLUTION_TRACE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
    UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated K {},K) I,
        general_linear_group (a:R ring)) (r:(A->A)->R^2^2)` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`c:A->A`; `c:A->A`]
      (last(CONJUNCTS th))) THEN MP_TAC(el 1 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ========================================================================= *)
(* General: a Galois-equivariant injective embedding of the coordinate       *)
(* vectors (char p) gives an equivariant injective homomorphism from the     *)
(* p-torsion subgroup of the curve (via the torsion basis coordinates).      *)
(* ========================================================================= *)

let EC_TORSION_EMBEDDING_OF_VECTOR_EMBEDDING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) a1 a2 a3 a4 a6 n P Q (c:C ring)
    (G:D group) (emb:C^2->D) (act:(B->B)->D->D).
        field k /\ field l /\ ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ ~(n = 0) /\
        ec_torsion_basis (l,h a1,h a2,h a3,h a4,h a6) n (P,Q) /\
        ring_char c = n /\
        group_homomorphism(FST(ring_vector_module c),G) emb /\
        (!x y. ring_vector c x /\ ring_vector c y /\ emb x = emb y
               ==> x = y) /\
        (!g x. g IN group_carrier(galois_group(k,l) h) /\ ring_vector c x
               ==> emb(ring_matrix_vector_mul c
                        (ring_matrix_map (ring_of_int c)
                          (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) n (P,Q)
                             g)) x) =
                   act g (emb x))
        ==> ?iota.
              group_homomorphism
               (subgroup_generated (ec_group(l,h a1,h a2,h a3,h a4,h a6))
                  (ec_tors(l,h a1,h a2,h a3,h a4,h a6) n),G) iota /\
              (!R S. R IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) n /\
                     S IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) n /\
                     iota R = iota S
                     ==> R = S) /\
              (!g R. g IN group_carrier(galois_group(k,l) h) /\
                     R IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) n
                     ==> iota(ec_map g R) = act g (iota R)) /\
              (!R. R IN ec_tors(l,h a1,h a2,h a3,h a4,h a6) n
                   ==> ?x. ring_vector c x /\ iota R = emb x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_vector_module; FST]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`] EC_TORS_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!R. R IN ec_tors(l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
        ==> R IN group_carrier(ec_group(l,h a1,h a2,h a3,h a4,h a6))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `cd = ec_torsion_coords (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n
                     (P,Q)` THEN
  ABBREV_TAC `v = \R:(B#B)option. (lambda i. ring_of_num (c:C ring)
                     (if i = 1 then FST(cd R) else SND(cd R))):C^2` THEN
  EXISTS_TAC `\R:(B#B)option. (emb:C^2->D) (v R)` THEN
  SUBGOAL_THEN `!R:(B#B)option. ring_vector (c:C ring) (v R:C^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN SIMP_TAC[ring_vector; LAMBDA_BETA; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R S:(B#B)option. v R:C^2 = v S <=>
                      FST(cd R) MOD n = FST(cd S) MOD n /\
                      SND(cd R) MOD n = SND(cd S) MOD n`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "v" THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2] THEN
    REWRITE_TAC[ARITH_RULE `~(2 = 1)`] THEN
    ASM_REWRITE_TAC[RING_OF_NUM_EQ; CONG];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    REWRITE_TAC[SUBGROUP_GENERATED] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
      check (fun th -> can (term_match [] `group_homomorphism
        (ring_vector_group (c:C ring),(G:D group)) (emb:C^2->D)`) (concl th)))
      THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
      ASM_REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM];
      MAP_EVERY X_GEN_TAC [`R:(B#B)option`; `S:(B#B)option`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(v:(B#B)option->C^2)
        (group_mul (ec_group(l,(h:A->B) a1,h a2,h a3,h a4,h a6)) R S) =
        group_mul (ring_vector_group c) (v R) (v S)`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                 `Q:(B#B)option`;
                       `R:(B#B)option`; `S:(B#B)option`; `1`; `1`]
          GRC_COORDS_LINEAR) THEN
        ASM_SIMP_TAC[GROUP_POW_1; MULT_CLAUSES] THEN DISCH_TAC THEN
        EXPAND_TAC "v" THEN ASM_REWRITE_TAC[RING_VECTOR_GROUP] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2] THEN
        REWRITE_TAC[ARITH_RULE `~(2 = 1)`] THEN
        UNDISCH_TAC `ring_char (c:C ring) = n` THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM_MOD; RING_OF_NUM_ADD];
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_VECTOR_GROUP; IN_ELIM_THM]]];
    MAP_EVERY X_GEN_TAC [`R:(B#B)option`; `S:(B#B)option`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:(B#B)option->C^2) R = v S` MP_TAC THENL
     [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                   `Q:(B#B)option`] EC_TORSION_COORDS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      MP_TAC(SPEC `R:(B#B)option` th) THEN
      MP_TAC(SPEC `S:(B#B)option` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "s"))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "r"))) THEN
    ASM_SIMP_TAC[MOD_LT] THEN STRIP_TAC THEN
    REMOVE_THEN "r" SUBST1_TAC THEN REMOVE_THEN "s" SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:B->B`; `R:(B#B)option`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(v:(B#B)option->C^2) (ec_map (g:B->B) R) =
      ring_matrix_vector_mul c
       (ring_matrix_map (ring_of_int c)
         (ec_galois_rep (l,(h:A->B) a1,h a2,h a3,h a4,h a6) n (P,Q) g))
       (v R)`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `n:num`; `P:(B#B)option`;
                     `Q:(B#B)option`; `P:(B#B)option`; `Q:(B#B)option`;
                     `ec_map (g:B->B)`; `R:(B#B)option`] GRC_COORDS_MAP) THEN
      ASM_SIMP_TAC[GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM;
                   GSYM group_endomorphism] THEN
      DISCH_TAC THEN EXPAND_TAC "v" THEN
      ASM_REWRITE_TAC[ec_galois_rep; ring_mat2; ring_matrix_map;
                      ring_matrix_vector_mul] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[ARITH_RULE `~(2 = 1)`] THEN
      ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_OF_NUM; RING_OF_INT_OF_NUM;
                   LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      UNDISCH_TAC `ring_char (c:C ring) = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RING_OF_NUM_MOD; RING_OF_NUM_ADD; RING_OF_NUM_MUL];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN EXISTS_TAC `(v:(B#B)option->C^2) R` THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* K is an algebraic closure of Q (char 0, galois_extension over the prime   *)
(* field); the Hecke algebra hecke_alg acts on (G,e) commuting with the      *)
(* Galois action act; m is a maximal ideal over p, the congruences           *)
(* T_l = a_l(E) mod m hold outside the finite set s, a finite Galois         *)
(* subfield fixes the Hecke torsion, and that torsion is nonzero.            *)
(* ========================================================================= *)

let EXISTS_TORSION_EMBEDDING_OF_CONGRUENCES = prove
 (`!(K:A ring) (G:B group) (e:((num->num)->int)->B->B) (act:(A->A)->B->B)
    N p A1 A2 A3 A4 A6 (m:((num->num)->int)->bool) (s:num->bool).
        algebraically_closed_field K /\ ring_char K = 0 /\
        galois_extension(subfield_generated K {},K) I /\
        group_module hecke_alg
          (galois_group(subfield_generated K {},K) I) (G,e) act /\
        ~(N = 0) /\ prime p /\ ~(p = 2) /\
        torsion_frobenius_quadratic (subfield_generated K {},K) I N p
          (G,e) act /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible K (A1,A2,A3,A4,A6) p /\
        maximal_ideal hecke_alg m /\ ring_of_num hecke_alg p IN m /\
        FINITE s /\
        (!l. prime l /\ ~(l IN s) /\ ec_good_prime_for (A1,A2,A3,A4,A6) l
             ==> ring_sub hecke_alg (hecke_gen l)
                   (ring_of_int hecke_alg (ec_ap (A1,A2,A3,A4,A6) l)) IN m) /\
        (?F0. F0 IN finite_galois_subfields
                    (subfield_generated K {},K) I /\
             !g. g IN group_carrier
                        (galois_group(subfield_generated K {},K) I) /\
                 (!x. x IN F0 ==> g x = x)
                 ==> !y. y IN hecke_torsion (G,e) m ==> act g y = y) /\
        ~(hecke_torsion (G,e) m = {group_id G})
        ==> ?iota.
              group_homomorphism
               (subgroup_generated
                 (ec_group(K,ring_of_int K A1,ring_of_int K A2,
                           ring_of_int K A3,ring_of_int K A4,
                           ring_of_int K A6))
                 (ec_tors(K,ring_of_int K A1,ring_of_int K A2,
                          ring_of_int K A3,ring_of_int K A4,
                          ring_of_int K A6) p),G) iota /\
              (!R S. R IN ec_tors(K,ring_of_int K A1,ring_of_int K A2,
                                  ring_of_int K A3,ring_of_int K A4,
                                  ring_of_int K A6) p /\
                     S IN ec_tors(K,ring_of_int K A1,ring_of_int K A2,
                                  ring_of_int K A3,ring_of_int K A4,
                                  ring_of_int K A6) p /\
                     iota R = iota S
                     ==> R = S) /\
              (!g R. g IN group_carrier
                            (galois_group(subfield_generated K {},K)
                               I) /\
                     R IN ec_tors(K,ring_of_int K A1,ring_of_int K A2,
                                  ring_of_int K A3,ring_of_int K A4,
                                  ring_of_int K A6) p
                     ==> iota(ec_map g R) = act g (iota R)) /\
              (!R. R IN ec_tors(K,ring_of_int K A1,ring_of_int K A2,
                                ring_of_int K A3,ring_of_int K A4,
                                ring_of_int K A6) p
                   ==> iota R IN hecke_torsion (G,e) m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`]
     GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`K:A ring`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`]
     EC_TORSION_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  SUBGOAL_THEN `ring_ideal hecke_alg (m:((num->num)->int)->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field (quotient_ring hecke_alg (m:((num->num)->int)->bool))`
      ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (quotient_ring hecke_alg (m:((num->num)->int)->bool))
      = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`; `p:num`]
      RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `prime p`)) THEN
    REWRITE_TAC[prime] THEN
    ASM_SMT_TAC[RING_CHAR_EQ_1; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(integer_mod_ring p,(quotient_ring hecke_alg
      (m:((num->num)->int)->bool)))
                  (ring_of_int (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((galois_group(subfield_generated (K:A ring) {},K)
     I),general_linear_group(integer_mod_ring p)) (ec_galois_rep
       (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
       `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                   `P:(A#A)option`; `Q:(A#A)option`]
      EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated (K:A ring) {},K) I
     (integer_mod_ring p) (ec_galois_rep (K,ring_of_int K
       A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_OF_IRREDUCIBLE_OF_ODD THEN
    ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION; FIELD_INTEGER_MOD_RING;
                 RING_OF_NUM_EQ_0; INTEGER_MOD_RING_CHAR] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
      MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
          `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                     `P:(A#A)option`; `Q:(A#A)option`]
        EC_GALOIS_IRREDUCIBLE_REP) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `ec_mod_rep_irreducible (K:A ring) (A1,A2,A3,A4,A6) p` THEN
      REWRITE_TAC[ec_mod_rep_irreducible];
      MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
          `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                     `P:(A#A)option`; `Q:(A#A)option`] EC_GALOIS_REP_ODD) THEN
      ASM_REWRITE_TAC[I_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism((galois_group(subfield_generated (K:A ring) {},K)
     I),general_linear_group (quotient_ring hecke_alg
       (m:((num->num)->int)->bool))) (\g:A->A. ring_matrix_map (ring_of_int
       (quotient_ring hecke_alg (m:((num->num)->int)->bool))) ((ec_galois_rep
       (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `integer_mod_ring p` THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!W. submodule (quotient_ring hecke_alg (m:((num->num)->int)->bool))
       (ring_vector_module (quotient_ring hecke_alg
       (m:((num->num)->int)->bool))) W /\
        (!g x. g IN group_carrier (galois_group(subfield_generated (K:A ring)
            {},K) I) /\ x IN W
               ==> ring_matrix_vector_mul (quotient_ring hecke_alg
                   (m:((num->num)->int)->bool)) ((\g:A->A. ring_matrix_map
                   (ring_of_int (quotient_ring hecke_alg
                   (m:((num->num)->int)->bool))) ((ec_galois_rep (K,ring_of_int
                   K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g)) g) x IN W)
        ==> W = {group_id(FST(ring_vector_module (quotient_ring hecke_alg
            (m:((num->num)->int)->bool))))} \/
            W = group_carrier(FST(ring_vector_module (quotient_ring hecke_alg
                (m:((num->num)->int)->bool))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IRREDUCIBLE_MATRIX_ACTION_RING_VECTOR_SUBMODULES THEN
    REWRITE_TAC[GSYM galois_rep_irreducible; DIMINDEX_2] THEN
    REWRITE_TAC[GSYM DIMINDEX_2] THEN
    MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_IMP_IRREDUCIBLE THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_BASE_CHANGE THEN
    EXISTS_TAC `integer_mod_ring p` THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; FIELD_INTEGER_MOD_RING; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPEC `K:A ring` QBAR_COMPLEX_CONJUGATION) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `ce:A->complex`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `c:A->A`]
    EC_GALOIS_REP_INVOLUTION_TRACE) THEN
  ASM_REWRITE_TAC[I_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `s' = (s:num->bool) UNION {l | l <= N * p} UNION
                   {l | &l <= abs(ec_disc(integer_ring,A1,A2,A3,A4,A6))}` THEN
  SUBGOAL_THEN `FINITE(s':num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s'" THEN ASM_REWRITE_TAC[FINITE_UNION; FINITE_NUMSEG_LE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{l:num | l <=
        num_of_int(abs(ec_disc(integer_ring,A1,A2,A3,A4,A6)))}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN s') ==> ~(l divides N * p) /\
        ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(l = p) /\
        ~(l IN s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN EXPAND_TAC "s'" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; NOT_LE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `N * p < (p:num)` THEN REWRITE_TAC[NOT_LT] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `(p:num) = 1 * p`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. ring_of_int (quotient_ring hecke_alg
      (m:((num->num)->int)->bool)) (x rem &p) = ring_of_int (quotient_ring
      hecke_alg (m:((num->num)->int)->bool)) x`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) o
      (fun th -> [SYM th]) o
      check (fun th -> concl th = `ring_char (quotient_ring hecke_alg
          (m:((num->num)->int)->bool)) = p`)) THEN
    REWRITE_TAC[RING_OF_INT_REM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(hecke_alg,(quotient_ring hecke_alg
      (m:((num->num)->int)->bool)))
                  (ring_coset hecke_alg (m:((num->num)->int)->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v w f. prime l /\ ~(l IN s') /\ valuation_lies_over K (v,w) l /\
              is_frobenius_at (subfield_generated (K:A ring) {},K) I
                  (v,w) l f
              ==> ring_coset hecke_alg m (hecke_gen l) =
                  ring_matrix_trace (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool)) ((\g:A->A. ring_matrix_map
                      (ring_of_int (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool))) ((ec_galois_rep
                      (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
                      A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g)) f) /\
                  ring_coset hecke_alg m (ring_of_num hecke_alg l) =
                  ring_matrix_det (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool)) ((\g:A->A. ring_matrix_map
                      (ring_of_int (quotient_ring hecke_alg
                      (m:((num->num)->int)->bool))) ((ec_galois_rep
                      (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
                      A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g)) f)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~((l:num) divides N * p) /\
      ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
      ~(l = p) /\ ~(l IN (s:num->bool))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:A->A) IN group_carrier (galois_group(subfield_generated
        (K:A ring) {},K) I)` ASSUME_TAC THENL
     [UNDISCH_TAC `is_frobenius_at (subfield_generated (K:A ring) {},K)
         I (v:A->bool,w:A->bool) l
                     (f:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `l:num`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `v:A->bool`; `w:A->bool`; `f:A->A`]
      EC_GALOIS_REP_FROBENIUS) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; DIVIDES_PRIME_PRIME] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix (integer_mod_ring p) ((ec_galois_rep
        (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (f:A->A))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP] THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`;
                     `hecke_gen l`;
                     `ring_of_int hecke_alg (ec_ap(A1,A2,A3,A4,A6) l)`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_OF_INT; ec_good_prime_for] THEN DISCH_TAC THEN
      FIRST_ASSUM(REWRITE_TAC o
        (fun th -> [MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
        check (fun th -> rator(concl th) = `ring_homomorphism
          (hecke_alg,(quotient_ring hecke_alg (m:((num->num)->int)->bool)))`))
              THEN
      ASM_SIMP_TAC[ec_ap; ec_trace; CARD_INTEGER_MOD_RING; PRIME_IMP_NZ] THEN
      MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`;
                     `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                         A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (f:A->A)`] RING_MATRIX_TRACE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(REWRITE_TAC o
        (fun th -> [GSYM RING_OF_INT_OF_NUM;
                    MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) o
        check (fun th -> rator(concl th) = `ring_homomorphism
          (hecke_alg,(quotient_ring hecke_alg (m:((num->num)->int)->bool)))`))
              THEN
      MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
          (m:((num->num)->int)->bool))`;
                     `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                         A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (f:A->A)`] RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_FINITE_LEVEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ]; ALL_TAC] THEN
  REWRITE_TAC[galois_rep_finite_level; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`; `K:A
      ring`; `s0:A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`; `K:A
      ring`; `e1:A->bool`; `F0:A->bool`]
    FINITE_GALOIS_SUBFIELDS_UPPER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frobenius_power_dense K s'
     {g | g IN group_carrier (galois_group(subfield_generated (K:A ring)
         {},K) I) /\
          ring_matrix_map (ring_of_int (quotient_ring hecke_alg
              (m:((num->num)->int)->bool))) ((ec_galois_rep (K,ring_of_int K
              A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g) =
          group_id(general_linear_group (quotient_ring hecke_alg
              (m:((num->num)->int)->bool))) /\
          !y. y IN hecke_torsion (G:B group,e:((num->num)->int)->B->B) m
              ==> (act:(A->A)->B->B) g y = y}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FROBENIUS_POWER_DENSE_OF_LE_KER THEN
    EXISTS_TAC `e2:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:A->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(!x:A. x IN s0 ==> g x = x) /\ (!x:A. x IN F0 ==> g x = x)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`!x:A. x IN e2 ==> (g:A->A) x = x`; `(s0:A->bool) SUBSET e1`;
        `(e1:A->bool) SUBSET e2`; `(F0:A->bool) SUBSET e2`] THEN
      SET_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
           A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (g:A->A) =
     group_id(general_linear_group(integer_mod_ring p))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (quotient_ring hecke_alg (m:((num->num)->int)->bool))
       (ring_matrix_map (ring_of_int (quotient_ring hecke_alg
       (m:((num->num)->int)->bool))) ((ec_galois_rep (K,ring_of_int K
       A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (c:A->A)))
      (ring_matrix_map (ring_of_int (quotient_ring hecke_alg
          (m:((num->num)->int)->bool))) ((ec_galois_rep (K,ring_of_int K
          A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) c)) = ring_matrix_1 (quotient_ring hecke_alg
     (m:((num->num)->int)->bool))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism((galois_group(subfield_generated (K:A ring)
       {},K) I),general_linear_group (quotient_ring hecke_alg
       (m:((num->num)->int)->bool))) (\g:A->A. ring_matrix_map (ring_of_int
       (quotient_ring hecke_alg (m:((num->num)->int)->bool))) ((ec_galois_rep
       (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g))` THEN
    REWRITE_TAC[group_homomorphism; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`c:A->A`; `c:A->A`]
      (last(CONJUNCTS th))) THEN MP_TAC(el 1 (CONJUNCTS th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (quotient_ring hecke_alg (m:((num->num)->int)->bool))
       (ring_matrix_map (ring_of_int (quotient_ring hecke_alg
       (m:((num->num)->int)->bool))) ((ec_galois_rep (K,ring_of_int K
       A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (c:A->A))) =
    ring_neg (quotient_ring hecke_alg (m:((num->num)->int)->bool)) (ring_1
        (quotient_ring hecke_alg (m:((num->num)->int)->bool)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix (integer_mod_ring p) ((ec_galois_rep
       (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (c:A->A))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
        (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
        (m:((num->num)->int)->bool))`;
                   `(ec_galois_rep (K,ring_of_int K A1,ring_of_int K
                       A2,ring_of_int K A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) (c:A->A)`] RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
        (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
        (m:((num->num)->int)->bool))`]
      RING_HOMOMORPHISM_NEG) THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `(quotient_ring hecke_alg
        (m:((num->num)->int)->bool))`; `ring_of_int (quotient_ring hecke_alg
        (m:((num->num)->int)->bool))`]
      RING_HOMOMORPHISM_1) THEN
    ASM_SIMP_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (quotient_ring hecke_alg
      (m:((num->num)->int)->bool)) 2 = ring_0 (quotient_ring hecke_alg
      (m:((num->num)->int)->bool)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
    ASM_SMT_TAC[DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l:num. prime l /\ ~(l IN s') ==> ~(l divides (N:num) * p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!l. prime l /\ ~(l IN s') ==> ~(l divides N * p) /\
          ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\ ~(l = p) /\
          ~(l IN s)` THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:A ring`; `G:B group`; `e:((num->num)->int)->B->B`;
                 `act:(A->A)->B->B`; `N:num`; `p:num`;
                 `m:((num->num)->int)->bool`; `(\g:A->A. ring_matrix_map
                     (ring_of_int (quotient_ring hecke_alg
                     (m:((num->num)->int)->bool))) ((ec_galois_rep
                     (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K
                     A3,ring_of_int K A4,
 ring_of_int K A6) p (P,Q)) g))`; `s':num->bool`;
                 `c:A->A`]
    EXISTS_BLR_BLOCK_OF_FROBENIUS_QUADRATIC_OF_DENSE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `emb:(((num->num)->int)->bool)^2->B`
    (STRIP_ASSUME_TAC o BETA_RULE)) THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
 `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`; `p:num`;
                 `P:(A#A)option`; `Q:(A#A)option`; `(quotient_ring hecke_alg
                     (m:((num->num)->int)->bool))`; `G:B group`;
                 `emb:(((num->num)->int)->bool)^2->B`; `act:(A->A)->B->B`]
    EC_TORSION_EMBEDDING_OF_VECTOR_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[I_THM]; ALL_TAC] THEN
  REWRITE_TAC[I_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `iota:(A#A)option->B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `R:(A#A)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:(A#A)option`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(((num->num)->int)->bool)^2`
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

prioritize_real();;

the_interface := torsionembedding_saved_interface;;
