(* ========================================================================= *)
(* Galois representations and deformation conditions: bridges between        *)
(* galrep.ml's notions and the deformation conditions (deformationdet.ml,    *)
(* defcondition.ml), so that the deformation theory cites galrep's           *)
(* predicates through its existing interface and no parallel notion appears. *)
(* A matrix representation r: G -> GL_N(a) acts on the free module a^N by    *)
(* matrix_action a r (matrixdeformations.ml), and the determinant of that    *)
(* action is the matrix determinant (MODULE_DET_MATRIX_ACTION), so           *)
(* fixed_determinant G N delta (a,h,p) (matrix_action a r), det = h o delta, *)
(* is the matrix statement (FIXED_DETERMINANT_MATRIX_ACTION). For a Galois   *)
(* group G = galois_group(k,l) h and a character delta into a ring l0 that   *)
(* is cyclotomic (delta(g) - b is in (p^n) whenever g acts on the p^n-th     *)
(* roots of unity of l as x |-> x^b), a fixed determinant h o delta makes    *)
(* r's determinant cyclotomic in the sense of galrep's                       *)
(* galois_rep_det_cyclotomic                                                 *)
(* (FIXED_DETERMINANT_IMP_GALOIS_REP_DET_CYCLOTOMIC), and conversely when p  *)
(* is nilpotent in a and l is a domain with elements of every order p^n      *)
(* (GALOIS_REP_DET_CYCLOTOMIC_IMP_FIXED_DETERMINANT: both det r(g) and       *)
(* h(delta g) are chi_{p^N}(g) for p^N = 0). For an adic representation this *)
(* is the fixed determinant of every finite-level reduction mod j^(m+1),     *)
(* with the structure map ring_coset a (j^(m+1)) o h                         *)
(* (GALOIS_REP_DET_CYCLOTOMIC_FIXED_DETERMINANT_QUOTIENTS), and conversely   *)
(* over a local Noetherian ring                                              *)
(* (FIXED_DETERMINANT_QUOTIENTS_IMP_GALOIS_REP_DET_CYCLOTOMIC, by            *)
(* GALOIS_REP_DET_CYCLOTOMIC_QUOTIENTS). The l-adic cyclotomic character is  *)
(* such a delta into Z_p (LADIC_CYCLOTOMIC_CHARACTER_CONGRUENCE), so for a   *)
(* Z_p-algebra a the finite-level reductions of an adic representation with  *)
(* cyclotomic determinant have fixed determinant chi_p                       *)
(* (LADIC_CYCLOTOMIC_CHARACTER_FIXED_DETERMINANT_QUOTIENTS),                 *)
(* fixed_determinant with the cyclotomic character.                          *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 8 theorems of this file are kept.    *)

needs "FLT/galrep.ml";;
needs "FLT/deformationdet.ml";;

(* ------------------------------------------------------------------------- *)
(* Determinants of matrix actions. The matrix of matrix_action a r g in the  *)
(* standard basis of free_module a {i | i < N} is the transpose of r(g) with *)
(* indices shifted by one (MATRIX_ACTION_COMPONENT, RING_SUM_DELTA), so      *)
(* MODULE_DET_FREE_MODULE, RING_DET_TRANSP and RING_DET_REINDEX give the     *)
(* matrix determinant (MODULE_DET_MATRIX_ACTION), and fixed_determinant for  *)
(* matrix_action a r is the condition det r(g) = h(delta g) on G             *)
(* (FIXED_DETERMINANT_MATRIX_ACTION).                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_DET_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N) g.
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism(G,general_linear_group a) r /\
        g IN group_carrier G
        ==> module_det a (free_module a {i | i < dimindex(:N)})
              (matrix_action a r g) =
            ring_matrix_det a (r g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a ((r:H->A^N^N) g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism a
     (free_module a {i | i < dimindex(:N)},
      free_module a {i | i < dimindex(:N)})
     (matrix_action (a:A ring) (r:H->A^N^N) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_MATRIX_ACTION) THEN
    REWRITE_TAC[group_module] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULE_DET_FREE_MODULE; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_det a {i | i < dimindex(:N)}
                (\i j. ((r:H->A^N^N) g)$(j + 1)$(i + 1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MATRIX_ACTION_COMPONENT] THEN
    REWRITE_TAC[free_module_basis; RESTRICTION; IN_ELIM_THM] THEN
    SUBGOAL_THEN `((r:H->A^N^N) g)$(j + 1)$(i + 1) IN ring_carrier a`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix a ((r:H->A^N^N) g)` THEN
      REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_sum a (1..dimindex(:N))
                  (\l. if l = i + 1 then ((r:H->A^N^N) g)$(j + 1)$(i + 1)
                       else ring_0 a)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `l:num` THEN
      REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
      SUBGOAL_THEN `l - 1 < dimindex(:N) /\ (l - 1 = i <=> l = i + 1)`
      (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID] THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN
      UNDISCH_TAC `ring_matrix a ((r:H->A^N^N) g)` THEN
      REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      ASM_REWRITE_TAC[RING_SUM_DELTA; IN_NUMSEG] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `{i:num | i < dimindex(:N)}`;
                 `\i j. ((r:H->A^N^N) g)$(i + 1)$(j + 1)`] RING_DET_TRANSP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_matrix_det] THEN
  MP_TAC(ISPECL [`a:A ring`; `\i:num. i + 1`; `{i:num | i < dimindex(:N)}`;
                 `\i j. ((r:H->A^N^N) g)$i$j`] RING_DET_REINDEX) THEN
  ANTS_TAC THENL [REWRITE_TAC[FINITE_NUMSEG_LT] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_NUMSEG] THEN
  X_GEN_TAC `x:num` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:num` STRIP_ASSUME_TAC) THEN ASM_ARITH_TAC;
    STRIP_TAC THEN EXISTS_TAC `x - 1` THEN ASM_ARITH_TAC]);;

let FIXED_DETERMINANT_MATRIX_ACTION = prove
 (`!(G:H group) (delta:H->L) (a:A ring) (h:L->A) (p:A->K) (r:H->A^N^N).
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism(G,general_linear_group a) r
        ==> (fixed_determinant G (dimindex(:N)) delta (a,h,p)
               (matrix_action a r) <=>
             !g. g IN group_carrier G
                 ==> ring_matrix_det a (r g) = h(delta g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fixed_determinant] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `g:H` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:H`) THEN
  MP_TAC(ISPECL [`a:A ring`; `G:H group`; `r:H->A^N^N`; `g:H`]
    MODULE_DET_MATRIX_ACTION) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Fixed cyclotomic determinant against galois_rep_det_cyclotomic. delta is  *)
(* cyclotomic in l0 when delta(g) - b is in the ideal (p^n) of l0 whenever g *)
(* acts on the p^n-th roots of unity of l as x |-> x^b, as the l-adic        *)
(* cyclotomic character does in Z_p. If det r = h o delta then det r(g) - b  *)
(* = h(delta(g) - b) lies in (p^n) of a                                      *)
(* (FIXED_DETERMINANT_IMP_GALOIS_REP_DET_CYCLOTOMIC,                         *)
(* RING_DIVIDES_HOMOMORPHIC_IMAGE). If p^N = 0 in a, take b = chi_{p^N}(g)   *)
(* (CYCLOTOMIC_CHARACTER): det r(g) - b and h(delta g) - b both lie in (p^N) *)
(* = {0} (GALOIS_REP_DET_CYCLOTOMIC_IMP_FIXED_DETERMINANT). An adic          *)
(* representation with cyclotomic determinant has reductions mod j^(m+1)     *)
(* with cyclotomic determinant (GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE), in   *)
(* which p is nilpotent, so every finite-level reduction has fixed           *)
(* determinant ring_coset o h o delta                                        *)
(* (GALOIS_REP_DET_CYCLOTOMIC_FIXED_DETERMINANT_QUOTIENTS, the form at each  *)
(* Artinian quotient); conversely fixed determinants at all reductions give  *)
(* a cyclotomic determinant over a local Noetherian ring                     *)
(* (FIXED_DETERMINANT_QUOTIENTS_IMP_GALOIS_REP_DET_CYCLOTOMIC).              *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_DET_CYCLOTOMIC_IMP_FIXED_DETERMINANT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (l0:L ring) (delta:(B->B)->L)
    (a:R ring) j (hh:L->R) (pr:R->K) (r:(B->B)->R^N^N) p.
        integral_domain l /\ prime p /\
        (!n. ?z. z IN ring_carrier l /\ ring_order l z = p EXP n) /\
        ~(ring_1 a = ring_0 a) /\ ring_homomorphism(l0,a) hh /\
        (?N. ring_pow a (ring_of_num a p) N = ring_0 a) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> delta g IN ring_carrier l0) /\
        (!n g b. g IN group_carrier(galois_group(k,l) h) /\
                 (!x. x IN ring_carrier l /\
                      ring_pow l x (p EXP n) = ring_1 l
                      ==> g x = ring_pow l x b)
                 ==> ring_sub l0 (delta g) (ring_of_num l0 b) IN
                     ideal_generated l0 {ring_of_num l0 (p EXP n)}) /\
        galois_rep_det_cyclotomic (k,l) h a j r p
        ==> fixed_determinant (galois_group(k,l) h) (dimindex(:N)) delta
              (a,hh,pr) (matrix_action a r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FIXED_DETERMINANT_MATRIX_ACTION] THEN
  X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC o SPEC `N:num` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_order:B ring->B->num`)) (concl th))) THEN
  SUBGOAL_THEN `~(p EXP N = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `p EXP N`; `z:B`; `g:B->B`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ideal_generated a {ring_of_num a (p EXP N)} = {ring_0(a:R ring)}`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EXP; IDEAL_GENERATED_0]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ring_of_num (a:R ring)
                (num_of_int(cyclotomic_character l (p EXP N) (g:B->B)))` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `galois_rep_det_cyclotomic (k:A ring,l:B ring) (h:A->B) a j
        (r:(B->B)->R^N^N) p` THEN
    REWRITE_TAC[galois_rep_det_cyclotomic] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`N:num`; `g:B->B`;
      `num_of_int(cyclotomic_character l (p EXP N) (g:B->B))`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    SIMP_TAC[RING_SUB_EQ_0; RING_MATRIX_DET; RING_OF_NUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`N:num`; `g:B->B`;
    `num_of_int(cyclotomic_character l (p EXP N) (g:B->B))`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `delta:(B->B)->L`)) (concl th) &&
      can (find_term ((=) `ideal_generated:L ring->(L->bool)->L->bool`))
          (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(hh:L->R) (delta(g:B->B)) IN ring_carrier a` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a ((hh:L->R) (delta(g:B->B)))
      (ring_of_num a (num_of_int(cyclotomic_character l (p EXP N) g))) =
    ring_0 a`
  MP_TAC THENL
   [REWRITE_TAC[GSYM IN_SING] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) &&
        can (find_term ((=) `ideal_generated:R ring->(R->bool)->R->bool`))
            (lhs(concl th)))) THEN
    MP_TAC(ISPECL [`l0:L ring`; `a:R ring`; `hh:L->R`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`l0:L ring`; `a:R ring`; `hh:L->R`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_OF_NUM]) THEN
    MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `l0:L ring` THEN ASM_REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (rand o rand) IN_IDEAL_GENERATED_SING_EQ o snd) THEN
    REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_OF_NUM] THEN MESON_TAC[]]);;

let GALOIS_REP_DET_CYCLOTOMIC_FIXED_DETERMINANT_QUOTIENTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (l0:L ring) (delta:(B->B)->L)
    (a:R ring) j (hh:L->R) (pr:(R->bool)->K) (r:(B->B)->R^N^N) p.
        integral_domain l /\ prime p /\
        (!n. ?z. z IN ring_carrier l /\ ring_order l z = p EXP n) /\
        ring_homomorphism(l0,a) hh /\ proper_ideal a j /\
        group_homomorphism(galois_group(k,l) h,general_linear_group a) r /\
        (!g. g IN group_carrier(galois_group(k,l) h)
             ==> delta g IN ring_carrier l0) /\
        (!n g b. g IN group_carrier(galois_group(k,l) h) /\
                 (!x. x IN ring_carrier l /\
                      ring_pow l x (p EXP n) = ring_1 l
                      ==> g x = ring_pow l x b)
                 ==> ring_sub l0 (delta g) (ring_of_num l0 b) IN
                     ideal_generated l0 {ring_of_num l0 (p EXP n)}) /\
        galois_rep_det_cyclotomic (k,l) h a j r p
        ==> !m. fixed_determinant (galois_group(k,l) h) (dimindex(:N)) delta
                  (quotient_ring a (ideal_pow a j (m + 1)),
                   ring_coset a (ideal_pow a j (m + 1)) o hh,pr)
                  (matrix_action (quotient_ring a (ideal_pow a j (m + 1)))
                     (\g. ring_matrix_map
                            (ring_coset a (ideal_pow a j (m + 1))) (r g)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN `ring_ideal a (j:R->bool) /\ j SUBSET ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[proper_ideal; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(a,quotient_ring a (ideal_pow a j (m + 1)))
      (ring_coset a (ideal_pow a (j:R->bool) (m + 1)))`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_IMP_FIXED_DETERMINANT THEN
  MAP_EVERY EXISTS_TAC
   [`l0:L ring`;
    `IMAGE (ring_coset a (ideal_pow a (j:R->bool) (m + 1))) j`; `p:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_0; QUOTIENT_RING_1; RING_IDEAL_IDEAL_POW] THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW; RING_1] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`; `1`; `m + 1`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; ARITH_RULE `1 <= m + 1`] THEN
    ASM_SMT_TAC[PROPER_IDEAL; SUBSET];
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m + 1` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    FIRST_ASSUM(fun th ->
      SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_OF_NUM]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_POW; RING_COSET_EQ_IDEAL;
                 RING_POW; RING_OF_NUM] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
    UNDISCH_TAC
     `galois_rep_det_cyclotomic (k:A ring,l:B ring) (h:A->B) a j
        (r:(B->B)->R^N^N) p` THEN
    ASM_SIMP_TAC[galois_rep_det_cyclotomic];
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`a:R ring`; `j:R->bool`] THEN
    ASM_REWRITE_TAC[SUBSET_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* The l-adic cyclotomic character as delta. If g acts on the p^n-th roots   *)
(* of unity as x |-> x^b, the n-th component of chi_p(g) - b in Z_p =        *)
(* adic_completion_ring integer_ring (p) is the coset of chi_{p^n}(g) - b,   *)
(* which is 0 (CYCLOTOMIC_CHARACTER, RING_POW_EQ_GEN), so chi_p(g) - b lies  *)
(* in (p)^n = (p^n), the kernel of the n-th projection                       *)
(* (LADIC_CYCLOTOMIC_CHARACTER_CONGRUENCE; IDEAL_POW_ADIC_COMPLETION_RING,   *)
(* INTEGER_ADIC_COMPLETION, INTEGER_RING_IDEAL_POW). With l0 = Z_p and a     *)
(* Z_p-algebra structure hh on a, every finite-level reduction of an adic    *)
(* representation with cyclotomic determinant has fixed determinant chi_p    *)
(* (LADIC_CYCLOTOMIC_CHARACTER_FIXED_DETERMINANT_QUOTIENTS).                 *)
(* ------------------------------------------------------------------------- *)

let LADIC_CYCLOTOMIC_CHARACTER_CONGRUENCE = prove
 (`!(h:B->A) k' (k:A ring) p n g b.
        integral_domain k /\ prime p /\
        (!n. ?z. z IN ring_carrier k /\ ring_order k z = p EXP n) /\
        g IN group_carrier(galois_group(k',k) h) /\
        (!x. x IN ring_carrier k /\ ring_pow k x (p EXP n) = ring_1 k
             ==> g x = ring_pow k x b)
        ==> ring_sub (padic_integer_ring p) (ladic_cyclotomic_character k p g)
              (ring_of_num (padic_integer_ring p) b) IN
            ideal_generated (padic_integer_ring p)
              {ring_of_num (padic_integer_ring p) (p EXP n)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_of_num (padic_integer_ring p) (p EXP n) =
    ring_pow (padic_integer_ring p) (padic_integer_map p (&p)) n`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_EXP] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    REWRITE_TAC[INTEGER_RING_OF_NUM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) IN ring_carrier(padic_integer_ring p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `integer_ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; INTEGER_RING; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM IDEAL_POW_PRINCIPAL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (term_match []
          `ideal_generated r (IMAGE (f:int->num->int->bool) s) = t`)
        (concl th))) THEN
  REWRITE_TAC[padic_integer_ring; padic_integer_map] THEN
  SIMP_TAC[IDEAL_POW_ADIC_COMPLETION_RING; PID_IMP_NOETHERIAN_RING;
           PID_INTEGER_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM padic_integer_ring] THEN
  MP_TAC(ISPECL [`h:B->A`; `k':B ring`; `k:A ring`; `p:num`]
    LADIC_CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_SUB; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p:int}`;
                 `n:num`] RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  REWRITE_TAC[GSYM padic_integer_ring] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[REWRITE_RULE[] (MATCH_MP RING_HOMOMORPHISM_SUB th);
                 RING_OF_NUM]) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[REWRITE_RULE[]
      (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  REWRITE_TAC[ladic_cyclotomic_character] THEN
  SUBGOAL_THEN
   `ring_homomorphism(integer_ring,
      quotient_ring integer_ring
       (ideal_pow integer_ring (ideal_generated integer_ring {&p}) n))
     (ring_coset integer_ring
       (ideal_pow integer_ring (ideal_generated integer_ring {&p:int}) n))`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW;
             RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
  FIRST_ASSUM(fun th ->
    SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); INTEGER_RING;
             IN_UNIV]) THEN
  SIMP_TAC[RING_COSET_EQ_IDEAL; RING_IDEAL_IDEAL_POW;
           RING_IDEAL_IDEAL_GENERATED; INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[INTEGER_RING_IDEAL_POW; INTEGER_RING_IDEAL_GENERATED_SING;
              IN_ELIM_THM; INTEGER_RING_OF_NUM; INTEGER_RING] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o SPEC `n:num` o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_order:A ring->A->num`)) (concl th))) THEN
  SUBGOAL_THEN `~(p EXP n = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p EXP n`; `z:A`; `g:A->A`]
    CYCLOTOMIC_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[GALOIS_GROUP_RING_AUTOMORPHISM]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= cyclotomic_character k (p EXP n) (g:A->A)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `cyclotomic_character k (p EXP n) (g:A->A) IN
      group_carrier(unit_group(integer_mod_ring(p EXP n)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(num_of_int(cyclotomic_character k (p EXP n) (g:A->A)) == b)
    (mod (p EXP n))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`;
                   `num_of_int(cyclotomic_character k (p EXP n) (g:A->A))`;
                   `b:num`] RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ring_pow k (z:A) (p EXP n) = ring_1 k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_POW_RING_ORDER]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_POW] THEN
  REWRITE_TAC[int_congruent; ring_sub; INTEGER_RING; int_divides] THEN
  MATCH_MP_TAC MONO_EXISTS THEN INT_ARITH_TAC);;
