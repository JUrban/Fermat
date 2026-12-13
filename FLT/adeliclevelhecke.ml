(* ========================================================================= *)
(* Hecke generator factorizations in the level-one and principal-level       *)
(* subgroups and an entry valuation bound for diagonal conjugates.           *)
(*                                                                           *)
(* The level-one and principal-level forms of the Hecke generator inverse    *)
(* factorization and the valuation bound                                     *)
(* DIAG_ONE_CONJ_FINITE_ENTRY_VALUATION_BOUND, with the general lemmas they  *)
(* use (swap conjugation of local embeddings, ring-homomorphism images of    *)
(* diagonal conjugates, finite adele valuation bounds).                      *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 13 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Library/modules.ml";;
needs "Library/vectorspaces.ml";;
needs "Library/matrix_groups.ml";;
needs "Library/rational_field.ml";;
needs "100/inclusion_exclusion.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/regulator.ml";;
needs "FLT/adeles.ml";;
needs "FLT/adelic_lattices.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/siegelsets.ml";;
type_invention_error := true;;

let adeliclevelhecke_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: conjugating a 2 x 2 matrix ring_mat2 a b c d by the swap         *)
(* matrix J = [0 1; 1 0] gives ring_mat2 d c b a (top-level copy of the      *)
(* local lemma_swap of FLT/adelicprincipalunit.ml).                          *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SWAP_CONJ_MAT2 = prove
 (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
             (ring_matrix_mul r
               ((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2)
               (ring_mat2 a b c d))
             (lambda i j. if i = j then ring_0 r else ring_1 r) =
            ring_mat2 d c b a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((lambda i j. if i = j then ring_0 r else ring_1 r):A^2^2) =
    ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL; RING_ADD]);;

(* ------------------------------------------------------------------------- *)
(* General: the swap conjugate of the finite adelic embedding of a local     *)
(* matrix m at P is the embedding of the swap conjugate of m.                *)
(* ------------------------------------------------------------------------- *)

let FINITE_GL_EMBEDDING_LOCAL_SWAP_CONJ = prove
 (`!(k:A ring) (P:A->bool) (m:((num->A->bool)#(num->A->bool)->bool)^2^2).
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> m$i$j IN
                   ring_carrier(fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)))
        ==> ring_matrix_mul (adele_ring k)
             (ring_matrix_mul (adele_ring k)
               ((lambda i j. if i = j then ring_0 (adele_ring k)
                             else ring_1 (adele_ring k)):
                (((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
               (finite_gl_embedding k
                 (local_gl_embedding (ring_of_integers k) P m)))
             (lambda i j. if i = j then ring_0 (adele_ring k)
                          else ring_1 (adele_ring k)) =
            finite_gl_embedding k
             (local_gl_embedding (ring_of_integers k) P
               (ring_matrix_mul
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (ring_matrix_mul
                   (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                   (lambda i j.
                      if i = j
                      then ring_0 (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P))
                      else ring_1 (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P)))
                   m)
                 (lambda i j.
                    if i = j
                    then ring_0 (fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P))
                    else ring_1 (fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P)))))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:(num->A->bool)#(num->A->bool)->bool`;
    `b:(num->A->bool)#(num->A->bool)->bool`;
    `c:(num->A->bool)#(num->A->bool)->bool`;
    `d:(num->A->bool)#(num->A->bool)->bool`] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (i,j) ->
    ASSUME_TAC(REWRITE_RULE[RING_MAT2_COMPONENT; ARITH] (SPECL [i;j] th)))
    [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`]) THEN
  ASM_SIMP_TAC[RING_MATRIX_SWAP_CONJ_MAT2] THEN
  ABBREV_TAC `X = finite_gl_embedding k
    (local_gl_embedding (ring_of_integers k) P
      (ring_mat2 a b c d:((num->A->bool)#(num->A->bool)->bool)^2^2))` THEN
  SUBGOAL_THEN `ring_matrix (adele_ring k)
    (X:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  MP_TAC THENL
   [EXPAND_TAC "X" THEN MATCH_MP_TAC ADELICGL2_FGE_RING_MATRIX THEN
    REWRITE_TAC[ring_matrix; local_gl_embedding; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
    MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
    CONJ_TAC THENL [MESON_TAC[RING_0; RING_1]; ALL_TAC] THEN
    SUBGOAL_THEN `((i:num) = 1 \/ i = 2) /\ ((j:num) = 1 \/ j = 2)` MP_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (i,j) ->
    ASSUME_TAC(REWRITE_RULE[ARITH] (SPECL [i;j] th)))
    [`1`,`1`; `1`,`2`; `2`,`1`; `2`,`2`]) THEN
  SUBST1_TAC(ISPEC `X:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     RING_MAT2_EXPAND) THEN
  ASM_SIMP_TAC[RING_MATRIX_SWAP_CONJ_MAT2] THEN
  GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN EXPAND_TAC "X" THEN
  SIMP_TAC[finite_gl_embedding; local_gl_embedding; LAMBDA_BETA; DIMINDEX_2;
           ARITH; RING_MAT2_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* General: for x an integral finite adele and a finite adele u with         *)
(* (u x)_P nonzero, u_P is nonzero and v_P(u) <= v_P(u x).                   *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_VALUATION_MUL_INTEGRAL_GE = prove
 (`!(r:A ring) P (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        u IN ring_carrier(finite_adele_ring r) /\
        x IN integral_finite_adeles r /\
        ~(ring_mul (finite_adele_ring r) u x P =
          ring_0(fraction_ring(adic_completion_ring r P)))
        ==> ~(u P = ring_0(fraction_ring(adic_completion_ring r P))) /\
            finite_adele_valuation r P u <=
            finite_adele_valuation r P (ring_mul (finite_adele_ring r) u x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring (r:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring (r:A ring))
      (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x P =
    ring_mul (fraction_ring(adic_completion_ring r P)) (u P) (x P)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    ring_carrier(fraction_ring(adic_completion_ring (r:A ring) P)) /\
    x P IN ring_carrier(fraction_ring(adic_completion_ring r P))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_ADELE_COMPONENT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P =
      ring_0(fraction_ring(adic_completion_ring (r:A ring) P))) /\
    ~(x P = ring_0(fraction_ring(adic_completion_ring r P)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_mul (finite_adele_ring (r:A ring))
                  (u:(A->bool)->(num->A->bool)#(num->A->bool)->bool) x P =
          ring_0(fraction_ring(adic_completion_ring r P)))` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `u:(A->bool)->(num->A->bool)#
     (num->A->bool)->bool`; `x:(A->bool)->(num->A->bool)#
     (num->A->bool)->bool`] FINITE_ADELE_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:(A->bool)->(num->A->bool)#
     (num->A->bool)->bool`] FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
    IMAGE (ring_fractionate (adic_completion_ring (r:A ring) P)
                   {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier(adic_completion_ring r P))`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `x IN integral_finite_adeles(r:A ring)` THEN
    REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* General: an integral finite adele with nonzero P-component has            *)
(* nonnegative P-adic valuation.                                             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_VALUATION_INTEGRAL_NONNEG = prove
 (`!(r:A ring) P (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN integral_finite_adeles r /\
        ~(x P = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> &0 <= finite_adele_valuation r P x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
                ring_carrier(finite_adele_ring (r:A ring))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `x:(A->bool)->(num->A->bool)#
     (num->A->bool)->bool`] FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
               integral_finite_adeles(r:A ring)` THEN
  REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* For h with trivial finite part, kappa with integral finite part           *)
(* (finite_level_zero O (ring_carrier O)) and ideles t0, t1 of P-orders      *)
(* --(a0 P), --(a1 P), the nonzero P-components of the entries of h          *)
(* diag(t0)^-1 diag(t1) kappa and of its inverse have valuation >= --(|a0 P| *)
(* + |a1 P|) (x = 0 is excluded since the valuation of 0 is unspecified      *)
(* here).                                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := adeliclevelhecke_saved_interface;;
