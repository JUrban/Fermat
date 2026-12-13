(* ========================================================================= *)
(* Descent of two-dimensional representations over a finite field to the     *)
(* field of their traces, and the traces of a residual Galois representation *)
(* (part of the reduction of lt_residual_ds_hyp to the Galois                *)
(* representations of weight 2 eigenforms).                                  *)
(*                                                                           *)
(* Main results.                                                             *)
(*                                                                           *)
(* GL2_REP_SEMISIMPLE_DESCENT_FINITE_FIELD: let h be a field extension of k  *)
(* into a finite field l and rho a homomorphism of a group G into GL_2(l)    *)
(* whose traces and determinants lie in h(k). Then there is a homomorphism   *)
(* psi of G into GL_2(k), semisimple on k^2, with psi g = 1 wherever rho g = *)
(* 1, such that h(psi g) and rho g have the same characteristic polynomial   *)
(* for every g in G.                                                         *)
(*                                                                           *)
(* GL2_REP_DESCENT_FINITE_SUBFIELD: the same for a subfield sf of l, with    *)
(* psi a homomorphism into GL_2 of subring_generated l sf (the instance h =  *)
(* identity; this is the form used by the reduction).                        *)
(*                                                                           *)
(* GROUP_REP_DESCENT_FINITE_FIELD_ABSOLUTELY_IRREDUCIBLE: for GL_N and an    *)
(* absolutely irreducible rho whose characteristic polynomials have their    *)
(* coefficients in h(k), rho is conjugate in GL_N(l) to h o psi for a        *)
(* homomorphism psi into GL_N(k). This is                                    *)
(* GROUP_REP_DESCENT_FINITE_FIELD_CHARPOLY of dsresidualrep.ml with the      *)
(* predicate absolutely_irreducible_group_module in place of the written out *)
(* spanning condition, for the module free_module with matrix_action (by     *)
(* ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION of galrep.ml) and, under the name    *)
(* with the suffix _VECTOR_MODULE, for ring_vector_module with matrices      *)
(* acting by ring_matrix_vector_mul.                                         *)
(*                                                                           *)
(* RESIDUAL_GALOIS_REP_TRACE_DET_IN_SUBFIELD: if the traces and the          *)
(* determinants of a residual Galois representation over a finite field l    *)
(* lie in a subfield sf at the Frobenius elements of the primes outside a    *)
(* finite set, they lie in sf at every element of the Galois group.          *)
(*                                                                           *)
(* Proofs. For the descent there are three cases. (1) Every matrix is a      *)
(* combination of the rho g: GROUP_REP_DESCENT_FINITE_FIELD_CHARPOLY gives a *)
(* representation over k up to conjugation, conjugate matrices have the same *)
(* characteristic polynomial, and the representation is made semisimple by   *)
(* (2) over k itself (GL2_REP_SEMISIMPLIFICATION_FINITE_FIELD). Otherwise    *)
(* l^2 is not absolutely irreducible                                         *)
(* (ABSOLUTELY_IRREDUCIBLE_RING_VECTOR_MODULE_SPAN), and by                  *)
(* ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE of Library/representations.ml either  *)
(* (2) or (3) holds. (2) rho is not irreducible on l^2: there is a common    *)
(* eigenvector (GL2_REP_REDUCIBLE_COMMON_EIGENVECTOR); its eigenvalue chi1 g *)
(* and chi2 g = trace - chi1 g are homomorphisms into the units with sum the *)
(* trace and product the determinant                                         *)
(* (GL2_REP_COMMON_EIGENVECTOR_CHARACTERS), and                              *)
(* DS_SEMISIMPLE_REP_OF_CHARACTERS of dssemisimplerep.ml realizes the two    *)
(* characters by a semisimple representation over k                          *)
(* (GL2_REP_SEMISIMPLE_DESCENT_COMMON_EIGENVECTOR). (3) Some endomorphism of *)
(* l^2 commutes with all rho g and is not scalar: by Schur's lemma rho is    *)
(* then not irreducible over an algebraic closure c of l                     *)
(* (IRREDUCIBLE_BASE_CHANGE_IMP_SCALAR_ENDOMORPHISMS), so (2) applies over   *)
(* c, and the characteristic polynomials come back to l because l embeds in  *)
(* c.                                                                        *)
(*                                                                           *)
(* For the Galois representation r, the map x |-> x^|sf| is a ring           *)
(* endomorphism of l whose fixed points are sf; r and its twist by this map  *)
(* have equal traces and determinants at the Frobenius elements, hence       *)
(* everywhere by GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND of              *)
(* galrepfrob.ml.                                                            *)
(*                                                                           *)
(* The first section has general lemmas. No new definitions.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 14 theorems of this file are kept.  *)

let rds_descent_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/dssemisimplerep.ml";;
type_invention_error := false;;
needs "FLT/dsresidualrep.ml";;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;

let rds_descent_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas on matrices and representations.                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The characteristic polynomial of x^-1 y x is that of y (the companion of  *)
(* RING_MATRIX_CHARPOLY_CONJUGATE, which has x y x^-1).                      *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_CHARPOLY_CONJUGATE_INV = prove
 (`!(r:A ring) (x:A^N^N) (y:A^N^N).
        ring_matrix r x /\ ring_unit r (ring_matrix_det r x) /\
        ring_matrix r y
        ==> ring_matrix_charpoly r
              (ring_matrix_mul r
                (ring_matrix_mul r (ring_matrix_inv r x) y) x) =
            ring_matrix_charpoly r y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_matrix_inv r (x:A^N^N)`; `y:A^N^N`]
    RING_MATRIX_CHARPOLY_CONJUGATE) THEN
  ASM_SIMP_TAC[RING_MATRIX_INV; RING_UNIT_MATRIX_DET_INV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `ring_matrix_inv r (ring_matrix_inv r (x:A^N^N)) = x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^N^N)group`;
                   `x:A^N^N`] GROUP_INV_INV) THEN
    ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
  ASM_REWRITE_TAC[RING_MATRIX_INV]);;

(* ------------------------------------------------------------------------- *)
(* Absolute irreducibility of r^N under matrices acting by                   *)
(* ring_matrix_vector_mul. If r^N with the matrices rho g is absolutely      *)
(* irreducible, every N x N matrix over r is a finite combination of the rho *)
(* g; over a nontrivial ring the two are equivalent (for free_module with    *)
(* matrix_action this is ABSOLUTELY_IRREDUCIBLE_MATRIX_ACTION of galrep.ml;  *)
(* the direction from the combinations is also a local lemma of              *)
(* dsresidualrep.ml).                                                        *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_IRREDUCIBLE_RING_VECTOR_MODULE_SPAN = prove
 (`!(l:B ring) (G:K group) (rho:K->B^N^N).
        group_homomorphism (G,general_linear_group l) rho /\
        absolutely_irreducible_group_module l G (ring_vector_module l)
          (\g. ring_matrix_vector_mul l (rho g))
        ==> !m:B^N^N.
              ring_matrix l m
              ==> ?s c. FINITE s /\ s SUBSET group_carrier G /\
                        (!g. g IN s ==> c g IN ring_carrier l) /\
                        m = (lambda u v. ring_sum l s
                                 (\g. ring_mul l (c g) ((rho g)$u$v)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[absolutely_irreducible_group_module] THEN STRIP_TAC THEN
  X_GEN_TAC `m:B^N^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_matrix_vector_mul l (m:B^N^N)`) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:K->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:K->B` THEN
  REWRITE_TAC[ring_vector_module; FST; SND; RING_VECTOR_GROUP;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!g. g IN s ==> ring_matrix l ((rho:K->B^N^N) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    UNDISCH_TAC `(s:K->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
  X_GEN_TAC `u:num` THEN STRIP_TAC THEN X_GEN_TAC `v:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_vector_basis l v:B^N`) THEN
  REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x:B^N. x$u`) THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS] THEN DISCH_THEN SUBST1_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_VECTOR_GROUP_SUM_COMPONENT o
    lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    SIMP_TAC[ring_vector; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT; RING_SUM];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_VECTOR_MUL_BASIS]);;

(* ------------------------------------------------------------------------- *)
(* Let j embed the ring l into an algebraically closed field c and let rho   *)
(* be a homomorphism into GL_N(l) such that j o rho is irreducible on c^N.   *)
(* Then every endomorphism of l^N that commutes with all rho g is a scalar   *)
(* (Schur's lemma over c for the matrix of the endomorphism).                *)
(* ------------------------------------------------------------------------- *)

let IRREDUCIBLE_BASE_CHANGE_IMP_SCALAR_ENDOMORPHISMS = prove
 (`!(l:B ring) (c:C ring) (j:B->C) (G:K group) (rho:K->B^N^N)
    (f:B^N->B^N).
        algebraically_closed_field c /\ ring_monomorphism (l,c) j /\
        group_homomorphism (G,general_linear_group l) rho /\
        group_module_homomorphism l G
          (ring_vector_module l,ring_vector_module l)
          ((\g. ring_matrix_vector_mul l (rho g)),
           (\g. ring_matrix_vector_mul l (rho g))) f /\
        irreducible_group_module c G (ring_vector_module c)
          (\g. ring_matrix_vector_mul c (ring_matrix_map j (rho g)))
        ==> ?a. a IN ring_carrier l /\
                !x. ring_vector l x ==> f x = lambda i. ring_mul l a (x$i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_module_homomorphism] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(LABEL_TAC "inj" o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ABBREV_TAC `M = ring_matrix_of l (f:B^N->B^N)` THEN
  SUBGOAL_THEN `ring_matrix l (M:B^N^N)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC RING_MATRIX_RING_MATRIX_OF THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v:B^N. ring_vector l v
            ==> ring_matrix_vector_mul l (M:B^N^N) v = f v`
  (LABEL_TAC "Mf") THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_MATRIX_OF THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix l ((rho:K->B^N^N) g)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_mul l (M:B^N^N) ((rho:K->B^N^N) g) =
            ring_matrix_mul l (rho g) M`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MATRIX_EQ_VECTOR_MUL_BASIS THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[RING_MATRIX_MUL] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_VECTOR_RING_VECTOR_BASIS;
                 RING_VECTOR_MATRIX_VECTOR_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:K`; `ring_vector_basis l i:B^N`]) THEN
    ASM_REWRITE_TAC[ring_vector_module; FST; RING_VECTOR_GROUP; IN_ELIM_THM;
                    RING_VECTOR_RING_VECTOR_BASIS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix c (ring_matrix_map (j:B->C) (M:B^N^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `l:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix c (ring_matrix_map (j:B->C) ((rho:K->B^N^N) g))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `l:B ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix_mul c (ring_matrix_map (j:B->C) (M:B^N^N))
                              (ring_matrix_map j ((rho:K->B^N^N) g)) =
            ring_matrix_mul c (ring_matrix_map j (rho g))
                              (ring_matrix_map j M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_map (j:B->C)
        (ring_matrix_mul l (M:B^N^N) ((rho:K->B^N^N) g))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `G:K group`;
    `ring_vector_module c:(C^N)group#(C->C^N->C^N)`;
    `\g:K. ring_matrix_vector_mul c
             (ring_matrix_map (j:B->C) ((rho:K->B^N^N) g)):C^N->C^N`;
    `ring_matrix_vector_mul c
       (ring_matrix_map (j:B->C) (M:B^N^N)):C^N->C^N`]
    SCHUR_LEMMA_ALGEBRAICALLY_CLOSED) THEN
  ASM_REWRITE_TAC[FINITELY_GENERATED_RING_VECTOR_MODULE] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[group_module_homomorphism] THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_RING_MATRIX_VECTOR_MUL] THEN
    REWRITE_TAC[ring_vector_module; FST; RING_VECTOR_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `x:C^N`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  REWRITE_TAC[ring_vector_module; FST; SND; RING_VECTOR_GROUP;
              IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sc"))) THEN
  SUBGOAL_THEN
   `!u v. 1 <= u /\ u <= dimindex(:N) /\ 1 <= v /\ v <= dimindex(:N)
          ==> (j:B->C) ((M:B^N^N)$u$v) = if u = v then e else ring_0 c`
  (LABEL_TAC "ent") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "sc" (MP_TAC o SPEC `ring_vector_basis c v:C^N`) THEN
    REWRITE_TAC[RING_VECTOR_RING_VECTOR_BASIS] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\x:C^N. x$u`) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_BASIS; RING_MATRIX_MAP_COMPONENT] THEN
    ASM_SIMP_TAC[LAMBDA_BETA; ring_vector_basis] THEN
    DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. 1 <= u /\ u <= dimindex(:N) /\ 1 <= v /\ v <= dimindex(:N)
          ==> (M:B^N^N)$u$v IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix l (M:B^N^N)` THEN SIMP_TAC[ring_matrix];
    ALL_TAC] THEN
  EXISTS_TAC `(M:B^N^N)$1$1` THEN
  ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1] THEN
  SUBGOAL_THEN `ring_matrix_scalar l ((M:B^N^N)$1$1):B^N^N = M`
  ASSUME_TAC THENL
   [SIMP_TAC[CART_EQ; RING_MATRIX_SCALAR_COMPONENT] THEN
    X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    X_GEN_TAC `v:num` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "inj" MATCH_MP_TAC THEN
    COND_CASES_TAC THEN
    ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1; RING_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
    ALL_TAC] THEN
  X_GEN_TAC `x:B^N` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(M:B^N^N)$1$1`; `x:B^N`]
    RING_MATRIX_VECTOR_MUL_SCALAR) THEN
  ASM_SIMP_TAC[LE_REFL; DIMINDEX_GE_1]);;

(* ------------------------------------------------------------------------- *)
(* The characters of a two-dimensional representation with an invariant      *)
(* line: if w is a common eigenvector of the rho g over a field, the         *)
(* eigenvalue chi1 g and chi2 g = trace - chi1 g are homomorphisms into the  *)
(* group of units, with sum the trace and product the determinant of rho g;  *)
(* both are 1 where rho g = 1.                                               *)
(* ------------------------------------------------------------------------- *)

let GL2_REP_COMMON_EIGENVECTOR_CHARACTERS = prove
 (`!(l:B ring) (G:K group) (rho:K->B^2^2) (w:B^2).
        field l /\ group_homomorphism (G,general_linear_group l) rho /\
        ring_vector l w /\ ~(w = lambda i. ring_0 l) /\
        (!g. g IN group_carrier G
             ==> ?c. c IN ring_carrier l /\
                     ring_matrix_vector_mul l (rho g) w =
                     lambda i. ring_mul l c (w$i))
        ==> ?chi1 chi2.
              group_homomorphism (G,unit_group l) chi1 /\
              group_homomorphism (G,unit_group l) chi2 /\
              (!g. g IN group_carrier G
                   ==> ring_matrix_vector_mul l (rho g) w =
                       (lambda i. ring_mul l (chi1 g) (w$i)) /\
                       ring_matrix_trace l (rho g) =
                       ring_add l (chi1 g) (chi2 g) /\
                       ring_matrix_det l (rho g) =
                       ring_mul l (chi1 g) (chi2 g)) /\
              (!g. g IN group_carrier G /\ rho g = ring_matrix_1 l
                   ==> chi1 g = ring_1 l /\ chi2 g = ring_1 l)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi1:K->B` (LABEL_TAC "eig")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  (* a component of w that is not zero *)
  SUBGOAL_THEN
   `?n:num. 1 <= n /\ n <= dimindex(:2) /\
            (w:B^2)$n IN ring_carrier l /\ ~(w$n = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(w:B^2 = lambda i. ring_0 l)`; `ring_vector l (w:B^2)`] THEN
    REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; LAMBDA_BETA; ARITH] THEN
    MESON_TAC[ARITH_RULE
     `(1:num) <= 1 /\ (1:num) <= 2 /\ (2:num) <= 2`];
    ALL_TAC] THEN
  (* the facts at one group element *)
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix l ((rho:K->B^2^2) g) /\
            (chi1:K->B) g IN ring_carrier l /\
            ring_sub l (ring_matrix_trace l (rho g)) (chi1 g) IN
            ring_carrier l /\
            ~(chi1 g = ring_0 l) /\
            ~(ring_sub l (ring_matrix_trace l (rho g)) (chi1 g) = ring_0 l) /\
            (ring_matrix_vector_mul l (rho g) w)$n =
            ring_mul l (chi1 g) ((w:B^2)$n) /\
            ring_mul l (chi1 g)
              (ring_sub l (ring_matrix_trace l (rho g)) (chi1 g)) =
            ring_matrix_det l (rho g)`
  (LABEL_TAC "fact") THENL
   [X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    REMOVE_THEN "eig" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix l ((rho:K->B^2^2) g) /\
      ring_unit l (ring_matrix_det l (rho g))`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                  IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `a = (chi1:K->B) g` THEN
    ABBREV_TAC `t = ring_matrix_trace l ((rho:K->B^2^2) g)` THEN
    ABBREV_TAC `d = ring_matrix_det l ((rho:K->B^2^2) g)` THEN
    SUBGOAL_THEN `(t:B) IN ring_carrier l /\ (d:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["t"; "d"] THEN
      REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l a (ring_sub l t a):B = d` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `(rho:K->B^2^2) g`; `a:B`]
        RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL
       [EXISTS_TAC `w:B^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a t d:B.
          a IN ring_carrier r /\ t IN ring_carrier r /\ d IN ring_carrier r
          ==> ring_add r (ring_sub r (ring_mul r a a) (ring_mul r t a)) d =
              ring_0 r
              ==> ring_mul r a (ring_sub r t a) = d`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(d:B = ring_0 l)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit l (d:B)` THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; LAMBDA_BETA] THEN
    CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_mul l a (ring_sub l t a):B = d` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB; RING_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* multiplicativity *)
  SUBGOAL_THEN
   `!g g'. g IN group_carrier G /\ g' IN group_carrier G
           ==> (rho:K->B^2^2)(group_mul G g g') =
               ring_matrix_mul l (rho g) (rho g')`
  (LABEL_TAC "rmul") THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier G /\ g' IN group_carrier G
           ==> (chi1:K->B)(group_mul G g g') =
               ring_mul l (chi1 g) (chi1 g')`
  (LABEL_TAC "mul1") THENL
   [MAP_EVERY X_GEN_TAC [`g:K`; `g':K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (g:K) g' IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "fact" (MP_TAC o SPEC `group_mul G (g:K) g'`) THEN
    USE_THEN "fact" (MP_TAC o SPEC `g':K`) THEN
    USE_THEN "fact" (MP_TAC o SPEC `g:K`) THEN
    USE_THEN "eig" (MP_TAC o SPEC `g':K`) THEN
    USE_THEN "rmul" (MP_TAC o SPECL [`g:K`; `g':K`]) THEN
    REMOVE_THEN "fact" (K ALL_TAC) THEN REMOVE_THEN "rmul" (K ALL_TAC) THEN
    REMOVE_THEN "eig" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `(w:B^2)$n`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `ring_mul l ((chi1:K->B) (group_mul G g g')) ((w:B^2)$n)`)) THEN
    ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_VECTOR_MUL_LMUL;
                 LAMBDA_BETA] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b x:B.
        a IN ring_carrier r /\ b IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_mul r b (ring_mul r a x) =
            ring_mul r (ring_mul r a b) x`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `chi1:K->B` THEN
  EXISTS_TAC
   `\g:K. ring_sub l (ring_matrix_trace l ((rho:K->B^2^2) g))
                     ((chi1:K->B) g)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* chi1 is a homomorphism into the units *)
    REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    (* chi2 is a homomorphism into the units *)
    REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    MAP_EVERY X_GEN_TAC [`g:K`; `g':K`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (g:K) g' IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    USE_THEN "fact" (MP_TAC o SPEC `group_mul G (g:K) g'`) THEN
    USE_THEN "fact" (MP_TAC o SPEC `g':K`) THEN
    USE_THEN "fact" (MP_TAC o SPEC `g:K`) THEN
    USE_THEN "rmul" (MP_TAC o SPECL [`g:K`; `g':K`]) THEN
    USE_THEN "mul1" (MP_TAC o SPECL [`g:K`; `g':K`]) THEN
    REMOVE_THEN "fact" (K ALL_TAC) THEN REMOVE_THEN "rmul" (K ALL_TAC) THEN
    REMOVE_THEN "mul1" (K ALL_TAC) THEN REMOVE_THEN "eig" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`l:B ring`; `ring_mul l ((chi1:K->B) g) (chi1 g')`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_MATRIX_DET_MUL] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check
     (fun th -> is_eq(concl th) &&
                can (term_match [] `ring_matrix_det (l:B ring) (m:B^2^2)`)
                    (rand(concl th))))) THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b x y:B.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r
        ==> ring_mul r (ring_mul r a x) (ring_mul r b y) =
            ring_mul r (ring_mul r a b) (ring_mul r x y)`) THEN
    ASM_REWRITE_TAC[];
    (* eigenvector, trace and determinant *)
    ASM_SIMP_TAC[] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "fact" (MP_TAC o SPEC `g:K`) THEN
    REMOVE_THEN "fact" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r a t:B. a IN ring_carrier r /\ t IN ring_carrier r
                ==> t = ring_add r a (ring_sub r t a)`) THEN
    ASM_REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
    (* the identity matrix *)
    X_GEN_TAC `g:K` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi1:K->B) g = ring_1 l` ASSUME_TAC THENL
     [REMOVE_THEN "eig" (MP_TAC o SPEC `g:K`) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\v:B^2. v$n` o last o CONJUNCTS) THEN
      ASM_SIMP_TAC[LAMBDA_BETA] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC [`l:B ring`; `(w:B^2)$n`] THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID];
      ALL_TAC] THEN
    USE_THEN "fact" (MP_TAC o SPEC `g:K`) THEN
    REMOVE_THEN "fact" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET_1] THEN
    DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_SUB; RING_1;
                 RING_MATRIX_TRACE_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* A two-dimensional representation over a field that is not irreducible has *)
(* a common eigenvector (compare IRREDUCIBLE_MAT2_NO_EIGENVECTOR of          *)
(* dssemisimplerep.ml: irreducible if some rho g has no eigenvector).        *)
(* ------------------------------------------------------------------------- *)

let GL2_REP_REDUCIBLE_COMMON_EIGENVECTOR = prove
 (`!(k:A ring) (G:K group) (rho:K->A^2^2).
        field k /\ group_homomorphism (G,general_linear_group k) rho /\
        ~irreducible_group_module k G (ring_vector_module k)
           (\g. ring_matrix_vector_mul k (rho g))
        ==> ?w. ring_vector k w /\ ~(w = lambda i. ring_0 k) /\
                !g. g IN group_carrier G
                    ==> ?c. c IN ring_carrier k /\
                            ring_matrix_vector_mul k (rho g) w =
                            lambda i. ring_mul k c (w$i)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[irreducible_group_module] THEN
  ASM_SIMP_TAC[RING_VECTOR_MODULE_GROUP_MODULE] THEN
  SUBGOAL_THEN
   `~trivial_group(FST(ring_vector_module k:(A^2)group#(A->A^2->A^2)))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[ring_vector_module; FST; RING_VECTOR_GROUP; trivial_group] THEN
    REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(lambda i. ring_1 k):A^2`) THEN
    SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2;
             ARITH; RING_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A^2->bool` MP_TAC) THEN
  REWRITE_TAC[group_submodule; submodule; subgroup_of; ring_vector_module;
              FST; SND; RING_VECTOR_GROUP; SUBSET; IN_ELIM_THM] THEN
  BETA_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w:A^2. w IN s /\ ~(w = lambda i. ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(s = {(lambda i. ring_0 k):A^2})` THEN
    REWRITE_TAC[EXTENSION; IN_SING] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `w:A^2` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  ABBREV_TAC `v = ring_matrix_vector_mul k ((rho:K->A^2^2) g) w` THEN
  SUBGOAL_THEN `(v:A^2) IN s` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector k (w:A^2) /\ ring_vector k (v:A^2)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `ring_mul k ((w:A^2)$1) ((v:A^2)$2) = ring_mul k (w$2) (v$1)`
  THENL
   [MATCH_MP_TAC VEC2_PROPORTIONAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `~(s = {v:A^2 | ring_vector k v})` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A^2` THEN
  EQ_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A^2`; `v:A^2`; `x:A^2`] VEC2_CRAMER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(x:A^2) = lambda i. ring_add k
       (((lambda j. ring_mul k a ((w:A^2)$j)):A^2)$i)
       (((lambda j. ring_mul k b ((v:A^2)$j)):A^2)$i)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* Descent of GL_2 representations over a finite field.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The reducible case, over any field l above the finite field k: if the rho *)
(* g have a common eigenvector and traces and determinants in h(k), the two  *)
(* characters are realized by a semisimple representation over k             *)
(* (DS_SEMISIMPLE_REP_OF_CHARACTERS).                                        *)
(* ------------------------------------------------------------------------- *)

let GL2_REP_SEMISIMPLE_DESCENT_COMMON_EIGENVECTOR = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (G:K group) (rho:K->B^2^2) (w:B^2).
        field k /\ FINITE(ring_carrier k) /\ field l /\
        ring_homomorphism (k,l) h /\
        group_homomorphism (G,general_linear_group l) rho /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace l (rho g) IN IMAGE h (ring_carrier k) /\
                 ring_matrix_det l (rho g) IN IMAGE h (ring_carrier k)) /\
        ring_vector l w /\ ~(w = lambda i. ring_0 l) /\
        (!g. g IN group_carrier G
             ==> ?c. c IN ring_carrier l /\
                     ring_matrix_vector_mul l (rho g) w =
                     lambda i. ring_mul l c (w$i))
        ==> ?psi:K->A^2^2.
               group_homomorphism (G,general_linear_group k) psi /\
               semisimple_group_module k G (ring_vector_module k)
                 (\g. ring_matrix_vector_mul k (psi g)) /\
               (!g. g IN group_carrier G /\ rho g = ring_matrix_1 l
                    ==> psi g = ring_matrix_1 k) /\
               (!g. g IN group_carrier G
                    ==> ring_matrix_charpoly l (ring_matrix_map h (psi g)) =
                        ring_matrix_charpoly l (rho g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `G:K group`; `rho:K->B^2^2`; `w:B^2`]
    GL2_REP_COMMON_EIGENVECTOR_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi1:K->B` (X_CHOOSE_THEN `chi2:K->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "td") (LABEL_TAC "one")))))) THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (chi1:K->B) g IN ring_carrier l /\
            (chi2:K->B) g IN ring_carrier l`
  (LABEL_TAC "car") THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_homomorphism (G,unit_group l) (chi1:K->B)`;
      `group_homomorphism (G,unit_group l) (chi2:K->B)`] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `G:K group`;
                 `chi1:K->B`; `chi2:K->B`]
    DS_SEMISIMPLE_REP_OF_CHARACTERS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    USE_THEN "td" (MP_TAC o SPEC `g:K`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "IMAGE")) (concl th))) THEN
    REMOVE_THEN "td" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:K->A^2^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `g:K` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `(g:K) IN group_carrier G`))) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MAT2_CHARPOLY_OF_TRACE_DET THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every two-dimensional representation over a finite field has the          *)
(* characteristic polynomials of a semisimple one that is trivial where it   *)
(* is (the case k = l of the main theorem).                                  *)
(* ------------------------------------------------------------------------- *)

let GL2_REP_SEMISIMPLIFICATION_FINITE_FIELD = prove
 (`!(k:A ring) (G:K group) (rho:K->A^2^2).
        field k /\ FINITE(ring_carrier k) /\
        group_homomorphism (G,general_linear_group k) rho
        ==> ?psi:K->A^2^2.
               group_homomorphism (G,general_linear_group k) psi /\
               semisimple_group_module k G (ring_vector_module k)
                 (\g. ring_matrix_vector_mul k (psi g)) /\
               (!g. g IN group_carrier G /\ rho g = ring_matrix_1 k
                    ==> psi g = ring_matrix_1 k) /\
               (!g. g IN group_carrier G
                    ==> ring_matrix_charpoly k (psi g) =
                        ring_matrix_charpoly k (rho g))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC
   `irreducible_group_module k (G:K group) (ring_vector_module k)
      (\g. ring_matrix_vector_mul k ((rho:K->A^2^2) g))`
  THENL
   [EXISTS_TAC `rho:K->A^2^2` THEN
    ASM_SIMP_TAC[IRREDUCIBLE_IMP_SEMISIMPLE_GROUP_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `rho:K->A^2^2`]
    GL2_REP_REDUCIBLE_COMMON_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\x:A. x`; `k:A ring`; `k:A ring`; `G:K group`;
                 `rho:K->A^2^2`; `w:A^2`]
    GL2_REP_SEMISIMPLE_DESCENT_COMMON_EIGENVECTOR) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; IMAGE_ID; RING_MATRIX_MAP_ID;
                  RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem.                                                         *)
(* ------------------------------------------------------------------------- *)

let GL2_REP_SEMISIMPLE_DESCENT_FINITE_FIELD = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (G:K group) (rho:K->B^2^2).
        field_extension (k,l) h /\ FINITE(ring_carrier l) /\
        group_homomorphism (G,general_linear_group l) rho /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace l (rho g) IN IMAGE h (ring_carrier k) /\
                 ring_matrix_det l (rho g) IN IMAGE h (ring_carrier k))
        ==> ?psi:K->A^2^2.
               group_homomorphism (G,general_linear_group k) psi /\
               semisimple_group_module k G (ring_vector_module k)
                 (\g. ring_matrix_vector_mul k (psi g)) /\
               (!g. g IN group_carrier G /\ rho g = ring_matrix_1 l
                    ==> psi g = ring_matrix_1 k) /\
               (!g. g IN group_carrier G
                    ==> ring_matrix_charpoly l (ring_matrix_map h (psi g)) =
                        ring_matrix_charpoly l (rho g))`,
  let lemma = prove
   (`!(h:A->B) k l.
        ring_homomorphism (k,l) h
        ==> ring_0 l IN IMAGE h (ring_carrier k) /\
            ring_1 l IN IMAGE h (ring_carrier k) /\
            (!x. x IN IMAGE h (ring_carrier k)
                 ==> ring_neg l x IN IMAGE h (ring_carrier k))`,
    REWRITE_TAC[FORALL_IN_IMAGE] THEN REWRITE_TAC[IN_IMAGE] THEN
    SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
              RING_HOMOMORPHISM_NEG; RING_0; RING_1; RING_NEG]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `ring_carrier(k:A ring)`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[ring_monomorphism]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(l:B ring)` THEN
    ASM_SMT_TAC[ring_homomorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G ==> ring_matrix l ((rho:K->B^2^2) g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!m:B^2^2.
        ring_matrix l m
        ==> ?s c. FINITE s /\ s SUBSET group_carrier (G:K group) /\
                  (!g. g IN s ==> c g IN ring_carrier l) /\
                  m = (lambda u v. ring_sum l s
                         (\g. ring_mul l (c g) (((rho:K->B^2^2) g)$u$v)))`
  THENL
   [(* every matrix is a combination of the rho g *)
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `G:K group`;
                   `rho:K->B^2^2`]
      GROUP_REP_DESCENT_FINITE_FIELD_CHARPOLY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:K`; `i:num`] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:B ring`; `(rho:K->B^2^2) g`]
        RING_MATRIX_CHARPOLY_COEFF_2) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] lemma) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(i:num) = 0 \/ i = 1 \/ i = 2 \/ 2 < i`
       (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
      THENL [ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `psi1:K->A^2^2`
     (X_CHOOSE_THEN `Q:B^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `psi1:K->A^2^2`]
      GL2_REP_SEMISIMPLIFICATION_FINITE_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:K->A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "one") (LABEL_TAC "cp")))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix l (Q:B^2^2) /\ ring_unit l (ring_matrix_det l Q)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(Q:B^2^2) IN group_carrier(general_linear_group l)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> ring_matrix k ((psi1:K->A^2^2) g) /\
              ring_matrix k ((psi:K->A^2^2) g)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(LABEL_TAC "conj" o check (fun th ->
      can (find_term (fun t -> t = `Q:B^2^2`)) (concl th) &&
      is_forall(concl th))) THEN
    CONJ_TAC THEN X_GEN_TAC `g:K` THEN STRIP_TAC THENL
     [USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
      ASM_SIMP_TAC[RING_MATRIX_1] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 th]) THEN
      REMOVE_THEN "conj" (MP_TAC o SPEC `g:K`) THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_RID; RING_MATRIX_INV;
                   RING_MATRIX_MUL_LINV] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(psi:K->A^2^2) g`]
        RING_MATRIX_CHARPOLY_MAP) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `(psi1:K->A^2^2) g`]
        RING_MATRIX_CHARPOLY_MAP) THEN
      ASM_SIMP_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
      REMOVE_THEN "conj" (MP_TAC o SPEC `g:K`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_MATRIX_CHARPOLY_CONJUGATE_INV THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* otherwise the representation is not absolutely irreducible *)
  SUBGOAL_THEN
   `~absolutely_irreducible_group_module l (G:K group)
       (ring_vector_module l)
       (\g. ring_matrix_vector_mul l ((rho:K->B^2^2) g))`
  MP_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_forall(rand(concl th)))) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC ABSOLUTELY_IRREDUCIBLE_RING_VECTOR_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `G:K group`;
    `FST(ring_vector_module l:(B^2)group#(B->B^2->B^2))`;
    `SND(ring_vector_module l:(B^2)group#(B->B^2->B^2))`;
    `\g:K. ring_matrix_vector_mul l ((rho:K->B^2^2) g):B^2->B^2`]
    ABSOLUTELY_IRREDUCIBLE_GROUP_MODULE) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_REWRITE_TAC[FINITELY_GENERATED_RING_VECTOR_MODULE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_THEN DISJ_CASES_TAC THENL
   [(* not irreducible: a common eigenvector over l *)
    MP_TAC(ISPECL [`l:B ring`; `G:K group`; `rho:K->B^2^2`]
      GL2_REP_REDUCIBLE_COMMON_EIGENVECTOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B^2` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC GL2_REP_SEMISIMPLE_DESCENT_COMMON_EIGENVECTOR THEN
    EXISTS_TAC `w:B^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* an endomorphism that commutes and is not scalar *)
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:B^2->B^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `l:B ring` EXISTS_ALGEBRAIC_CLOSURE) THEN
  ASM_REWRITE_TAC[algebraic_closure; algebraic_extension;
                  field_extension] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(B#num)ring`
   (X_CHOOSE_THEN `j:B->B#num` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check (fun th -> concl th = `ring_monomorphism (l,c) (j:B->B#num)`)) THEN
  ABBREV_TAC `rho' = \g:K. ring_matrix_map (j:B->B#num) ((rho:K->B^2^2) g)`
  THEN
  SUBGOAL_THEN
   `group_homomorphism (G:K group,general_linear_group c)
                       (rho':K->(B#num)^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "rho'" THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~irreducible_group_module c (G:K group) (ring_vector_module c)
       (\g. ring_matrix_vector_mul c ((rho':K->(B#num)^2^2) g))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_exists(rand(concl th)))) THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `c:(B#num)ring`; `j:B->B#num`; `G:K group`;
                   `rho:K->B^2^2`; `f:B^2->B^2`]
      IRREDUCIBLE_BASE_CHANGE_IMP_SCALAR_ENDOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [UNDISCH_TAC
       `irreducible_group_module c (G:K group) (ring_vector_module c)
         (\g. ring_matrix_vector_mul c ((rho':K->(B#num)^2^2) g))` THEN
      EXPAND_TAC "rho'" THEN REWRITE_TAC[];
      REWRITE_TAC[ring_vector_module; FST; SND; RING_VECTOR_GROUP;
                  IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:(B#num)ring`; `G:K group`; `rho':K->(B#num)^2^2`]
    GL2_REP_REDUCIBLE_COMMON_EIGENVECTOR) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(B#num)^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`(j:B->B#num) o (h:A->B)`; `k:A ring`; `c:(B#num)ring`;
                 `G:K group`; `rho':K->(B#num)^2^2`; `w:(B#num)^2`]
    GL2_REP_SEMISIMPLE_DESCENT_COMMON_EIGENVECTOR) THEN
  ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (rho':K->(B#num)^2^2) g = ring_matrix_map j ((rho:K->B^2^2) g)`
  (LABEL_TAC "rdef") THENL
   [EXPAND_TAC "rho'" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `l:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `c:(B#num)ring`; `j:B->B#num`;
                   `(rho:K->B^2^2) g`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`l:B ring`; `c:(B#num)ring`; `j:B->B#num`;
                   `(rho:K->B^2^2) g`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IMAGE_o] THEN CONJ_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `psi:K->A^2^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "one") (LABEL_TAC "cp")))) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN X_GEN_TAC `g:K` THEN STRIP_TAC THENL
   [USE_THEN "one" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix k ((psi:K->A^2^2) g)` ASSUME_TAC THENL
   [MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `G:K group` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix l (ring_matrix_map (h:A->B) ((psi:K->A^2^2) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "cp" (MP_TAC o SPEC `g:K`) THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map ((j:B->B#num) o (h:A->B)) ((psi:K->A^2^2) g) =
    ring_matrix_map j (ring_matrix_map h (psi g))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `c:(B#num)ring`; `j:B->B#num`;
                 `ring_matrix_map (h:A->B) ((psi:K->A^2^2) g)`]
    RING_MATRIX_CHARPOLY_MAP) THEN
  MP_TAC(ISPECL [`l:B ring`; `c:(B#num)ring`; `j:B->B#num`;
                 `(rho:K->B^2^2) g`]
    RING_MATRIX_CHARPOLY_MAP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `m:1->num` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism] o
    check (fun th -> concl th = `ring_monomorphism (l,c) (j:B->B#num)`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `1..dimindex(:2)`;
                 `\i j. (ring_matrix_map (h:A->B) ((psi:K->A^2^2) g))$i$j`]
    RING_CHARPOLY) THEN
  MP_TAC(ISPECL [`l:B ring`; `1..dimindex(:2)`;
                 `\i j. ((rho:K->B^2^2) g)$i$j`]
    RING_CHARPOLY) THEN
  REWRITE_TAC[GSYM ring_matrix_charpoly; GSYM RING_POLYNOMIAL;
              ring_polynomial; ring_powerseries] THEN
  SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The form used by the reduction: a subfield sf of l, the representation    *)
(* over subring_generated l sf, whose matrices are matrices over l.          *)
(* ------------------------------------------------------------------------- *)

let GL2_REP_DESCENT_FINITE_SUBFIELD = prove
 (`!(l:B ring) (sf:B->bool) (G:C group) (rho:C->B^2^2).
        field l /\ FINITE(ring_carrier l) /\ sf subfield_of l /\
        group_homomorphism(G,general_linear_group l) rho /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace l (rho g) IN sf /\
                 ring_matrix_det l (rho g) IN sf)
        ==> ?rho0:C->B^2^2.
              group_homomorphism
                (G,general_linear_group(subring_generated l sf)) rho0 /\
              (!g. g IN group_carrier G /\ rho g = ring_matrix_1 l
                   ==> rho0 g = ring_matrix_1 l) /\
              (!g. g IN group_carrier G
                   ==> ring_matrix_charpoly l (rho0 g) =
                       ring_matrix_charpoly l (rho g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  MP_TAC(ISPECL [`\x:B. x`; `subring_generated l (sf:B->bool)`; `l:B ring`;
                 `G:C group`; `rho:C->B^2^2`]
    GL2_REP_SEMISIMPLE_DESCENT_FINITE_FIELD) THEN
  ASM_SIMP_TAC[IMAGE_ID; CARRIER_SUBRING_GENERATED_SUBRING;
               RING_MATRIX_MAP_ID] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[field_extension; RING_MONOMORPHISM_INCLUSION] THEN
    ASM_MESON_TAC[subfield_of];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `rho0:C->B^2^2` THEN
  SUBGOAL_THEN
   `ring_matrix_1 (subring_generated l (sf:B->bool)):B^2^2 =
    ring_matrix_1 l`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_matrix_1; SUBRING_GENERATED]; ALL_TAC] THEN
  SIMP_TAC[]);;

(* ========================================================================= *)
(* Traces and determinants of a residual Galois representation in a          *)
(* subfield.                                                                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If the traces and determinants at the Frobenius elements of the primes    *)
(* outside a finite set lie in the subfield sf of the finite field l, so do  *)
(* all traces and determinants: r and its twist by x |-> x^|sf| agree at     *)
(* those Frobenius elements, hence everywhere.                               *)
(* ------------------------------------------------------------------------- *)

let RESIDUAL_GALOIS_REP_TRACE_DET_IN_SUBFIELD = prove
 (`!(qb:A ring) (l:B ring) (sf:B->bool) (r:(A->A)->B^2^2) (S:num->bool).
        ring_char qb = 0 /\
        galois_extension (subfield_generated qb {},qb) I /\
        FINITE(ring_carrier l) /\ sf subfield_of l /\
        residual_galois_rep (subfield_generated qb {},qb) I l r /\
        FINITE S /\
        (!p v m t. prime p /\ ~(p IN S) /\ valuation_lies_over qb (v,m) p /\
                   is_frobenius_at (subfield_generated qb {},qb) I (v,m) p t
                   ==> ring_matrix_trace l (r t) IN sf /\
                       ring_matrix_det l (r t) IN sf)
        ==> !g. g IN group_carrier
                      (galois_group (subfield_generated qb {},qb) I)
                ==> ring_matrix_trace l (r g) IN sf /\
                    ring_matrix_det l (r g) IN sf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_IMP_SUBRING_OF) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `FINITE(sf:B->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ring_carrier(l:B ring)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `q = CARD(sf:B->bool)` THEN
  (* sf is the set of fixed points of x |-> x^q *)
  SUBGOAL_THEN
   `!x:B. x IN sf <=> x IN ring_carrier l /\ ring_pow l x q = x`
  (LABEL_TAC "fix") THENL
   [MP_TAC(ISPECL [`l:B ring`; `sf:B->bool`] FINITE_SUBFIELD_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV o RAND_CONV)
      [th]) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  (* x |-> x^q is a ring homomorphism of l *)
  SUBGOAL_THEN `ring_homomorphism (l,l) (\x:B. ring_pow l x q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subring_generated l (sf:B->bool)`; `l:B ring`;
                   `\x:B. x`] FROBENIUS_POWER_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[subfield_of];
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[RING_MONOMORPHISM_INCLUSION]];
    ALL_TAC] THEN
  (* the twisted representation *)
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`;
    `l:B ring`; `l:B ring`; `\x:B. ring_pow l x q`; `r:(A->A)->B^2^2`]
    RESIDUAL_GALOIS_REP_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[residual_galois_rep] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (galois_group (subfield_generated qb {},qb) I)
        ==> ring_matrix l ((r:(A->A)->B^2^2) g)`
  (LABEL_TAC "mat") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group (subfield_generated (qb:A ring) {},qb) I` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier (galois_group (subfield_generated qb {},qb) I)
        ==> ring_matrix_trace l
              (ring_matrix_map (\x:B. ring_pow l x q)
                 ((r:(A->A)->B^2^2) g)) =
            ring_pow l (ring_matrix_trace l (r g)) q /\
            ring_matrix_det l
              (ring_matrix_map (\x:B. ring_pow l x q) (r g)) =
            ring_pow l (ring_matrix_det l (r g)) q`
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `\x:B. ring_pow l x q`;
                   `(r:(A->A)->B^2^2) g`] RING_MATRIX_TRACE_MAP) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `\x:B. ring_pow l x q`;
                   `(r:(A->A)->B^2^2) g`] RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qb:A ring`; `l:B ring`; `r:(A->A)->B^2^2`;
    `\g:A->A. ring_matrix_map (\x:B. ring_pow l x q)
                ((r:(A->A)->B^2^2) g)`; `S:num->bool`]
    GALOIS_REP_TRACE_DET_EQ_OF_FROBENIUS_UNCOND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(t:A->A) IN
      group_carrier (galois_group (subfield_generated qb {},qb) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated qb {},qb) I
          ((v:A->bool),(m:A->bool)) p (t:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "tw" (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`p:num`; `v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:A->A` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "tw" (fun th -> ASM_SIMP_TAC[th]) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
  MESON_TAC[]);;

the_interface := rds_descent_saved_interface;;
type_invention_error := rds_descent_saved_tie;;
