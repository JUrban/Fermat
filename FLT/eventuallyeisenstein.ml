(* ========================================================================= *)
(* Hecke ideals that are eventually Eisenstein: for an elliptic curve over   *)
(* Q with irreducible mod-p representation, a proper Hecke ideal containing  *)
(* p whose Hecke operators agree with l^i a_l at almost all good primes      *)
(* ((p - 1) divides 2 i) is not eventually Eisenstein. General lemmas on     *)
(* group modules, 2 x 2 matrix representations and Frobenius density.        *)
(* Numeral priority: num, pinned after the needs; prioritize_real at the     *)
(* end and the interface is restored as the last line.                       *)
(* ========================================================================= *)

let eventuallyeisenstein_saved_interface = !the_interface;;

type_invention_error := false;;
needs "Algebra/integral.ml";;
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
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
type_invention_error := false;;
needs "FLT/curvegluedpic0.ml";;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
prioritize_real();;
type_invention_error := false;;
needs "FLT/dssemisimplerep.ml";;
type_invention_error := false;;
needs "FLT/eigenchar.ml";;
type_invention_error := false;;
needs "FLT/algebra_small_lemmas.ml";;
type_invention_error := true;;
prioritize_num();;

(* ========================================================================= *)
(* General: irreducibility of a group module moves along a group-module      *)
(* isomorphism.                                                              *)
(* ========================================================================= *)

let IRREDUCIBLE_GROUP_MODULE_ISOMORPHISM = prove
 (`!(r:A ring) (G:K group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:K->B->B) (act':K->C->C) f.
        irreducible_group_module r G M act /\ group_module r G N act' /\
        group_module_homomorphism r G (M,N) (act,act') f /\
        module_isomorphism r (M,N) f
        ==> irreducible_group_module r G N act'`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`r:A ring`; `G:K group`; `V:B group`; `e:A->B->B`; `W:C group`;
    `e':A->C->C`; `act:K->B->B`; `act':K->C->C`; `f:B->C`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [irreducible_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(V,e):B group#(A->B->B)`;
                 `(W,e'):C group#(A->C->C)`; `act:K->B->B`; `act':K->C->C`;
                 `f:B->C`] GROUP_MODULE_ISOMORPHISM_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':C->B` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[irreducible_group_module; FST] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[module_isomorphism; FST]) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_TRIVIALITY; isomorphic_group];
    ALL_TAC] THEN
  X_GEN_TAC `s:C->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `(W,e'):C group#(A->C->C)`;
                 `(V,e):B group#(A->B->B)`; `act':K->C->C`; `act:K->B->B`;
                 `f':C->B`; `s:C->bool`] GROUP_SUBMODULE_IMAGE_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (f':C->B) s`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:C->bool) subgroup_of W` MP_TAC THENL
   [ASM_SMT_TAC[group_submodule; SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  REWRITE_TAC[subgroup_of] THEN
  SUBGOAL_THEN
   `(f':C->B)(group_id W) = group_id V /\
    IMAGE f' (group_carrier W) = group_carrier V /\
    (!x y. x IN group_carrier W /\ y IN group_carrier W /\ f' x = f' y
           ==> x = y)`
  MP_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM; group_homomorphism]; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN SET_TAC[]);;

(* ========================================================================= *)
(* General: shift_vector is a group-module isomorphism from the free         *)
(* module with the matrix action to the ring vectors with the                *)
(* matrix-vector action.                                                     *)
(* ========================================================================= *)

let GROUP_MODULE_HOMOMORPHISM_SHIFT_VECTOR_MATRIX_ACTION = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N).
        group_module_homomorphism a G
         (free_module a {i | i < dimindex(:N)},
          ring_vector_module a:(A^N)group#(A->A^N->A^N))
         (matrix_action a r,(\g. ring_matrix_vector_mul a (r g)))
         shift_vector /\
        module_isomorphism a
         (free_module a {i | i < dimindex(:N)},
          ring_vector_module a:(A^N)group#(A->A^N->A^N))
         shift_vector`,
  REWRITE_TAC[group_module_homomorphism; MODULE_ISOMORPHISM_SHIFT_VECTOR;
              MODULE_HOMOMORPHISM_SHIFT_VECTOR; matrix_action;
              SHIFT_VECTOR_UNSHIFT_VECTOR]);;

(* ========================================================================= *)
(* General: the character of the matrix-vector action on ring vectors        *)
(* is the matrix trace.                                                      *)
(* ========================================================================= *)

let GROUP_CHARACTER_RING_VECTOR_MODULE = prove
 (`!(a:A ring) (G:H group) (r:H->A^N^N) g.
        ~(ring_1 a = ring_0 a) /\
        group_homomorphism (G,general_linear_group a) r /\
        g IN group_carrier G
        ==> group_character a G
              (ring_vector_module a:(A^N)group#(A->A^N->A^N))
              (\g. ring_matrix_vector_mul a (r g)) g =
            ring_matrix_trace a (r g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`a:A ring`; `G:H group`; `free_module (a:A ring) {i | i < dimindex(:N)}`;
    `ring_vector_module a:(A^N)group#(A->A^N->A^N)`;
    `matrix_action (a:A ring) (r:H->A^N^N)`;
    `\g. ring_matrix_vector_mul (a:A ring) ((r:H->A^N^N) g)`;
    `shift_vector:(num->A)->A^N`;
    `IMAGE (free_module_basis (a:A ring) {i | i < dimindex(:N)})
           {i | i < dimindex(:N)}`;
    `g:H`] GROUP_CHARACTER_ISOMORPHISM) THEN
  ASM_SIMP_TAC[GROUP_CHARACTER_MATRIX_ACTION;
               GROUP_MODULE_HOMOMORPHISM_SHIFT_VECTOR_MATRIX_ACTION;
               MODULE_BASIS_FREE_MODULE; FINITE_IMAGE; FINITE_NUMSEG_LT;
               GROUP_MODULE_MATRIX_ACTION; RING_VECTOR_MODULE_GROUP_MODULE]);;

(* ========================================================================= *)
(* General: two unit-valued characters give the diagonal 2 x 2               *)
(* representation.                                                           *)
(* ========================================================================= *)

let GENERAL_LINEAR_GROUP_HOMOMORPHISM_DIAGONAL_2 = prove
 (`!(a:A ring) (G:K group) (chi1:K->A) chi2.
        group_homomorphism(G,unit_group a) chi1 /\
        group_homomorphism(G,unit_group a) chi2
        ==> group_homomorphism(G,general_linear_group a)
             (\g. ring_mat2 (chi1 g) (ring_0 a) (ring_0 a) (chi2 g))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (chi1:K->A) x IN ring_carrier a /\ ring_unit a (chi1 x) /\
            (chi2:K->A) x IN ring_carrier a /\ ring_unit a (chi2 x)`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL;
                 RING_UNIT_MUL];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ;
                 RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL]]);;

(* ========================================================================= *)
(* General: in characteristic not 2, a 2 x 2 representation whose trace      *)
(* is the sum of two unit-valued characters is reducible (Brauer-Nesbitt     *)
(* in dimension 2 against the diagonal representation).                      *)
(* ========================================================================= *)

let NOT_IRREDUCIBLE_MATRIX_ACTION_OF_TRACE_SUM_CHARACTERS_2 = prove
 (`!(a:A ring) (G:K group) (r:K->A^2^2) (chi1:K->A) chi2.
        field a /\ ~(ring_char a = 2) /\
        group_homomorphism(G,general_linear_group a) r /\
        group_homomorphism(G,unit_group a) chi1 /\
        group_homomorphism(G,unit_group a) chi2 /\
        (!g. g IN group_carrier G
             ==> ring_matrix_trace a (r g) = ring_add a (chi1 g) (chi2 g))
        ==> ~irreducible_group_module a G
               (free_module a {i | i < dimindex(:2)}) (matrix_action a r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `D = \g:K. ring_mat2 ((chi1:K->A) g) (ring_0 a) (ring_0 a)
                        ((chi2:K->A) g)` THEN
  SUBGOAL_THEN `group_homomorphism(G,general_linear_group a) (D:K->A^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_DIAGONAL_2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> (chi1:K->A) x IN ring_carrier a /\ (chi2:K->A) x IN ring_carrier a`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                                UNIT_GROUP; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `irreducible_group_module a G
     (ring_vector_module a:(A^2)group#(A->A^2->A^2))
     (\g. ring_matrix_vector_mul a ((r:K->A^2^2) g))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`a:A ring`; `G:K group`;
      `free_module (a:A ring) {i | i < dimindex(:2)}`;
      `ring_vector_module a:(A^2)group#(A->A^2->A^2)`;
      `matrix_action (a:A ring) (r:K->A^2^2)`;
      `\g. ring_matrix_vector_mul (a:A ring) ((r:K->A^2^2) g)`;
      `shift_vector:(num->A)->A^2`] IRREDUCIBLE_GROUP_MODULE_ISOMORPHISM) THEN
    ASM_SIMP_TAC[GROUP_MODULE_HOMOMORPHISM_SHIFT_VECTOR_MATRIX_ACTION;
                 RING_VECTOR_MODULE_GROUP_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension a (ring_vector_module a:(A^2)group#(A->A^2->A^2)) = 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`;
                   `ring_vector_module a:(A^2)group#(A->A^2->A^2)`;
                   `{i:num | i < dimindex(:2)}`]
       MODULE_DIMENSION_ISOMORPHIC_FREE_MODULE) THEN
    REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; MODULE_RING_VECTOR_MODULE;
                DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
    REWRITE_TAC[ISOMORPHIC_MODULE_GEN] THEN
    MP_TAC(INST_TYPE [`:2`,`:N`] (ISPEC `a:A ring`
      MODULE_ISOMORPHISM_SHIFT_VECTOR)) THEN
    REWRITE_TAC[DIMINDEX_2] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[PAIR] (ISPECL
   [`a:A ring`; `G:K group`;
    `FST(ring_vector_module a:(A^2)group#(A->A^2->A^2))`;
    `SND(ring_vector_module a:(A^2)group#(A->A^2->A^2))`;
    `FST(ring_vector_module a:(A^2)group#(A->A^2->A^2))`;
    `SND(ring_vector_module a:(A^2)group#(A->A^2->A^2))`;
    `\g. ring_matrix_vector_mul (a:A ring) ((r:K->A^2^2) g)`;
    `\g. ring_matrix_vector_mul (a:A ring) ((D:K->A^2^2) g)`]
   BRAUER_NESBITT_DIMENSION_2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[IRREDUCIBLE_IMP_SEMISIMPLE_GROUP_MODULE;
                 FINITELY_GENERATED_RING_VECTOR_MODULE;
                 GROUP_CHARACTER_RING_VECTOR_MODULE; FIELD_NONTRIVIAL] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SEMISIMPLE_MAT2_DIAGONAL THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "D" THEN REWRITE_TAC[RING_MAT2_COMPONENT];
      X_GEN_TAC `g:K` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A^2->A^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `irreducible_group_module a G
     (ring_vector_module a:(A^2)group#(A->A^2->A^2))
     (\g. ring_matrix_vector_mul a ((D:K->A^2^2) g))`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`a:A ring`; `G:K group`;
      `ring_vector_module a:(A^2)group#(A->A^2->A^2)`;
      `ring_vector_module a:(A^2)group#(A->A^2->A^2)`;
      `\g. ring_matrix_vector_mul (a:A ring) ((r:K->A^2^2) g)`;
      `\g. ring_matrix_vector_mul (a:A ring) ((D:K->A^2^2) g)`;
      `f:A^2->A^2`] IRREDUCIBLE_GROUP_MODULE_ISOMORPHISM) THEN
    ASM_SIMP_TAC[RING_VECTOR_MODULE_GROUP_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `G:K group`; `D:K->A^2^2`; `1`]
    MAT2_DIAGONAL_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN
    REWRITE_TAC[RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[irreducible_group_module] THEN
  DISCH_THEN(MP_TAC o SPEC `{v:A^2 | ring_vector a v /\ v$1 = ring_0 a}` o
    CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP] THEN
  REWRITE_TAC[EXTENSION; IN_SING; IN_ELIM_THM; DE_MORGAN_THM;
              NOT_FORALL_THM] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `(lambda i. if i = 1 then ring_0 a else ring_1 a):A^2`;
    EXISTS_TAC `(lambda i. if i = 1 then ring_1 a else ring_0 a):A^2`] THEN
  SIMP_TAC[ring_vector; CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_0; RING_1] THEN
  ASM_SMT_TAC[FIELD_NONTRIVIAL]);;

(* ========================================================================= *)
(* General: if trace and determinant of a 2 x 2 Galois representation        *)
(* are chi1 + chi2 and chi1 chi2 at Frobenius elements outside s, the        *)
(* determinant is chi1 chi2 everywhere and Frobenius powers are dense        *)
(* modulo the common kernel, then the trace is chi1 + chi2 everywhere.       *)
(* ========================================================================= *)

let FROBENIUS_POWER_DENSE_TRACE_SUM_CHARACTERS = prove
 (`!(K:C ring) (a:A ring) (rho:(C->C)->A^2^2) (chi1:(C->C)->A) chi2 s.
        field a /\
        group_homomorphism
         (galois_group(subfield_generated K {},K) I,
          general_linear_group a) rho /\
        group_homomorphism
         (galois_group(subfield_generated K {},K) I,unit_group a)
         chi1 /\
        group_homomorphism
         (galois_group(subfield_generated K {},K) I,unit_group a)
         chi2 /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated K {},K) I)
             ==> ring_matrix_det a (rho g) = ring_mul a (chi1 g) (chi2 g)) /\
        (!l v m t.
            prime l /\ ~(l IN s) /\ valuation_lies_over K (v,m) l /\
            is_frobenius_at (subfield_generated K {},K) I (v,m) l t
            ==> ring_matrix_trace a (rho t) = ring_add a (chi1 t) (chi2 t)) /\
        frobenius_power_dense K s
         {g | g IN group_carrier
                     (galois_group(subfield_generated K {},K) I) /\
              rho g = group_id(general_linear_group a) /\
              chi1 g = ring_1 a /\ chi2 g = ring_1 a}
        ==> !g. g IN group_carrier
                       (galois_group(subfield_generated K {},K) I)
                ==> ring_matrix_trace a (rho g) =
                    ring_add a (chi1 g) (chi2 g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `GG = galois_group(subfield_generated (K:C ring) {},K) (I:C->C)` THEN
  ABBREV_TAC
   `D = \g:C->C. ring_mat2 ((chi1:(C->C)->A) g) (ring_0 a) (ring_0 a)
                           ((chi2:(C->C)->A) g)` THEN
  SUBGOAL_THEN
   `group_homomorphism(GG,general_linear_group a) (D:(C->C)->A^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_DIAGONAL_2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier GG
        ==> (chi1:(C->C)->A) x IN ring_carrier a /\ ring_unit a (chi1 x) /\
            (chi2:(C->C)->A) x IN ring_carrier a /\ ring_unit a (chi2 x)`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                                UNIT_GROUP; IN_ELIM_THM]) THEN
    ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g y. g IN group_carrier GG /\ ring_vector a (y:A^2)
          ==> ring_matrix_vector_mul a ((D:(C->C)->A^2^2) g) y =
              lambda i. if i = 1 then ring_mul a ((chi1:(C->C)->A) g) (y$1)
                        else ring_mul a ((chi2:(C->C)->A) g) (y$2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ring_vector; DIMINDEX_2; FORALL_2] o
      check (fun th -> is_comb(concl th) &&
                       fst(dest_const(fst(strip_comb(concl th)))) =
                       "ring_vector")) THEN
    STRIP_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
             RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
    EXPAND_TAC "D" THEN
    ASM_SIMP_TAC[RING_SUM_1_2; RING_MAT2_COMPONENT; RING_MUL; RING_0;
                 RING_MUL_LZERO; RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  X_GEN_TAC `sg:C->C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`K:C ring`; `a:A ring`;
    `FST(ring_vector_module a:(A^2)group#(A->A^2->A^2))`;
    `SND(ring_vector_module a:(A^2)group#(A->A^2->A^2))`;
    `\g. ring_matrix_vector_mul (a:A ring) ((D:(C->C)->A^2^2) g)`;
    `rho:(C->C)->A^2^2`; `s:num->bool`; `sg:C->C`]
   REPRESENTATION_CAYLEY_HAMILTON_OF_FROBENIUS_POWER_DENSE) THEN
  REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[RING_VECTOR_MODULE_GROUP_MODULE] THEN
  REWRITE_TAC[ring_vector_module; RING_VECTOR_GROUP; IN_ELIM_THM; group_div;
              FST; SND] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`l:num`; `v:C->bool`; `w:C->bool`; `t:C->C`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `(t:C->C) IN group_carrier GG` ASSUME_TAC THENL
       [UNDISCH_TAC
         `is_frobenius_at (subfield_generated K {},K) I
            (v,w) l (t:C->C)` THEN
        EXPAND_TAC "GG" THEN
        SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_trace a ((rho:(C->C)->A^2^2) t) =
        ring_add a ((chi1:(C->C)->A) t) ((chi2:(C->C)->A) t)`
      ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`l:num`; `v:C->bool`; `w:C->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `y:A^2` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ring_vector; DIMINDEX_2;
        FORALL_2] o check (fun th -> concl th = `ring_vector a (y:A^2)`)) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
        (ASSUME `(t:C->C) IN group_carrier GG`)) THEN
      SUBGOAL_THEN
       `ring_vector a
         ((lambda i. if i = 1
                     then ring_mul a ((chi1:(C->C)->A) t) ((y:A^2)$1)
                     else ring_mul a ((chi2:(C->C)->A) t) (y$2)):A^2)`
      ASSUME_TAC THENL
       [SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH] THEN
      CONJ_TAC THEN ASM_SIMP_TAC[RING_RULE
       `!r c1 c2 c y:A.
          c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
          y IN ring_carrier r /\ (c = c1 \/ c = c2)
          ==> ring_add r
               (ring_add r (ring_mul r c (ring_mul r c y))
                 (ring_neg r (ring_mul r (ring_add r c1 c2)
                                         (ring_mul r c y))))
               (ring_mul r (ring_mul r c1 c2) y) = ring_0 r`];
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
        (fun th -> rand(concl th) = `GG:(C->C)group`)) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        fst(dest_const(fst(strip_comb(concl th)))) =
        "frobenius_power_dense")) THEN
      REWRITE_TAC[frobenius_power_dense] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `h:C->C` THEN
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:A^2` THEN DISCH_TAC THEN EXPAND_TAC "D" THEN
      ASM_REWRITE_TAC[GSYM RING_MATRIX_1_MAT2] THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_1]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `(lambda i. if i = 1 then ring_1 a else ring_0 a):A^2`) THEN
  SIMP_TAC[ring_vector; LAMBDA_BETA; DIMINDEX_2; FORALL_2; ARITH;
           RING_0; RING_1] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
    (ASSUME `(sg:C->C) IN group_carrier GG`)) THEN
  EXPAND_TAC "D" THEN
  REPEAT(CHANGED_TAC(ASM_SIMP_TAC
   [RING_MATRIX_VECTOR_MUL_COMPONENT; CART_EQ; LAMBDA_BETA; DIMINDEX_2;
    FORALL_2; ARITH; RING_SUM_1_2; RING_MAT2_COMPONENT; RING_MUL; RING_0;
    RING_1; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
    RING_MUL_RID])) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC(INTEGRAL_DOMAIN_RULE
   `!r c1 c2 t:A.
      integral_domain r /\ c1 IN ring_carrier r /\ c2 IN ring_carrier r /\
      t IN ring_carrier r /\ ~(c1 = ring_0 r)
      ==> ring_add r (ring_add r (ring_mul r c1 c1)
                       (ring_neg r (ring_mul r t c1)))
                     (ring_mul r c1 c2) = ring_0 r
          ==> t = ring_add r c1 c2`) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; ring_matrix_trace; RING_SUM] THEN
  ASM_SMT_TAC[FIELD_UNIT]);;

(* ========================================================================= *)
(* K is any algebraically closed field of characteristic 0 that is Galois    *)
(* over its prime field (the convention of FLT/torsionembedding.ml). Stated  *)
(* for p odd (~(p = 2)).                                                     *)
(* Proof: with omega = det of the mod-p representation and                   *)
(* chi = omega^((p - 2) i), the congruences give trace = chi + chi omega     *)
(* at Frobenius elements; density gives it everywhere and the 2 x 2          *)
(* Brauer-Nesbitt lemma above makes the representation reducible.            *)
(* ========================================================================= *)

let NOT_IS_EVENTUALLY_EISENSTEIN_OF_MOD_REP_IS_IRREDUCIBLE = prove
 (`!(K:A ring) p A1 A2 A3 A4 A6 (S0:num->bool) i
    (m:((num->num)->int)->bool).
        algebraically_closed_field K /\ ring_char K = 0 /\
        galois_extension(subfield_generated K {},K) I /\
        prime p /\ ~(p = 2) /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_mod_rep_irreducible K (A1,A2,A3,A4,A6) p /\
        FINITE S0 /\ (p - 1) divides (2 * i) /\
        ring_ideal hecke_alg m /\ ~(m = ring_carrier hecke_alg) /\
        ring_of_num hecke_alg p IN m /\
        (!l. prime l /\ ~(l IN S0) /\
             ec_good_prime_for (A1,A2,A3,A4,A6) l
             ==> ring_sub hecke_alg (hecke_gen l)
                   (ring_of_int hecke_alg
                     (&l pow i * ec_ap (A1,A2,A3,A4,A6) l)) IN m)
        ==> ~is_eventually_eisenstein m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_eventually_eisenstein; NOT_EXISTS_THM] THEN
  X_GEN_TAC `S:num->bool` THEN STRIP_TAC THEN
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
      `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`;
      `p:num`] EC_TORSION_BASIS_EXISTS) THEN
  ASM_SIMP_TAC[DIVIDES_ZERO; PRIME_IMP_NZ] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option`
    (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  ABBREV_TAC
   `GG = galois_group(subfield_generated K {},K) (I:A->A)` THEN
  ABBREV_TAC
   `rho = ec_galois_rep
           (K,ring_of_int K A1,ring_of_int K A2,ring_of_int K A3,
            ring_of_int K A4,ring_of_int K A6) p (P,Q):(A->A)->int^2^2` THEN
  SUBGOAL_THEN
   `group_homomorphism(GG,general_linear_group(integer_mod_ring p))
      (rho:(A->A)->int^2^2)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["GG"; "rho"] THEN
    MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
        `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
        `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`;
        `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
      EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `irreducible_group_module (integer_mod_ring p) GG
      (free_module (integer_mod_ring p) {i | i < dimindex(:2)})
      (matrix_action (integer_mod_ring p) (rho:(A->A)->int^2^2))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["GG"; "rho"] THEN
    REWRITE_TAC[GSYM galois_rep_irreducible] THEN
    MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
        `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
        `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`;
        `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
      EC_GALOIS_IRREDUCIBLE_REP) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `ec_mod_rep_irreducible (K:A ring) (A1,A2,A3,A4,A6) p` THEN
    REWRITE_TAC[ec_mod_rep_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(integer_mod_ring p) /\
        ~(x = ring_0(integer_mod_ring p))
        ==> ring_pow (integer_mod_ring p) x (p - 1) =
            ring_1(integer_mod_ring p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`integer_mod_ring p`; `x:int`] FINITE_FIELD_POW_CARD_1) THEN
    ASM_SIMP_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING;
                 CARD_INTEGER_MOD_RING; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. group_homomorphism(GG,unit_group(integer_mod_ring p))
         (\g. ring_pow (integer_mod_ring p)
               (ring_matrix_det (integer_mod_ring p)
                 ((rho:(A->A)->int^2^2) g)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`GG:(A->A)group`;
                   `general_linear_group(integer_mod_ring p):(int^2^2)group`;
                   `unit_group(integer_mod_ring p)`;
                   `rho:(A->A)->int^2^2`;
                   `ring_matrix_det(integer_mod_ring p):int^2^2->int`]
      GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`GG:(A->A)group`; `unit_group(integer_mod_ring p)`;
                   `unit_group(integer_mod_ring p)`;
                   `ring_matrix_det(integer_mod_ring p) o
                    (rho:(A->A)->int^2^2)`;
                   `\x. group_pow (unit_group(integer_mod_ring p)) x n`]
      GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP] THEN
    REWRITE_TAC[o_DEF; UNIT_GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier GG
        ==> ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g) IN
            ring_carrier(integer_mod_ring p) /\
            ~(ring_matrix_det (integer_mod_ring p) (rho g) =
              ring_0(integer_mod_ring p))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`GG:(A->A)group`;
                   `general_linear_group(integer_mod_ring p):(int^2^2)group`;
                   `unit_group(integer_mod_ring p)`;
                   `rho:(A->A)->int^2^2`;
                   `ring_matrix_det(integer_mod_ring p):int^2^2->int`]
      GROUP_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `g:A->A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
                 FIELD_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier GG
        ==> ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g) =
            ring_mul (integer_mod_ring p)
             (ring_pow (integer_mod_ring p)
               (ring_matrix_det (integer_mod_ring p) (rho g)) ((p - 2) * i))
             (ring_pow (integer_mod_ring p)
               (ring_matrix_det (integer_mod_ring p) (rho g))
               ((p - 2) * i + 1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(g:A->A) IN group_carrier GG`)) THEN
    ABBREV_TAC
     `d = ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g)` THEN
    ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `c:num` o REWRITE_RULE[divides] o
      check (fun th -> concl th = `(p - 1) divides (2 * i)`)) THEN
    MP_TAC(NUM_RING
     `!a b c i. 2 * i = a * c ==> b * i + (b * i + 1) = a * (b * c) + 1`) THEN
    DISCH_THEN(MP_TAC o SPECL [`p - 1`; `p - 2`; `c:num`; `i:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1] THEN
    ASM_SIMP_TAC[RING_POW_MUL] THEN
    ASM_SIMP_TAC[RING_POW_ONE; RING_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC
   `s' = (S:num->bool) UNION S0 UNION {l | l <= p} UNION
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
   `!l. prime l /\ ~(l IN s')
        ==> ~(l divides p) /\
            ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
            ~(l = p) /\ ~(l IN S) /\ ~(l IN S0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN EXPAND_TAC "s'" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM; NOT_LE] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_SIMP_TAC[PRIME_IMP_NZ] THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (K:A ring) {}`; `K:A ring`;
      `I:A->A`; `ring_of_int K A1:A`; `ring_of_int K A2:A`;
      `ring_of_int K A3:A`; `ring_of_int K A4:A`; `ring_of_int K A6:A`;
      `p:num`; `P:(A#A)option`; `Q:(A#A)option`]
    EC_GALOIS_REP_FINITE_LEVEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[I_THM; PRIME_IMP_NZ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[galois_rep_finite_level; I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (K:A ring) {}`;
                 `K:A ring`; `s0:A->bool`]
    FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frobenius_power_dense K s'
     {g | g IN group_carrier GG /\
          (rho:(A->A)->int^2^2) g =
          group_id(general_linear_group(integer_mod_ring p)) /\
          ring_pow (integer_mod_ring p)
           (ring_matrix_det (integer_mod_ring p) (rho g)) ((p - 2) * i) =
          ring_1(integer_mod_ring p) /\
          ring_pow (integer_mod_ring p)
           (ring_matrix_det (integer_mod_ring p) (rho g))
           ((p - 2) * i + 1) =
          ring_1(integer_mod_ring p)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "GG" THEN MATCH_MP_TAC FROBENIUS_POWER_DENSE_OF_LE_KER THEN
    EXISTS_TAC `e1:A->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:A->A` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(rho:(A->A)->int^2^2) g =
      group_id(general_linear_group(integer_mod_ring p))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1; RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN S) /\ ~(l IN S0) /\
        ec_good_prime_for (A1,A2,A3,A4,A6) l
        ==> (&p:int) divides
            (&l pow i * ec_ap (A1,A2,A3,A4,A6) l - (&l + &1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`hecke_alg`; `m:((num->num)->int)->bool`]
      RING_OF_INT_PROPER_IDEAL_PRIME_DIVIDES) THEN
    ASM_REWRITE_TAC[RING_OF_INT_OF_NUM] THEN CONJ_TAC THENL
     [REWRITE_TAC[proper_ideal; PSUBSET] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `hecke_gen l IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_int hecke_alg (&l + &1:int) =
      poly_const integer_ring (&l + &1:int)`
    ASSUME_TAC THENL
     [REWRITE_TAC[hecke_alg; RING_OF_INT_POLY_RING; INTEGER_RING_OF_INT;
                  I_THM];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INT_SUB] THEN
    MP_TAC(ISPECL
     [`hecke_alg`; `hecke_gen l`;
      `ring_of_int hecke_alg (&l pow i * ec_ap (A1,A2,A3,A4,A6) l)`;
      `ring_of_int hecke_alg (&l + &1:int)`]
     (RING_RULE
       `!r a x y:A.
          a IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r
          ==> ring_sub r x y =
              ring_sub r (ring_sub r a y) (ring_sub r a x)`)) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:int.
      (&p:int) divides (y pow i * x - (y + &1)) /\
      ~(ring_of_int (integer_mod_ring p) y = ring_0(integer_mod_ring p))
      ==> ring_of_int (integer_mod_ring p) x =
          ring_add (integer_mod_ring p)
           (ring_pow (integer_mod_ring p)
             (ring_of_int (integer_mod_ring p) y) ((p - 2) * i))
           (ring_pow (integer_mod_ring p)
             (ring_of_int (integer_mod_ring p) y) ((p - 2) * i + 1))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_of_int (integer_mod_ring p) ((y:int) pow i * x - (y + &1)) =
      ring_0(integer_mod_ring p)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[RING_OF_INT_EQ_0; INTEGER_MOD_RING_CHAR]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_POW;
                RING_OF_INT_ADD; RING_OF_INT_1] THEN
    ABBREV_TAC `d0 = ring_of_int (integer_mod_ring p) y` THEN
    ABBREV_TAC `t0 = ring_of_int (integer_mod_ring p) x` THEN
    SUBGOAL_THEN
     `d0 IN ring_carrier(integer_mod_ring p) /\
      t0 IN ring_carrier(integer_mod_ring p)`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["d0"; "t0"] THEN REWRITE_TAC[RING_OF_INT];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul (integer_mod_ring p)
        (ring_pow (integer_mod_ring p) d0 ((p - 2) * i))
        (ring_pow (integer_mod_ring p) d0 i) = ring_1(integer_mod_ring p)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
      SUBGOAL_THEN `(p - 2) * i + i = (p - 1) * i` SUBST1_TAC THENL
       [SUBGOAL_THEN `p - 1 = (p - 2) + 1` SUBST1_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
          REWRITE_TAC[RIGHT_ADD_DISTRIB; MULT_CLAUSES]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_POW] THEN
    MATCH_MP_TAC(RING_RULE
     `!r X Y t0 d0:A.
        X IN ring_carrier r /\ Y IN ring_carrier r /\ t0 IN ring_carrier r /\
        d0 IN ring_carrier r /\
        ring_sub r (ring_mul r X t0) (ring_add r d0 (ring_1 r)) = ring_0 r /\
        ring_mul r Y X = ring_1 r
        ==> t0 = ring_add r Y (ring_mul r Y d0)`) THEN
    EXISTS_TAC `ring_pow (integer_mod_ring p) d0 i` THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v w t.
      prime l /\ ~(l IN s') /\ valuation_lies_over K (v,w) l /\
      is_frobenius_at (subfield_generated K {},K) I (v,w) l t
      ==> ring_matrix_trace (integer_mod_ring p)
            ((rho:(A->A)->int^2^2) t) =
          ring_add (integer_mod_ring p)
           (ring_pow (integer_mod_ring p)
             (ring_matrix_det (integer_mod_ring p) (rho t)) ((p - 2) * i))
           (ring_pow (integer_mod_ring p)
             (ring_matrix_det (integer_mod_ring p) (rho t))
             ((p - 2) * i + 1))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `w:A->bool`; `t:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `~(l divides p) /\
      ~(&l divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
      ~(l = p) /\ ~(l IN S) /\ ~(l IN S0)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(t:A->A) IN group_carrier GG` ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated K {},K) I
          (v:A->bool,w:A->bool) l (t:A->A)` THEN
      EXPAND_TAC "GG" THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                   `A6:int`; `l:num`; `p:num`; `P:(A#A)option`;
                   `Q:(A#A)option`; `v:A->bool`; `w:A->bool`; `t:A->A`]
      EC_GALOIS_REP_FROBENIUS) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INTEGER_MOD_RING_OF_INT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `(&p:int) divides (&l pow i * ec_ap (A1,A2,A3,A4,A6) l - (&l + &1))`
      MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ec_good_prime_for];
        ALL_TAC] THEN
      REWRITE_TAC[ec_ap; ec_trace] THEN
      ASM_SIMP_TAC[CARD_INTEGER_MOD_RING; PRIME_IMP_NZ;
                   INTEGER_MOD_RING_OF_INT];
      REWRITE_TAC[INTEGER_MOD_RING_OF_INT] THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> rand(concl th) = `(&l rem &p):int`)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~irreducible_group_module (integer_mod_ring p) GG
      (free_module (integer_mod_ring p) {i | i < dimindex(:2)})
      (matrix_action (integer_mod_ring p) (rho:(A->A)->int^2^2))`
  MP_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`integer_mod_ring p`; `GG:(A->A)group`; `rho:(A->A)->int^2^2`;
      `\g. ring_pow (integer_mod_ring p)
            (ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g))
            ((p - 2) * i)`;
      `\g. ring_pow (integer_mod_ring p)
            (ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g))
            ((p - 2) * i + 1)`]
     NOT_IRREDUCIBLE_MATRIX_ACTION_OF_TRACE_SUM_CHARACTERS_2) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
      (fun th -> rand(concl th) = `GG:(A->A)group`)) THEN
    BETA_TAC THEN MATCH_MP_TAC(BETA_RULE(ISPECL
     [`K:A ring`; `integer_mod_ring p`; `rho:(A->A)->int^2^2`;
      `\g. ring_pow (integer_mod_ring p)
            (ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g))
            ((p - 2) * i)`;
      `\g. ring_pow (integer_mod_ring p)
            (ring_matrix_det (integer_mod_ring p) ((rho:(A->A)->int^2^2) g))
            ((p - 2) * i + 1)`;
      `s':num->bool`]
     FROBENIUS_POWER_DENSE_TRACE_SUM_CHARACTERS)) THEN
    ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING];
    ASM_REWRITE_TAC[]]);;

prioritize_real();;

the_interface := eventuallyeisenstein_saved_interface;;
