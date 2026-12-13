(* ========================================================================= *)
(* The Hecke relation of a cusp form on GL2 of the adeles of the rationals   *)
(* as a pointwise relation on the upper half plane, for any weight and any   *)
(* central character, without holomorphy.                                    *)
(*                                                                           *)
(* Let (f,xi,s) be a realization (smooth_cusp_realization_at, work/          *)
(* cusprealization.ml) of a raw eigensystem (N,a,b) over rational_field at   *)
(* production pins with any domain, N an ideal of the integers, w the real   *)
(* place, and for z in the upper half plane let                              *)
(*                                                                           *)
(*      v(z) = f(arch_gl_incl_at rational_field w [Im z, Re z; 0, 1])        *)
(*                                                                           *)
(* be the value of f on the Iwasawa section (the matrix is written           *)
(* (lambda i j. Cx(iwasawa_section_gl z$i$j)), as in FLT/cuspgeneral.ml).    *)
(* Then, for &0 < Im z:                                                      *)
(*                                                                           *)
(*  LT_DESCENT_PERIODIC             v(z + 1) = v(z)                          *)
(*  LT_DESCENT_INTEGER_TRANSLATION  v(z + x) = v(z) for every integer x      *)
(*                                                                           *)
(* and, if N is not zero, for every prime p that does not divide the norm    *)
(* of N and whose ideal (p) = ideal_generated (ring_of_integers              *)
(* rational_field) {&p} is not in s:                                         *)
(*                                                                           *)
(*  LT_HECKE_POINTWISE       a (p) v(z) = b (p) v(p z) +                     *)
(*                                        sum_(k < p) v((z - k) / p)         *)
(*  LT_HECKE_POINTWISE_PLUS  the same with v((z + k) / p)                    *)
(*  LT_HECKE_POINTWISE_CLASSICAL, LT_HECKE_POINTWISE_CLASSICAL_PLUS          *)
(*      if b (p) = om / p, then for Phi(z) = v(z) / sqrt(Im z) and           *)
(*      F(z) = v(z) / Im z:                                                  *)
(*        a (p) Phi(z) = (om Phi(p z) + sum_k Phi((z - k) / p)) / sqrt p     *)
(*        a (p) F(z) = om F(p z) + (1 / p) sum_k F((z - k) / p)              *)
(*  LT_HECKE_POINTWISE_HECKEW                                                *)
(*      if b (p) = chi p / p and chi 1 = 1, then heckew chi p 1 F = a (p) F  *)
(*      on the upper half plane (heckew: FLT/mf_heckechar.ml)                *)
(*                                                                           *)
(* (sums over k in 0..p-1). Neither the weight at the real place nor         *)
(* holomorphy nor continuity of f is assumed, and p = 3 is not excluded.     *)
(* Of the realization only four properties are used                          *)
(* (LTHP_REALIZATION_CLAUSES, LTHP_HECKE_SPLIT_SUM): f is invariant under    *)
(* GL2 of the rationals on the left and under the level group on the right,  *)
(* the scalar matrix of det(hecke_generator (p)) acts by b (p), and the      *)
(* Hecke sum over the representatives diag(1,pi) and [pi c; 0 1], c in a     *)
(* system of residues modulo p, is a (p) f. The relation in terms of these   *)
(* four properties is LT_HECKE_POINTWISE_CLAUSES, and                        *)
(* LT_HECKE_POINTWISE_TRANSLATE is the same relation for                     *)
(* v_h(z) = f(incl(z) h), h in GL2 of the adeles, when the right translate   *)
(* of f by h is again invariant under the level group and satisfies the      *)
(* Hecke sum.                                                                *)
(*                                                                           *)
(* The file FLT/cuspheckedescent.ml proves the case b (p) = chi_-3(p) / p    *)
(* of LT_HECKE_POINTWISE, in the form for F, inside the proof of             *)
(* WEIGHT_ONE_CUSP_FORM_HECKE_RELATION, where periodicity comes from the     *)
(* q-expansion of the holomorphic form. The lemmas of that proof, top-level  *)
(* theorems of FLT/cuspheckedescent.ml, are used here; periodicity is        *)
(* proved from the two invariances (ARCH_FIN_TRANSFER with the matrix [1 x;  *)
(* 0 1]). No definitions.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 18 theorems of this file are kept.  *)

needs "FLT/cuspheckedescent.ml";;

let ltheckepointwise_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Translations by integers. The matrix [1 x; 0 1], x an integer, at the     *)
(* finite places lies in the level group; so a function that is left         *)
(* invariant under GL2 of the rationals and right invariant under the        *)
(* level group has v(z + x) = v(z) on the Iwasawa section.                   *)
(* ------------------------------------------------------------------------- *)

let LTHP_FINITE_ADELE_MAP_NUM = prove
 (`finite_adele_map (ring_of_integers rational_field,rational_field) I
     (&0:real) =
   ring_0(finite_adele_ring(ring_of_integers rational_field)) /\
   finite_adele_map (ring_of_integers rational_field,rational_field) I
     (&1:real) =
   ring_1(finite_adele_ring(ring_of_integers rational_field))`,
  MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
           RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES]);;

let LTHP_UNIPOTENT_LEVEL_ONE = prove
 (`!(N:real->bool) (x:real).
        ring_ideal (ring_of_integers rational_field) N /\ integer x
        ==> ((lambda i j.
                (if i = j then ring_1 (infinite_adele_ring rational_field)
                 else ring_0 (infinite_adele_ring rational_field)),
                finite_adele_map
                  (ring_of_integers rational_field,rational_field) I
                  ((ring_mat2 (&1) x (&0) (&1):real^2^2)$i$j))
             :(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
            IN adelic_level_one rational_field N INTER
               {g | g IN group_carrier
                          (general_linear_group(adele_ring rational_field)) /\
                    ((lambda i j. FST(g$i$j))
                     :((real->complex)->complex)^2^2) =
                    ring_mat2 (ring_1(infinite_adele_ring rational_field))
                              (ring_0(infinite_adele_ring rational_field))
                              (ring_0(infinite_adele_ring rational_field))
                              (ring_1(infinite_adele_ring rational_field))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:real) IN ring_carrier rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RATIONAL_INTEGER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I
      (x:real) IN
    integral_finite_adeles(ring_of_integers rational_field)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`; `x:real`] FINITE_ADELE_MAP_INTEGRAL) THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; IMAGE_I;
                    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j.
        (if i = j then ring_1 (infinite_adele_ring rational_field)
         else ring_0 (infinite_adele_ring rational_field)),
        finite_adele_map
          (ring_of_integers rational_field,rational_field) I
          ((ring_mat2 (&1) x (&0) (&1):real^2^2)$i$j))
     :(((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) =
    finite_gl_embedding rational_field
     (ring_mat2
       (ring_1(finite_adele_ring(ring_of_integers rational_field)))
       (finite_adele_map
          (ring_of_integers rational_field,rational_field) I (x:real))
       (ring_0(finite_adele_ring(ring_of_integers rational_field)))
       (ring_1(finite_adele_ring(ring_of_integers rational_field))))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; finite_gl_embedding;
             RING_MAT2_COMPONENT; ARITH; LTHP_FINITE_ADELE_MAP_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2
      (ring_1(finite_adele_ring(ring_of_integers rational_field)))
      (finite_adele_map
         (ring_of_integers rational_field,rational_field) I (x:real))
      (ring_0(finite_adele_ring(ring_of_integers rational_field)))
      (ring_1(finite_adele_ring(ring_of_integers rational_field))) IN
    finite_level_one (ring_of_integers rational_field) N`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_FINITE_LEVEL_ONE_UPPER_UNIT THEN
    ASM_REWRITE_TAC[RING_UNIT_1; RING_INV_1] THEN
    MESON_TAC[INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_1];
    ALL_TAC] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `rational_field` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "finite_level_one")) (concl th))) THEN
    SIMP_TAC[finite_level_one; IN_ELIM_THM];
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; finite_gl_embedding;
             RING_MAT2_COMPONENT; FST; ARITH]]);;

let LTHP_INTEGER_TRANSLATION = prove
 (`!(f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex) (N:real->bool) (w:real->real) (x:real) (z:complex).
        ring_ideal (ring_of_integers rational_field) N /\
        w IN real_infinite_places rational_field /\
        integer x /\ &0 < Im z /\
        (!q g. q IN group_carrier
                     (general_linear_group rational_field:(real^2^2)group) /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field)
                      (ring_matrix_map (adele_map rational_field) q) g) =
                   f g) /\
        (!g y. g IN group_carrier
                     (general_linear_group(adele_ring rational_field)) /\
               y IN adelic_level_one rational_field N INTER
                    {g | g IN group_carrier
                               (general_linear_group
                                 (adele_ring rational_field)) /\
                         ((lambda i j. FST(g$i$j))
                          :((real->complex)->complex)^2^2) =
                         ring_mat2
                           (ring_1(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                           (ring_1(infinite_adele_ring rational_field))}
               ==> f(ring_matrix_mul (adele_ring rational_field) g y) = f g)
        ==> f(arch_gl_incl_at rational_field w
               ((lambda i j. Cx(iwasawa_section_gl (z + Cx x)$i$j))
                :complex^2^2)) =
            f(arch_gl_incl_at rational_field w
               ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `complex_embeddings rational_field HAS_SIZE 1` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_COMPLEX_EMBEDDINGS];
    ALL_TAC] THEN
  SUBGOAL_THEN `rational(x:real)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. rational t ==> infinite_place_embedding rational_field w t = Cx t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_COMPLEX_EMBEDDING_CX THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:real->bool`; `x:real`] LTHP_UNIPOTENT_LEVEL_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring rational_field)
     ((lambda i j.
        (if i = j then ring_1 (infinite_adele_ring rational_field)
         else ring_0 (infinite_adele_ring rational_field)),
        finite_adele_map
          (ring_of_integers rational_field,rational_field) I
          ((ring_mat2 (&1) x (&0) (&1):real^2^2)$i$j))
      :(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_INTER]) THEN
    REWRITE_TAC[IN_ELIM_THM; GENERAL_LINEAR_GROUP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring rational_field)
     (arch_gl_incl_at rational_field w
       ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN
    ASM_REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
    MESON_TAC[REAL_MAT2_ENTRIES; REAL_CX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`; `w:real->real`;
    `f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex`;
    `adelic_level_one rational_field N INTER
     {g | g IN group_carrier
                (general_linear_group(adele_ring rational_field)) /\
          ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
          ring_mat2 (ring_1(infinite_adele_ring rational_field))
                    (ring_0(infinite_adele_ring rational_field))
                    (ring_0(infinite_adele_ring rational_field))
                    (ring_1(infinite_adele_ring rational_field))}`;
    `ring_mat2 (&1) x (&0) (&1):real^2^2`;
    `ring_mat2 (Cx(&1)) (Cx x) (Cx(&0)) (Cx(&1))`;
    `(lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2`;
    `ring_matrix_1 (adele_ring rational_field)
     :(((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2`]
   ARCH_FIN_TRANSFER) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_MATRIX_MUL_RID th])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 <=>
                            (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[ring_sub; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED] THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED];
      REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX];
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID;
                  COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO;
                  COMPLEX_NEG_0; COMPLEX_ADD_RID; CX_INJ] THEN
      ASM_REAL_ARITH_TAC;
      MESON_TAC[GROUP_ID; GENERAL_LINEAR_GROUP]];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[RING_MAT2_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX;
                GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The clauses of a realization at production pins that are used: the two    *)
(* invariances and the action of the central elements det(gen P). Then       *)
(* the periodicity of v for a realization.                                   *)
(* ------------------------------------------------------------------------- *)

let LTHP_REALIZATION_CLAUSES = prove
 (`!D m d z u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s.
        production_pins rational_field D (m,d,z,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
          (f,xi,s)
        ==> (!q g. q IN group_carrier
                         (general_linear_group rational_field
                          :(real^2^2)group) /\
                   g IN group_carrier
                         (general_linear_group(adele_ring rational_field))
                   ==> f(ring_matrix_mul (adele_ring rational_field)
                          (ring_matrix_map (adele_map rational_field) q) g) =
                       f g) /\
            (!g y. g IN group_carrier
                         (general_linear_group(adele_ring rational_field)) /\
                   y IN adelic_level_one rational_field N INTER
                        {g | g IN group_carrier
                                   (general_linear_group
                                     (adele_ring rational_field)) /\
                             ((lambda i j. FST(g$i$j))
                              :((real->complex)->complex)^2^2) =
                             ring_mat2
                               (ring_1(infinite_adele_ring rational_field))
                               (ring_0(infinite_adele_ring rational_field))
                               (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))}
                   ==> f(ring_matrix_mul (adele_ring rational_field) g y) =
                       f g) /\
            (!P g. prime_ideal (ring_of_integers rational_field) P /\
                   ~(P = {ring_0 rational_field}) /\ ~(P IN s) /\
                   g IN group_carrier
                         (general_linear_group(adele_ring rational_field))
                   ==> f(ring_matrix_mul (adele_ring rational_field)
                          (ring_matrix_scalar (adele_ring rational_field)
                            (ring_matrix_det (adele_ring rational_field)
                              (hecke_generator rational_field P))) g) =
                       b P * f g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[smooth_cusp_realization_at; adelic_cusp_form;
              automorphic_function; production_pins] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]);;

let LT_DESCENT_INTEGER_TRANSLATION = prove
 (`!D m d zc u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s (w:real->real).
        production_pins rational_field D (m,d,zc,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,zc,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        w IN real_infinite_places rational_field
        ==> !(x:real) (z:complex).
              integer x /\ &0 < Im z
              ==> f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl (z + Cx x)$i$j))
                      :complex^2^2)) =
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun pins -> FIRST_ASSUM(fun real ->
    STRIP_ASSUME_TAC(MATCH_MP LTHP_REALIZATION_CLAUSES (CONJ pins real)))) THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LTHP_INTEGER_TRANSLATION THEN
  EXISTS_TAC `N:real->bool` THEN ASM_REWRITE_TAC[]);;

let LT_DESCENT_PERIODIC = prove
 (`!D m d zc u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s (w:real->real).
        production_pins rational_field D (m,d,zc,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,zc,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        w IN real_infinite_places rational_field
        ==> !z:complex.
              &0 < Im z
              ==> f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl (z + Cx(&1))$i$j))
                      :complex^2^2)) =
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LT_DESCENT_INTEGER_TRANSLATION) THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* The numbers 0, ..., p - 1 are a system of residues modulo p, and the      *)
(* Hecke sum of a realization over the representatives diag(1,pi) and        *)
(* [pi c; 0 1], c in some system of residues modulo p.                       *)
(* ------------------------------------------------------------------------- *)

let LTHP_RESIDUE_SYSTEM_NUMSEG = prove
 (`!p. ~(p = 0)
       ==> IMAGE (\n. &n) (0..p-1) SUBSET
           ring_carrier(ring_of_integers rational_field) /\
           !x. x IN ring_carrier(ring_of_integers rational_field)
               ==> ?!b. b IN IMAGE (\n. &n) (0..p-1) /\
                        ring_sub (ring_of_integers rational_field) x b IN
                        ideal_generated (ring_of_integers rational_field)
                          {&p:real}`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE;
                RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN
  REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u v. ring_sub (ring_of_integers rational_field) u v = u - v`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ring_sub; RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. x - &n IN
        ideal_generated (ring_of_integers rational_field) {&p:real} <=>
        (&p:int) divides (--(int_of_real x) + &n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `x - &n = real_of_int(int_of_real x - &n)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[int_sub_th; int_of_num_th; REAL_OF_INT_OF_REAL];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_IN_IDEAL_GENERATED] THEN
    REWRITE_TAC[INT_ARITH `--a + n:int = --(a - n)`; INT_DIVIDES_RNEG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`--(int_of_real x)`; `p:num`] INT_NEG_RESIDUE_UNIQUE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(p = 0) ==> (n <= p - 1 <=> n < p)`] THEN
  ASM_MESON_TAC[]);;

let LTHP_HECKE_SPLIT_SUM = prove
 (`!D m d z u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s.
        production_pins rational_field D (m,d,z,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
          (f,xi,s)
        ==> !p P W.
              ring_ideal (ring_of_integers rational_field) N /\ prime p /\
              P = ideal_generated (ring_of_integers rational_field)
                    {&p:real} /\
              W = finite_adele_map
                    (ring_of_integers rational_field,rational_field) I
                    (@w. w IN ring_carrier(ring_of_integers rational_field) /\
                         ~(w = ring_0 rational_field) /\
                         dedekind_valuation
                           (ring_of_integers rational_field,rational_field)
                           I P w = &1) P /\
              ~(N SUBSET P) /\ ~(P IN s)
              ==> ?c. c SUBSET
                      ring_carrier(ring_of_integers rational_field) /\
                      (!x. x IN ring_carrier(ring_of_integers rational_field)
                           ==> ?!b. b IN c /\
                                    ring_sub (ring_of_integers rational_field)
                                      x b IN P) /\
                      !g. g IN group_carrier
                                (general_linear_group
                                  (adele_ring rational_field))
                          ==> f(ring_matrix_mul (adele_ring rational_field) g
                                 (finite_gl_embedding rational_field
                                   (local_gl_embedding
                                     (ring_of_integers rational_field) P
                                     (ring_mat2
                                       (ring_1(fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers rational_field)
                                           P)))
                                       (ring_0(fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers rational_field)
                                           P)))
                                       (ring_0(fraction_ring
                                         (adic_completion_ring
                                           (ring_of_integers rational_field)
                                           P)))
                                       W)))) +
                              vsum c
                               (\b. f(ring_matrix_mul
                                       (adele_ring rational_field) g
                                       (finite_gl_embedding rational_field
                                         (local_gl_embedding
                                           (ring_of_integers rational_field)
                                           P
                                           (ring_mat2 W
                                             (finite_adele_map
                                               (ring_of_integers
                                                  rational_field,
                                                rational_field) I b P)
                                             (ring_0(fraction_ring
                                               (adic_completion_ring
                                                 (ring_of_integers
                                                   rational_field) P)))
                                             (ring_1(fraction_ring
                                               (adic_completion_ring
                                                 (ring_of_integers
                                                   rational_field)
                                                 P)))))))) =
                              a P * f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(SPEC `p:num` RAT_PRIME_IDEAL_NORM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(INST
   [`ideal_generated (ring_of_integers rational_field) {&p:real}`,
    `P:real->bool`]
   (SPEC_ALL(ISPECL
     [`rational_field`;
      `D:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
         ->bool`] SMOOTH_CUSP_HECKE_EXPLICIT))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ww:num->real->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:real->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "sum")))))))) THEN
  (* the uniformizer of the system is not 1 and is that of hecke_generator *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FRACTIONATE_IRREDUCIBLE_NE_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c ==> d <=> c ==> a /\ b ==> d`]
   RAT_HECKE_GENERATOR_LOCAL_ENTRY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(c:real->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`rational_field`;
      `ideal_generated (ring_of_integers rational_field) {&p:real}`;
      `c:real->bool`] HECKE_RESIDUE_REPS_FINITE) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  EXISTS_TAC `c:real->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
   `g:(((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2` THEN
  DISCH_TAC THEN
  USE_THEN "sum" (MP_TAC o SPEC
   `g:(((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhs o rand) LOCAL_HECKE_REPS_VSUM_SPLIT o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RAT_FINITE_ADELE_COMPONENT_INJ THEN
    EXISTS_TAC
     `ideal_generated (ring_of_integers rational_field) {&p:real}` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
    DISCH_THEN(ACCEPT_TAC o BETA_RULE)]);;

(* ------------------------------------------------------------------------- *)
(* The pointwise Hecke relation: from the four clauses, and for a            *)
(* realization.                                                              *)
(* ------------------------------------------------------------------------- *)

let LT_HECKE_POINTWISE_CLAUSES = prove
 (`!(f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex) (N:real->bool) (w:real->real) p (c:real->bool)
    (ap:complex) (bp:complex) (z:complex) P W.
        prime p /\ ring_ideal (ring_of_integers rational_field) N /\
        w IN real_infinite_places rational_field /\ &0 < Im z /\
        P = ideal_generated (ring_of_integers rational_field) {&p:real} /\
        W = finite_adele_map
              (ring_of_integers rational_field,rational_field) I
              (@w. w IN ring_carrier(ring_of_integers rational_field) /\
                   ~(w = ring_0 rational_field) /\
                   dedekind_valuation
                     (ring_of_integers rational_field,rational_field)
                     I P w = &1) P /\
        (!q g. q IN group_carrier
                     (general_linear_group rational_field:(real^2^2)group) /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field)
                      (ring_matrix_map (adele_map rational_field) q) g) =
                   f g) /\
        (!g y. g IN group_carrier
                     (general_linear_group(adele_ring rational_field)) /\
               y IN adelic_level_one rational_field N INTER
                    {g | g IN group_carrier
                               (general_linear_group
                                 (adele_ring rational_field)) /\
                         ((lambda i j. FST(g$i$j))
                          :((real->complex)->complex)^2^2) =
                         ring_mat2
                           (ring_1(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                           (ring_1(infinite_adele_ring rational_field))}
               ==> f(ring_matrix_mul (adele_ring rational_field) g y) =
                   f g) /\
        (!g. g IN group_carrier
                   (general_linear_group(adele_ring rational_field))
             ==> f(ring_matrix_mul (adele_ring rational_field)
                    (ring_matrix_scalar (adele_ring rational_field)
                      (ring_matrix_det (adele_ring rational_field)
                        (hecke_generator rational_field P))) g) =
                 bp * f g) /\
        c SUBSET ring_carrier(ring_of_integers rational_field) /\
        (!x. x IN ring_carrier(ring_of_integers rational_field)
             ==> ?!b. b IN c /\
                      ring_sub (ring_of_integers rational_field) x b IN P) /\
        (!g. g IN group_carrier
                   (general_linear_group(adele_ring rational_field))
             ==> f(ring_matrix_mul (adele_ring rational_field) g
                    (finite_gl_embedding rational_field
                      (local_gl_embedding
                        (ring_of_integers rational_field) P
                        (ring_mat2
                          (ring_1(fraction_ring
                            (adic_completion_ring
                              (ring_of_integers rational_field) P)))
                          (ring_0(fraction_ring
                            (adic_completion_ring
                              (ring_of_integers rational_field) P)))
                          (ring_0(fraction_ring
                            (adic_completion_ring
                              (ring_of_integers rational_field) P)))
                          W)))) +
                 vsum c
                  (\b. f(ring_matrix_mul (adele_ring rational_field) g
                          (finite_gl_embedding rational_field
                            (local_gl_embedding
                              (ring_of_integers rational_field) P
                              (ring_mat2 W
                                (finite_adele_map
                                  (ring_of_integers rational_field,
                                   rational_field) I b P)
                                (ring_0(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers rational_field) P)))
                                (ring_1(fraction_ring
                                  (adic_completion_ring
                                    (ring_of_integers rational_field)
                                    P)))))))) =
                 ap * f g)
        ==> ap * f(arch_gl_incl_at rational_field w
                    ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                     :complex^2^2)) =
            bp * f(arch_gl_incl_at rational_field w
                    ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                     :complex^2^2)) +
            vsum (0..p-1)
             (\k. f(arch_gl_incl_at rational_field w
                     ((lambda i j.
                         Cx(iwasawa_section_gl
                              ((z - Cx(&k)) / Cx(&p))$i$j))
                      :complex^2^2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `~(p = 0) /\ (&0:real) < &p /\ ~(Cx(&p) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_SMT_TAC[PRIME_IMP_NZ; LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at rational_field (w:real->real)
      ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2) IN
    group_carrier(general_linear_group(adele_ring rational_field))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
    MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MESON_TAC[REAL_MAT2_ENTRIES; REAL_CX]; ALL_TAC] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NEG_0;
                COMPLEX_ADD_RID; CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the Hecke sum at the point of the section *)
  FIRST_X_ASSUM(MP_TAC o SPEC
   `arch_gl_incl_at rational_field (w:real->real)
      ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)` o
   check (fun th -> can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "vsum")) (concl th))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN BINOP_TAC THENL
   [(* the diagonal representative: the central element and the level *)
    MP_TAC(ISPECL
     [`p:num`;
      `arch_gl_incl_at rational_field (w:real->real)
        ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)`]
     RAT_HECKE_DIAG_REP_CENTRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    W(fun (asl,gl) ->
       FIRST_X_ASSUM(MP_TAC o SPEC (rand(rand(lhand gl))) o
         check (fun th -> can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "ring_matrix_scalar")) (concl th)))) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC
       `general_linear_group(adele_ring rational_field)
        :((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
         group` GROUP_MUL) THEN
      REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC RAT_HECKE_DIAG_TERM THEN
    EXISTS_TAC `N:real->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the upper representatives, then the change of the residue system *)
  TRANS_TAC EQ_TRANS
   `vsum c
     (\b:real.
        (f:(((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
           ->complex)
        (arch_gl_incl_at rational_field w
          ((lambda i j. Cx(iwasawa_section_gl ((z - Cx b) / Cx(&p))$i$j))
           :complex^2^2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RAT_HECKE_UPPER_TERM THEN
    EXISTS_TAC `N:real->bool` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b:real) IN c` THEN
    UNDISCH_TAC
     `c SUBSET ring_carrier(ring_of_integers rational_field)` THEN
    SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (IMAGE (\n. &n) (0..p-1))
     (\b:real.
        (f:(((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
           ->complex)
        (arch_gl_incl_at rational_field w
          ((lambda i j. Cx(iwasawa_section_gl ((z - Cx b) / Cx(&p))$i$j))
           :complex^2^2)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; REAL_OF_NUM_EQ] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]] THEN
  MP_TAC(SPEC `p:num` LTHP_RESIDUE_SYSTEM_NUMSEG) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC RESIDUE_SYSTEMS_VSUM_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_integers rational_field`;
    `ideal_generated (ring_of_integers rational_field) {&p:real}`] THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN `&p IN ring_carrier(ring_of_integers rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; INTEGER_CLOSED];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP IN_IDEAL_GENERATED_SING_EQ th]) THEN
  REWRITE_TAC[ring_divides; ring_sub; RING_OF_INTEGERS;
              RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
              RATIONAL_FIELD_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` STRIP_ASSUME_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(z - Cx x) / Cx(&p) = (z - Cx y) / Cx(&p) + Cx(--m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_NEG] THEN
    SUBGOAL_THEN `(x:real) = y + &p * m` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_ADD; CX_MUL] THEN
    UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC LTHP_INTEGER_TRANSLATION THEN
  EXISTS_TAC `N:real->bool` THEN
  ASM_REWRITE_TAC[IM_DIV_CX; IM_SUB; IM_CX; REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; INTEGER_CLOSED]);;

let LT_HECKE_POINTWISE = prove
 (`!D m d zc u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s (w:real->real).
        production_pins rational_field D (m,d,zc,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,zc,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        ~(N = {ring_0 rational_field}) /\
        w IN real_infinite_places rational_field
        ==> !p (z:complex).
              prime p /\
              ~(p divides ideal_norm (ring_of_integers rational_field) N) /\
              ~(ideal_generated (ring_of_integers rational_field) {&p:real}
                IN s) /\
              &0 < Im z
              ==> a(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2)) =
                  b(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                      :complex^2^2)) +
                  vsum (0..p-1)
                   (\k. f(arch_gl_incl_at rational_field w
                           ((lambda i j.
                               Cx(iwasawa_section_gl
                                    ((z - Cx(&k)) / Cx(&p))$i$j))
                            :complex^2^2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun pins -> FIRST_ASSUM(fun real ->
    STRIP_ASSUME_TAC(MATCH_MP LTHP_REALIZATION_CLAUSES (CONJ pins real)))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_PRIME_IDEAL_NORM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `~((N:real->bool) SUBSET
      ideal_generated (ring_of_integers rational_field) {&p:real})`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers rational_field`; `N:real->bool`;
      `ideal_generated (ring_of_integers rational_field) {&p:real}`]
     IDEAL_NORM_SUBSET_DIVIDES) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  FIRST_ASSUM(fun pins -> FIRST_ASSUM(fun real ->
    MP_TAC(MATCH_MP LTHP_HECKE_SPLIT_SUM (CONJ pins real)))) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`p:num`;
    `ideal_generated (ring_of_integers rational_field) {&p:real}`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I
      (@w. w IN ring_carrier(ring_of_integers rational_field) /\
           ~(w = ring_0 rational_field) /\
           dedekind_valuation
             (ring_of_integers rational_field,rational_field) I
             (ideal_generated (ring_of_integers rational_field) {&p:real})
             w = &1)
      (ideal_generated (ring_of_integers rational_field) {&p:real})`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC LT_HECKE_POINTWISE_CLAUSES THEN
  MAP_EVERY EXISTS_TAC
   [`N:real->bool`; `c:real->bool`;
    `ideal_generated (ring_of_integers rational_field) {&p:real}`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I
      (@w. w IN ring_carrier(ring_of_integers rational_field) /\
           ~(w = ring_0 rational_field) /\
           dedekind_valuation
             (ring_of_integers rational_field,rational_field) I
             (ideal_generated (ring_of_integers rational_field) {&p:real})
             w = &1)
      (ideal_generated (ring_of_integers rational_field) {&p:real})`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same with (z + k) / p in place of (z - k) / p.                        *)
(* ------------------------------------------------------------------------- *)

let LTHP_SUM_PLUS_MINUS = prove
 (`!(v:complex->complex) p (z:complex).
        ~(p = 0) /\ &0 < Im z /\
        (!y. &0 < Im y ==> v(y + Cx(&1)) = v y)
        ==> vsum (0..p-1) (\k. v((z + Cx(&k)) / Cx(&p))) =
            vsum (0..p-1) (\k. v((z - Cx(&k)) / Cx(&p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0)) /\ (&0:real) < &p` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `\i. if i = 0 then 0 else p - i` THEN
  EXISTS_TAC `\i. if i = 0 then 0 else p - i` THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN CONJ_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 0` THEN
  ASM_REWRITE_TAC[LE_0; COMPLEX_SUB_RZERO; COMPLEX_ADD_RID] THEN
  (SUBGOAL_THEN `~(p - i = 0)` (fun th -> REWRITE_TAC[th]) THENL
    [ASM_ARITH_TAC; ALL_TAC]) THEN
  REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  SUBGOAL_THEN
   `(z + Cx(&i)) / Cx(&p) = (z - Cx(&(p - i))) / Cx(&p) + Cx(&1)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&(p - i):real = &p - &i` SUBST1_TAC THENL
     [MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CX_SUB] THEN
    UNDISCH_TAC `~(Cx(&p) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[IM_DIV_CX; IM_SUB; IM_CX; REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[REAL_LT_DIV]);;

let LT_HECKE_POINTWISE_PLUS = prove
 (`!D m d zc u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s (w:real->real).
        production_pins rational_field D (m,d,zc,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,zc,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        ~(N = {ring_0 rational_field}) /\
        w IN real_infinite_places rational_field
        ==> !p (z:complex).
              prime p /\
              ~(p divides ideal_norm (ring_of_integers rational_field) N) /\
              ~(ideal_generated (ring_of_integers rational_field) {&p:real}
                IN s) /\
              &0 < Im z
              ==> a(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2)) =
                  b(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                      :complex^2^2)) +
                  vsum (0..p-1)
                   (\k. f(arch_gl_incl_at rational_field w
                           ((lambda i j.
                               Cx(iwasawa_section_gl
                                    ((z + Cx(&k)) / Cx(&p))$i$j))
                            :complex^2^2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LT_HECKE_POINTWISE) THEN
  MP_TAC(SPEC_ALL LT_DESCENT_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`\z:complex.
       (f:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
          ->complex)
       (arch_gl_incl_at rational_field (w:real->real)
         ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`;
    `p:num`; `z:complex`] LTHP_SUM_PLUS_MINUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The classical forms: Phi(z) = v(z) / sqrt(Im z) and F(z) = v(z) / Im z    *)
(* when b (p) = om / p. The two lemmas are arithmetic, for any function v    *)
(* and any points u k with Im(u k) = Im z / p.                               *)
(* ------------------------------------------------------------------------- *)

let LTHP_PHI_FORM = prove
 (`!(v:complex->complex) (ap:complex) (bp:complex) (om:complex) p
    (z:complex) (u:num->complex).
        ~(p = 0) /\ &0 < Im z /\ bp = om / Cx(&p) /\
        (!k. Im(u k) = Im z / &p) /\
        ap * v z = bp * v(Cx(&p) * z) + vsum (0..p-1) (\k. v(u k))
        ==> ap * Cx(inv(sqrt(Im z))) * v z =
            Cx(inv(sqrt(&p))) *
            (om * Cx(inv(sqrt(Im(Cx(&p) * z)))) * v(Cx(&p) * z) +
             vsum (0..p-1) (\k. Cx(inv(sqrt(Im(u k)))) * v(u k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IM_MUL_CX; SQRT_MUL; SQRT_DIV; REAL_INV_MUL;
                  REAL_INV_DIV] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  SUBGOAL_THEN
   `~(Cx(sqrt(&p)) = Cx(&0)) /\ ~(Cx(sqrt(Im z)) = Cx(&0)) /\
    Cx(&p) = Cx(sqrt(&p)) * Cx(sqrt(&p))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ; GSYM CX_MUL; GSYM REAL_POW_2; SQRT_EQ_0] THEN
    SIMP_TAC[SQRT_POW_2; REAL_POS; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_binary "vector_add" (rand(concl th)))) THEN
  ASM_REWRITE_TAC[CX_MUL; CX_DIV; CX_INV] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(Cx(sqrt(&p)) = Cx(&0))`; `~(Cx(sqrt(Im z)) = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let LTHP_F_FORM = prove
 (`!(v:complex->complex) (ap:complex) (bp:complex) (om:complex) p
    (z:complex) (u:num->complex).
        ~(p = 0) /\ &0 < Im z /\ bp = om / Cx(&p) /\
        (!k. Im(u k) = Im z / &p) /\
        ap * v z = bp * v(Cx(&p) * z) + vsum (0..p-1) (\k. v(u k))
        ==> ap * inv(Cx(Im z)) * v z =
            om * inv(Cx(Im(Cx(&p) * z))) * v(Cx(&p) * z) +
            inv(Cx(&p)) *
            vsum (0..p-1) (\k. inv(Cx(Im(u k))) * v(u k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IM_MUL_CX] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_binary "vector_add" (rand(concl th)))) THEN
  ASM_REWRITE_TAC[CX_MUL; CX_DIV] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(Cx(&p) = Cx(&0))`; `~(Cx(Im z) = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

let LT_HECKE_POINTWISE_CLASSICAL = prove
 (`!D m d zc u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s (w:real->real).
        production_pins rational_field D (m,d,zc,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,zc,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        ~(N = {ring_0 rational_field}) /\
        w IN real_infinite_places rational_field
        ==> !p (z:complex) (om:complex).
              prime p /\
              ~(p divides ideal_norm (ring_of_integers rational_field) N) /\
              ~(ideal_generated (ring_of_integers rational_field) {&p:real}
                IN s) /\
              &0 < Im z /\
              b(ideal_generated (ring_of_integers rational_field) {&p:real}) =
              om / Cx(&p)
              ==> a(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  Cx(inv(sqrt(Im z))) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2)) =
                  Cx(inv(sqrt(&p))) *
                  (om *
                   Cx(inv(sqrt(Im(Cx(&p) * z)))) *
                   f(arch_gl_incl_at rational_field w
                      ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                       :complex^2^2)) +
                   vsum (0..p-1)
                    (\k. Cx(inv(sqrt(Im((z - Cx(&k)) / Cx(&p))))) *
                         f(arch_gl_incl_at rational_field w
                            ((lambda i j.
                                Cx(iwasawa_section_gl
                                     ((z - Cx(&k)) / Cx(&p))$i$j))
                             :complex^2^2)))) /\
                  a(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  inv(Cx(Im z)) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2)) =
                  om *
                  inv(Cx(Im(Cx(&p) * z))) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                      :complex^2^2)) +
                  inv(Cx(&p)) *
                  vsum (0..p-1)
                   (\k. inv(Cx(Im((z - Cx(&k)) / Cx(&p)))) *
                        f(arch_gl_incl_at rational_field w
                           ((lambda i j.
                               Cx(iwasawa_section_gl
                                    ((z - Cx(&k)) / Cx(&p))$i$j))
                            :complex^2^2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LT_HECKE_POINTWISE) THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`; `om:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:complex.
         (f:(((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
            ->complex)
         (arch_gl_incl_at rational_field (w:real->real)
           ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`;
      `(a:(real->bool)->complex)
       (ideal_generated (ring_of_integers rational_field) {&p:real})`;
      `om / Cx(&p)`; `om:complex`; `p:num`; `z:complex`;
      `\k. (z - Cx(&k)) / Cx(&p)`] LTHP_PHI_FORM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IM_DIV_CX; IM_SUB; IM_CX; REAL_SUB_RZERO];
    MP_TAC(ISPECL
     [`\z:complex.
         (f:(((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
            ->complex)
         (arch_gl_incl_at rational_field (w:real->real)
           ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`;
      `(a:(real->bool)->complex)
       (ideal_generated (ring_of_integers rational_field) {&p:real})`;
      `om / Cx(&p)`; `om:complex`; `p:num`; `z:complex`;
      `\k. (z - Cx(&k)) / Cx(&p)`] LTHP_F_FORM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IM_DIV_CX; IM_SUB; IM_CX; REAL_SUB_RZERO]]);;

let LT_HECKE_POINTWISE_CLASSICAL_PLUS = prove
 (`!D m d zc u gen n (N:real->bool)
     (a:(real->bool)->complex) (b:(real->bool)->complex)
     (f:(((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
        ->complex) xi s (w:real->real).
        production_pins rational_field D (m,d,zc,u,gen,n) /\
        smooth_cusp_realization_at rational_field (m,d,zc,u,gen,n) (N,a,b)
          (f,xi,s) /\
        ring_ideal (ring_of_integers rational_field) N /\
        ~(N = {ring_0 rational_field}) /\
        w IN real_infinite_places rational_field
        ==> !p (z:complex) (om:complex).
              prime p /\
              ~(p divides ideal_norm (ring_of_integers rational_field) N) /\
              ~(ideal_generated (ring_of_integers rational_field) {&p:real}
                IN s) /\
              &0 < Im z /\
              b(ideal_generated (ring_of_integers rational_field) {&p:real}) =
              om / Cx(&p)
              ==> a(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  Cx(inv(sqrt(Im z))) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2)) =
                  Cx(inv(sqrt(&p))) *
                  (om *
                   Cx(inv(sqrt(Im(Cx(&p) * z)))) *
                   f(arch_gl_incl_at rational_field w
                      ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                       :complex^2^2)) +
                   vsum (0..p-1)
                    (\k. Cx(inv(sqrt(Im((z + Cx(&k)) / Cx(&p))))) *
                         f(arch_gl_incl_at rational_field w
                            ((lambda i j.
                                Cx(iwasawa_section_gl
                                     ((z + Cx(&k)) / Cx(&p))$i$j))
                             :complex^2^2)))) /\
                  a(ideal_generated (ring_of_integers rational_field)
                     {&p:real}) *
                  inv(Cx(Im z)) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                      :complex^2^2)) =
                  om *
                  inv(Cx(Im(Cx(&p) * z))) *
                  f(arch_gl_incl_at rational_field w
                     ((lambda i j. Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                      :complex^2^2)) +
                  inv(Cx(&p)) *
                  vsum (0..p-1)
                   (\k. inv(Cx(Im((z + Cx(&k)) / Cx(&p)))) *
                        f(arch_gl_incl_at rational_field w
                           ((lambda i j.
                               Cx(iwasawa_section_gl
                                    ((z + Cx(&k)) / Cx(&p))$i$j))
                            :complex^2^2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP LT_HECKE_POINTWISE_PLUS) THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`; `om:complex`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z:complex.
         (f:(((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
            ->complex)
         (arch_gl_incl_at rational_field (w:real->real)
           ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`;
      `(a:(real->bool)->complex)
       (ideal_generated (ring_of_integers rational_field) {&p:real})`;
      `om / Cx(&p)`; `om:complex`; `p:num`; `z:complex`;
      `\k. (z + Cx(&k)) / Cx(&p)`] LTHP_PHI_FORM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_CX; REAL_ADD_RID];
    MP_TAC(ISPECL
     [`\z:complex.
         (f:(((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
            ->complex)
         (arch_gl_incl_at rational_field (w:real->real)
           ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`;
      `(a:(real->bool)->complex)
       (ideal_generated (ring_of_integers rational_field) {&p:real})`;
      `om / Cx(&p)`; `om:complex`; `p:num`; `z:complex`;
      `\k. (z + Cx(&k)) / Cx(&p)`] LTHP_F_FORM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IM_DIV_CX; IM_ADD; IM_CX; REAL_ADD_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface of the caller.                                      *)
(* ------------------------------------------------------------------------- *)

the_interface := ltheckepointwise_saved_interface;;
