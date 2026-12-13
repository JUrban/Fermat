(* ========================================================================= *)
(* From a cusp form on GL2 of the adeles of the rationals to a function on   *)
(* the upper half plane, for any integer weight at the real place and        *)
(* without holomorphy: the K-type, the translates by SL2(Z), automorphy on   *)
(* Gamma0 with a Dirichlet character, parity, nonvanishing and square        *)
(* integrability near the cusp.                                              *)
(*                                                                           *)
(* The file FLT/cuspdescent.ml does this for a holomorphic form of weight    *)
(* one with central character chi_-3 (WEIGHT_ONE_CUSP_FORM_OF_REALIZATION).  *)
(* Here f is a function on GL2 of the adeles of weight wt at the real place  *)
(* w (has_arch_character_at0 .. (arch_weight_char_real wt) f, wt any         *)
(* integer), and two facts that the weight one file gets from holomorphy     *)
(* and from the Hecke eigenvalues are hypotheses:                            *)
(*   SCR  the scalar law f(g ** incl(t I)) = Cx t * f g for t > 0;           *)
(*   XI   the central character is a Dirichlet character omega modulo D      *)
(*        times the idele norm: xi x = dirichlet_idele_char D omega x *      *)
(*        Cx(idele_norm rational_field x) for every idele x.                 *)
(* Notation: incl c = arch_gl_incl_at k w c (the matrix c at w, 1 at the     *)
(* other places), iw z = [Im z, Re z; 0, 1] (iwasawa_section_gl), A =        *)
(* ring_mat2 a b c d an integer matrix of determinant 1, j =                 *)
(* automorphy_factor A z = c z + d, fin(A^-1) the matrix [d, -b; -c, a] at   *)
(* the finite places and 1 at infinity, v(z) = f(incl(iw z)) and Phi(z) =    *)
(* Im(z)^(-1/2) v(z).                                                        *)
(*                                                                           *)
(* T1 LTDW_ARCH_CHARACTER_KAPPA (with the scalar law for a function om:      *)
(*    LTDW_ARCH_CHARACTER_KAPPA_OM): for (p,q) other than (0,0) and r =      *)
(*    sqrt(p^2 + q^2), f(g ** incl [p, -q; q, p]) = r (complex(p,-q) / r)^wt *)
(*    f g; integer powers are complex_zpow.                                  *)
(* T2 LTDW_DESCENT_TRANSLATE: v(A z) = (j / |j|)^wt / |j| * f(incl(iw z) **  *)
(*    fin(A^-1)); LTDW_PHI_TRANSLATE: (j / |j|)^(-wt) Phi(A z) =             *)
(*    Im(z)^(-1/2) f(incl(iw z) ** fin(A^-1)).                               *)
(* T3 LTDW_GAMMA0_FIN_CHAR_RIGHT: for c in the level n, f(y ** fin(A^-1)) =  *)
(*    xi(1,e) * f y for every y in the group and every unit e of the finite  *)
(*    adeles that is integral with its inverse and congruent to a modulo n   *)
(*    (no weight); LTDW_GAMMA0_FIN_TRANSLATE: then v(A z) = (j / |j|)^wt /   *)
(*    |j| * xi(1,e) * v(z); LTDW_GAMMA0_DIRICHLET_TRANSLATE,                 *)
(*    LTDW_PHI_GAMMA0_DIRICHLET: under XI, for c divisible by the norm of n  *)
(*    and by D, v(A z) = (j / |j|)^wt / |j| * omega(d) * v(z) and Phi(A z) = *)
(*    (j / |j|)^wt omega(d) Phi(z), omega(d) = omega (num_of_int (d rem      *)
(*    &D)). On the way (LTDW_XI_FIN_UNIT_DIRICHLET): for a coprime to the    *)
(*    norm of n and to D there is such a unit e, congruent to a, with        *)
(*    xi(1,e) = inv(omega(a)).                                               *)
(* T4 LTDW_PARITY: (-1)^wt = omega(-1) = omega(D - 1); by the weight alone   *)
(*    f(g ** incl(-1)) = (-1)^wt f g (LTDW_ARCH_CHARACTER_NEG) and the       *)
(*    central character at the idele -1 at w, 1 elsewhere, is (-1)^wt        *)
(*    (LTDW_CENTRAL_CHARACTER_NEG), hence omega(D - 1)                       *)
(*    (LTDW_CENTRAL_CHARACTER_NEG_DIRICHLET).                                *)
(* T5 LTDW_RAT_DESCENT_NONZERO: v is not identically zero on the upper half  *)
(*    plane.                                                                 *)
(* T6 LTDW_DESCENT_FIN_L2_BOX: |f(incl(iw z) ** fin(A^-1))|^2 / Im(z)^3 is   *)
(*    absolutely integrable over 0 <= x <= 1, y >= 1/2;                      *)
(*    LTDW_PHI_TRANSLATE_L2_BOX: so is |(j / |j|)^(-wt) Phi(A z)|^2 / y^2;   *)
(*    LTDW_PHI_MOEBIUS_L2_BOX: and |Phi(A z)|^2 / y^2.                       *)
(* T7 LTDW_FIN_TRANSLATE_COMMUTE: fin(A^-1) is in the group and commutes     *)
(*    with incl(iw z), so the translates are the functions f(h ** incl(iw    *)
(*    z)), h in the group.                                                   *)
(* T8 LTDW_AUTOMORPHIC_OF_REALIZATION: for a continuous realization          *)
(*    (smooth_cusp_realization_at at production pins with the centre-cut     *)
(*    Siegel set) of weight wt with SCR and XI: T3 for Phi on Gamma0 of      *)
(*    every common multiple of the norm of the level and of D, T4, T5 for    *)
(*    Phi and T6 for every A in SL2(Z).                                      *)
(*                                                                           *)
(* Lemmas stated for weight &1 that are proved again here for weight wt, by  *)
(* their proofs: ARCH_CHARACTER_KAPPA_OM, ARCH_MAT2_NONZERO_IWASAWA,         *)
(* RAT_DESCENT_NONZERO, DESCENT_SMUL_OM (in the form without inverses),      *)
(* SLASH_GAMMA0_FIN (FLT/cuspdescent.ml), KINF_NORM_OF_ARCH_CHARACTER,       *)
(* DESCENT_FIN_L2_BOX_RATIONAL (local lemmas of FLT/cuspleg.ml). For a       *)
(* Dirichlet character in place of chi_-3:                                   *)
(* XI_FIN_UNIFORMIZER_CHI and RAT_HEPS_OF_REALIZATION become                 *)
(* LTDW_XI_FIN_UNIFORMIZER_DIRICHLET and LTDW_XI_FIN_UNIT_DIRICHLET. With    *)
(* weaker hypotheses: ARCH_SCALAR_XI_LAW (t not 0 instead of t > 0),         *)
(* GAMMA0_FIN_CHAR (any y in place of incl(iw z)). Used as they are (no      *)
(* weight in them): DESCENT_FIN_SHIFT, IWASAWA_SECTION_MOEBIUS,              *)
(* FIN_ARCH_COMMUTE_GEN, FIN_PART_INT_GL, FIN_PART_RING_MATRIX,              *)
(* RAT_INT_MAT2_FIN_IN_FINITE_LEVEL_ZERO, RAT_IDEAL_NORM_DIVIDES_IMP_IN,     *)
(* RAT_ADELE_L2_BOX_INTEGRABLE_HAAR,                                         *)
(* DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR, and the lemmas of the  *)
(* proof of WEIGHT_ONE_CUSP_FORM_OF_REALIZATION that are top-level theorems  *)
(* of FLT/cuspdescent.ml: GAMMA0_FIN_CHAR, FIN_ADJ_SCALAR_SPLIT,             *)
(* ADELIC_LEVEL_ONE_SCALED, XI_CENTRAL_MUL, XI_FIN_PRINCIPAL_ARCH,           *)
(* XI_FIN_UNIFORMIZER_QUOT, RAT_XI_FIN_UNIT_REP,                             *)
(* RAT_IDEAL_IN_IMP_NORM_DIVIDES.                                            *)
(*                                                                           *)
(* Numerals: cuspdescent.ml sets no priorities; when it is loaded alone the  *)
(* interface prefers num, then real, then int, then complex, and the four    *)
(* calls below give this order whatever was in force before.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 36 theorems of this file are kept.  *)

needs "FLT/cuspdescent.ml";;
needs "FLT/dirichletidele.ml";;

let ltdescentweight_saved_interface = !the_interface;;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Integer powers of complex numbers of absolute value one, and the weight   *)
(* character as an integer power.                                            *)
(* ------------------------------------------------------------------------- *)

let LTDW_ZPOW_CNJ_UNIT = prove
 (`!(j:complex) (wt:int).
        ~(j = Cx(&0))
        ==> complex_zpow (cnj j / Cx(norm j)) wt *
            complex_zpow (j / Cx(norm j)) wt = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_ZPOW_MUL] THEN
  SUBGOAL_THEN `cnj j / Cx(norm j) * j / Cx(norm j) = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_ZPOW_ONE]) THEN
  MP_TAC(SPEC `j:complex` COMPLEX_MUL_CNJ) THEN
  SUBGOAL_THEN `~(Cx(norm(j:complex)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; CONV_TAC COMPLEX_FIELD]);;

let LTDW_ZPOW_NEG_UNIT = prove
 (`!(u:complex) (wt:int).
        ~(u = Cx(&0))
        ==> complex_zpow u (--wt) * complex_zpow u wt = Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_ZPOW_NEG] THEN
  MATCH_MP_TAC COMPLEX_MUL_LINV THEN ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0]);;

let LTDW_ARCH_WEIGHT_CHAR_REAL = prove
 (`!(wt:int) (m:complex^2^2).
        arch_weight_char_real wt m =
        complex_zpow (complex(Re(m$1$1),Re(m$1$2))) wt`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arch_weight_char_real; complex_zpow] THEN
  CONV_TAC(DEPTH_CONV let_CONV) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* T1. The K-type in weight wt: ARCH_CHARACTER_KAPPA_OM (the case wt = &1)   *)
(* for any integer weight, with the scalar law for a function om, and with   *)
(* om = Cx (the form SCR of the scalar law).                                 *)
(* ------------------------------------------------------------------------- *)

let LTDW_ARCH_CHARACTER_KAPPA_OM = prove
 (`!(k:A ring) (w:A->real) f (om:real->complex) (wt:int) (p:real) (q:real).
     w IN real_infinite_places k /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                om t * f g) /\
     ~(p = &0 /\ q = &0)
     ==> !g. g IN group_carrier(general_linear_group(adele_ring k))
             ==> f(ring_matrix_mul (adele_ring k) g
                    (arch_gl_incl_at k w
                      (ring_mat2 (Cx p) (--Cx q) (Cx q) (Cx p)))) =
                 om(sqrt(p pow 2 + q pow 2)) *
                 complex_zpow
                  (complex(p,--q) / Cx(sqrt(p pow 2 + q pow 2))) wt *
                 f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `r = sqrt((p:real) pow 2 + q pow 2)` THEN
  SUBGOAL_THEN `&0 < (p:real) pow 2 + q pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_LE; REAL_SOS_EQ_0; REAL_LE_ADD; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = (p:real) pow 2 + q pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p / r) pow 2 + (q / r) pow 2 = &1` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < (r:real)` THEN
    UNDISCH_TAC `r pow 2 = (p:real) pow 2 + q pow 2` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (Cx p) (--Cx q) (Cx q) (Cx p) =
    ring_matrix_mul complex_ring
     (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r)))
     (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))`
  SUBST1_TAC THENL
   [SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    MATCH_MP_TAC(MESON[]
     `(a:complex) = a' /\ (b:complex) = b' /\ (c:complex) = c' /\
      (d:complex) = d' ==> ring_mat2 a b c d = ring_mat2 a' b' c' d'`) THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i j. real((ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r))
                 :complex^2^2)$i$j)) /\
    (!i j. real((ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r):complex^2^2)$i$j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_MAT2_ENTRIES THEN
    SIMP_TAC[REAL_CX; REAL_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det complex_ring
     (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r))) = Cx(&1)`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `(p / r) pow 2 + (q / r) pow 2 = &1` THEN
    REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_row_isometry
     (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ROT_ROW_ISOMETRY THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w
     (ring_matrix_mul complex_ring
       (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r)))
       (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))) =
    ring_matrix_mul (adele_ring k)
     (arch_gl_incl_at k w
       (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r))))
     (arch_gl_incl_at k w (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_REAL_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
     (arch_gl_incl_at (k:A ring) w
       (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r)))) /\
    ring_matrix (adele_ring k)
     (arch_gl_incl_at k w (ring_mat2 (Cx r) (Cx(&0)) (Cx(&0)) (Cx r))) /\
    arch_gl_incl_at k w
       (ring_mat2 (Cx(p / r)) (--Cx(q / r)) (Cx(q / r)) (Cx(p / r))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX ORELSE
     MATCH_MP_TAC ARCH_GL_INCL_REAL_GL) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
      x IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      y IN group_carrier(general_linear_group(adele_ring k))
      ==> ring_matrix_mul (adele_ring k) x y IN
          group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th1 -> FIRST_X_ASSUM(fun th2 ->
      MP_TAC(MATCH_MP GROUP_MUL (CONJ th2 th1)))) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[GENERAL_LINEAR_GROUP;
    IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[has_arch_character_at0]) THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[LTDW_ARCH_WEIGHT_CHAR_REAL; RING_MAT2_COMPONENT; RE_CX;
              RE_NEG] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(c = Cx(&0)) /\ c * x = y ==> x = y / c`) THEN
  CONJ_TAC THENL [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_EQ; RE; IM; complex_mul; RE_CX; IM_CX] THEN
  UNDISCH_TAC `&0 < (r:real)` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The weight alone at the central element -1 (the rotation by pi), and the  *)
(* invariance of the absolute value under rotations at the real place        *)
(* (KINF_NORM_OF_ARCH_CHARACTER, a local lemma of cuspleg.ml, for weight     *)
(* &1).                                                                      *)
(* ------------------------------------------------------------------------- *)

let LTDW_KINF_NORM_OF_ARCH_CHARACTER = prove
 (`!(k:A ring) (w:A->real)
    (f:((((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex)
    (wt:int).
     w IN real_infinite_places k /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f
     ==> !(c:real^2^2) g.
           (!u v. (u * c$1$1 + v * c$2$1) pow 2 +
                  (u * c$1$2 + v * c$2$2) pow 2 =
                  u pow 2 + v pow 2) /\
           det c = &1 /\
           g IN group_carrier(general_linear_group(adele_ring k))
           ==> norm(f(ring_matrix_mul (adele_ring k) g
                       (arch_gl_incl_at k w
                         ((lambda i j. Cx(c$i$j)):complex^2^2)))) =
               norm(f g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((lambda i j. Cx((c:real^2^2)$i$j)):complex^2^2) =
                ring_mat2 (Cx(c$1$1)) (Cx(c$1$2)) (Cx(c$2$1)) (Cx(c$2$2))`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ARITH;
             RING_MAT2_COMPONENT];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o SPECL t))
   [[`&1:real`; `&0:real`]; [`&0:real`; `&1:real`]; [`&1:real`; `&1:real`]]
       THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_ADD_LID; REAL_ADD_RID] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DET_2]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (Cx((c:real^2^2)$1$1)) (Cx(c$1$2)) (Cx(c$2$1)) (Cx(c$2$2))`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] o
   REWRITE_RULE[has_arch_character_at0]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [TRY DISCH_TAC THEN MATCH_MP_TAC REAL_MAT2_ENTRIES THEN
         REWRITE_TAC[REAL_CX];
      REWRITE_TAC[COMPLEX_ROW_ISOMETRY_MAT2] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_SUB; COMPLEX_NORM_CX]
           THEN
        ASM_REWRITE_TAC[REAL_ABS_NUM];
        REPEAT GEN_TAC THEN
        REWRITE_TAC[COMPLEX_SQNORM; complex_add; complex_mul; complex_neg;
                    RE; IM; RE_CX; IM_CX] THEN
        MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o SPECL t))
         [[`&1:real`; `&0:real`]; [`&0:real`; `&1:real`]; [`&1:real`;
             `&1:real`]] THEN
        CONV_TAC REAL_RING];
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
      UNDISCH_TAC `(c:real^2^2)$1$1 * c$2$2 - c$1$2 * c$2$1 = &1` THEN
      REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; LTDW_ARCH_WEIGHT_CHAR_REAL;
                RING_MAT2_COMPONENT; RE_CX; COMPLEX_NORM_ZPOW] THEN
    REWRITE_TAC[complex_norm; RE; IM] THEN
    ASM_REWRITE_TAC[SQRT_1; REAL_ZPOW_ONE; REAL_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* T5. The function on the upper half plane is not identically zero:         *)
(* ARCH_MAT2_NONZERO_IWASAWA and RAT_DESCENT_NONZERO for weight wt.          *)
(* ------------------------------------------------------------------------- *)

let LTDW_ARCH_MAT2_NONZERO_IWASAWA = prove
 (`!(k:A ring) (w:A->real)
     (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
     bool))^2^2->complex) (om:real->complex) (wt:int)
    (a:real) (b:real) (c:real) (d:real).
     w IN real_infinite_places k /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                om t * f g) /\
     &0 < a * d - b * c /\
     ~(f(arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d))) =
         Cx(&0))
     ==> ?z. &0 < Im z /\
             ~(f(arch_gl_incl_at k w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)) =
               Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC o
    MATCH_MP REAL_MAT2_IWASAWA) THEN
  EXISTS_TAC `z:complex` THEN ASM_REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
  UNDISCH_TAC
   `~((f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
       (arch_gl_incl_at k w (ring_mat2 (Cx a) (Cx b) (Cx c) (Cx d))) =
      Cx(&0))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(!i j. real((ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1))
                 :complex^2^2)$i$j)) /\
    (!i j. real((ring_mat2 (Cx d) (--Cx c) (Cx c) (Cx d):complex^2^2)$i$j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_MAT2_ENTRIES THEN
    SIMP_TAC[REAL_CX; REAL_NEG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MUL] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w
      (ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1))) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_ADD; CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
      `f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->complex`;
                 `om:real->complex`; `wt:int`; `d:real`; `c:real`]
         LTDW_ARCH_CHARACTER_KAPPA_OM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `&0 < (a:real) * d - b * c` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[COMPLEX_ENTIRE] THEN CONV_TAC TAUT);;

let LTDW_RAT_DESCENT_NONZERO = prove
 (`!(w:real->real)
     (f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool))^2^2->complex) (om:real->complex) (wt:int)
     (n:real->bool).
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group(adele_ring
                rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                om t * f g) /\
     (?g. g IN group_carrier(general_linear_group(adele_ring rational_field))
         /\
          ~(f g = Cx(&0))) /\
     (!q g. q IN group_carrier(general_linear_group
         rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring
                rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!g x. g IN group_carrier(general_linear_group(adele_ring
         rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                            (adele_ring rational_field)) /\
                      ((lambda i j.
                          FST(g$i$j)):((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                        (ring_0(infinite_adele_ring rational_field))
                        (ring_0(infinite_adele_ring rational_field))
                        (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0(ring_of_integers rational_field)})
     ==> ?z. &0 < Im z /\
             ~(f(arch_gl_incl_at rational_field w
                  ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)) =
               Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:real->bool`;
      `g:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool))^2^2`]
    STRONG_APPROXIMATION_GL2_RAT_LEVEL_ONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real^2^2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`w:real->real`;
      `f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool))^2^2->complex`; `n:real->bool`;
    `ring_matrix_mul (adele_ring rational_field)
      (ring_matrix_map (adele_map rational_field) (c:real^2^2))
          (g:(((real->complex)->complex)#((real->bool)->(num->real->bool)
          #(num->real->bool)->bool))^2^2)`]
    RAT_LEVEL_ONE_ARCH_MAT2) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `b:real`
    (X_CHOOSE_THEN `c':real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)))) THEN
  MATCH_MP_TAC LTDW_ARCH_MAT2_NONZERO_IWASAWA THEN
  MAP_EVERY EXISTS_TAC
   [`om:real->complex`; `wt:int`; `a:real`; `b:real`; `c':real`; `d:real`]
  THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T2. The translates. DESCENT_SMUL_OM for weight wt, in the form            *)
(*   f(h ** incl(iw z)) = om(|j|) * (cnj j / |j|)^wt * f(incl(iw(A z)))      *)
(* for h with f(incl(A) ** y) = f(h ** y), A = ring_mat2 a b c d of          *)
(* determinant 1 and j = automorphy_factor A z; then with h the finite part  *)
(* of the inverse of A (DESCENT_FIN_SHIFT) and om = Cx:                      *)
(*   f(incl(iw(A z))) = (j / |j|)^wt / |j| * f(incl(iw z) ** fin(A^-1)).     *)
(* ------------------------------------------------------------------------- *)

let LTDW_DESCENT_SMUL_OM = prove
 (`!(k:A ring) (w:A->real) f (om:real->complex) (wt:int) (a:int) (b:int)
     (c:int) (d:int) h z.
     w IN real_infinite_places k /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                om t * f g) /\
     a * d - b * c = &1 /\ &0 < Im z /\
     h IN group_carrier(general_linear_group(adele_ring k)) /\
     (!y. y IN group_carrier(general_linear_group(adele_ring k))
          ==> f(ring_matrix_mul (adele_ring k)
                 (arch_gl_incl_at k w
                   (ring_mat2 (Cx(real_of_int a)) (Cx(real_of_int b))
                            (Cx(real_of_int c)) (Cx(real_of_int d))))
                 y) =
              f(ring_matrix_mul (adele_ring k) h y))
     ==> f(ring_matrix_mul (adele_ring k) h
            (arch_gl_incl_at k w
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))) =
         om(norm(automorphy_factor (ring_mat2 a b c d) z)) *
         complex_zpow (cnj(automorphy_factor (ring_mat2 a b c d) z) /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z))) wt *
         f(arch_gl_incl_at k w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`]
         IWASAWA_SECTION_MOEBIUS) THEN
  ASM_REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
  SUBGOAL_THEN `Im(fractional_linear (ring_mat2 a b c d) z) =
                Im z /
                    norm(automorphy_factor (ring_mat2 a b c d) z) pow
                        2` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[IM_FRACTIONAL_LINEAR; INTEGER_MATRIX_DET_MAT2;
                    int_of_num_th; REAL_MUL_LID];
    ALL_TAC] THEN
  ABBREV_TAC `j = automorphy_factor (ring_mat2 a b c d) z` THEN
  ABBREV_TAC `z' = fractional_linear (ring_mat2 a b c d) z` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!m n. real((ring_mat2 (Cx(Im z / norm(j:complex) pow 2)) (Cx(Re z'))
                  (Cx(&0)) (Cx(&1)):complex^2^2)$m$n)) /\
    (!m n. real((ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1))
                 :complex^2^2)$m$n)) /\
    (!m n. real((ring_mat2 (Cx(real_of_int a)) (Cx(real_of_int b))
                  (Cx(real_of_int c)) (Cx(real_of_int d)):complex^2^2)$m$n))
                      /\
    (!m n. real((ring_mat2 (Cx(Re j)) (--Cx(Im j)) (Cx(Im j)) (Cx(Re j))
                 :complex^2^2)$m$n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_MAT2_ENTRIES THEN
    SIMP_TAC[REAL_CX; REAL_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Im z / norm(j:complex) pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT; COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at (k:A ring) w
      (ring_mat2 (Cx(Im z / norm(j:complex) pow 2)) (Cx(Re z'))
                 (Cx(&0)) (Cx(&1))) IN
    group_carrier(general_linear_group(adele_ring k)) /\
    arch_gl_incl_at k w
      (ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1))) IN
    group_carrier(general_linear_group(adele_ring k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES] THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NEG_0;
                COMPLEX_ADD_RID; CX_INJ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Re j = &0 /\ Im j = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(j = Cx(&0))` THEN REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `arch_gl_incl_at (k:A ring) w
      (ring_mat2 (Cx(Im z)) (Cx(Re z)) (Cx(&0)) (Cx(&1)))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM ARCH_GL_INCL_REAL_MUL] THEN
  ASM_SIMP_TAC[ARCH_GL_INCL_REAL_MUL] THEN
  MP_TAC(SPECL
   [`k:A ring`; `w:A->real`;
    `f:((((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)->complex`;
    `om:real->complex`; `wt:int`; `Re j`; `Im j`]
   LTDW_ARCH_CHARACTER_KAPPA_OM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[GSYM cnj; GSYM complex_norm]);;

let LTDW_FIN_PART_LAMBDA = prove
 (`!(k:A ring) (x:A^2^2).
        ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                       else ring_0 (infinite_adele_ring k)),
                      ((lambda i j. finite_adele_map (ring_of_integers k,k) I
                                     (x$i$j))
                       :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)
                      $i$j)
         :(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) =
        (lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     finite_adele_map (ring_of_integers k,k) I (x$i$j))`,
  REPEAT GEN_TAC THEN SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

let LTDW_FIN_PART_ARCH_COMMUTE = prove
 (`!(k:A ring) (w:A->real) (x:A^2^2) (C:complex^2^2).
     number_field k /\ w IN real_infinite_places k /\ ring_matrix k x /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(C$i$j))
     ==> ring_matrix_mul (adele_ring k)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I (x$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          (arch_gl_incl_at k w C) =
         ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w C)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                         else ring_0 (infinite_adele_ring k)),
                        finite_adele_map (ring_of_integers k,k) I (x$i$j))
           :(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `(lambda i j. finite_adele_map (ring_of_integers k,k) I
                   ((x:A^2^2)$i$j))
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`;
    `C:complex^2^2`] FIN_ARCH_COMMUTE_GEN) THEN
  ASM_REWRITE_TAC[LTDW_FIN_PART_LAMBDA] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `x:A^2^2`] FIN_PART_RING_MATRIX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `j:num` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; adele_ring; PROD_RING; IN_CROSS]);;

let LTDW_DESCENT_TRANSLATE_LEFT = prove
 (`!(k:A ring) (w:A->real) f (wt:int) (a:int) (b:int) (c:int) (d:int) z.
     number_field k /\ w IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) g) = f g) /\
     a * d - b * c = &1 /\ &0 < Im z
     ==> f(arch_gl_incl_at k w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2)) =
         complex_zpow (automorphy_factor (ring_mat2 a b c d) z /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z))) wt /
         Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) *
         f(ring_matrix_mul (adele_ring k)
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          finite_adele_map (ring_of_integers k,k) I
                           ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                                       (ring_of_int k (--c)) (ring_of_int k a)
                             :A^2^2)$i$j))
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            (arch_gl_incl_at k w
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DESCENT_FIN_SHIFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[TAUT
     `a /\ b /\ c /\ d /\ e /\ h /\ i ==> j <=>
      i ==> a /\ b /\ c /\ d /\ e /\ h ==> j`]
     (SPEC `Cx` (GEN `om:real->complex`
       (SPEC_ALL LTDW_DESCENT_SMUL_OM))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`]
    IWASAWA_SECTION_MOEBIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`automorphy_factor (ring_mat2 a b c d) z`; `wt:int`]
         LTDW_ZPOW_CNJ_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) = Cx(&0))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* T7. The finite part of the inverse of an integer matrix of determinant 1  *)
(* is in the group and commutes with the section: the translates             *)
(* f(incl(iw z) ** h) are the functions f(h ** incl(iw z)), h in the group.  *)
(* ------------------------------------------------------------------------- *)

let LTDW_FIN_TRANSLATE_COMMUTE = prove
 (`!(k:A ring) (w:A->real) (a:int) (b:int) (c:int) (d:int) (z:complex).
     number_field k /\ w IN real_infinite_places k /\ a * d - b * c = &1
     ==>
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          finite_adele_map (ring_of_integers k,k) I
                           ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                                       (ring_of_int k (--c)) (ring_of_int k a)
                             :A^2^2)$i$j))
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         IN group_carrier(general_linear_group(adele_ring k)) /\
         ring_matrix_mul (adele_ring k)
            (arch_gl_incl_at k w
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          finite_adele_map (ring_of_integers k,k) I
                           ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                                       (ring_of_int k (--c)) (ring_of_int k a)
                             :A^2^2)$i$j))
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         =
         ring_matrix_mul (adele_ring k)
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          finite_adele_map (ring_of_integers k,k) I
                           ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                                       (ring_of_int k (--c)) (ring_of_int k a)
                             :A^2^2)$i$j))
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
            (arch_gl_incl_at k w
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC FIN_PART_INT_GL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:int) * d - b * c = &1` THEN INT_ARITH_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LTDW_FIN_PART_ARCH_COMMUTE THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_OF_INT] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; REAL_CX]]);;

let LTDW_DESCENT_TRANSLATE = prove
 (`!(k:A ring) (w:A->real) f (wt:int) (a:int) (b:int) (c:int) (d:int) z.
     number_field k /\ w IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) g) = f g) /\
     a * d - b * c = &1 /\ &0 < Im z
     ==> f(arch_gl_incl_at k w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2)) =
         complex_zpow (automorphy_factor (ring_mat2 a b c d) z /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z))) wt /
         Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) *
         f(ring_matrix_mul (adele_ring k)
            (arch_gl_incl_at k w
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          finite_adele_map (ring_of_integers k,k) I
                           ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                                       (ring_of_int k (--c)) (ring_of_int k a)
                             :A^2^2)$i$j))
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          )`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LTDW_DESCENT_TRANSLATE_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(SPEC_ALL LTDW_FIN_TRANSLATE_COMMUTE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]);;

(* ------------------------------------------------------------------------- *)
(* The same for the function Phi(z) = Im(z)^(-1/2) f(incl(iw z)), whose      *)
(* absolute value is invariant: the translate                                *)
(*   Phi_A(z) = (j / |j|)^(-wt) Phi(A z)                                     *)
(* is Im(z)^(-1/2) f(incl(iw z) ** fin(A^-1)).                               *)
(* ------------------------------------------------------------------------- *)

let LTDW_SQRT_IM_MOEBIUS = prove
 (`!(a:int) (b:int) (c:int) (d:int) (z:complex).
        a * d - b * c = &1 /\ &0 < Im z
        ==> ~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0)) /\
            ~(Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) = Cx(&0)) /\
            Cx(inv(sqrt(Im(fractional_linear (ring_mat2 a b c d) z)))) =
            Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) *
                Cx(inv(sqrt(Im z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`]
    IWASAWA_SECTION_MOEBIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO] THEN
  ASM_REWRITE_TAC[IM_FRACTIONAL_LINEAR; INTEGER_MATRIX_DET_MAT2; int_of_num_th;
                  REAL_MUL_LID] THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ; SQRT_DIV] THEN
  SIMP_TAC[POW_2_SQRT; NORM_POS_LE; REAL_INV_DIV] THEN
  REWRITE_TAC[real_div]);;

let LTDW_PHI_TRANSLATE = prove
 (`!(k:A ring) (w:A->real) f (wt:int) (a:int) (b:int) (c:int) (d:int) z.
     number_field k /\ w IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) g) = f g) /\
     a * d - b * c = &1 /\ &0 < Im z
     ==> complex_zpow (automorphy_factor (ring_mat2 a b c d) z /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z)))
                           (--wt) *
         Cx(inv(sqrt(Im(fractional_linear (ring_mat2 a b c d) z)))) *
         f(arch_gl_incl_at k w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2)) =
         Cx(inv(sqrt(Im z))) *
         f(ring_matrix_mul (adele_ring k)
            (arch_gl_incl_at k w
              ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))
            ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                           else ring_0 (infinite_adele_ring k)),
                          finite_adele_map (ring_of_integers k,k) I
                           ((ring_mat2 (ring_of_int k d) (ring_of_int k (--b))
                                       (ring_of_int k (--c)) (ring_of_int k a)
                             :A^2^2)$i$j))
             :(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
          )`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LTDW_DESCENT_TRANSLATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`]
    LTDW_SQRT_IM_MOEBIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`automorphy_factor (ring_mat2 a b c d) z /
    Cx(norm(automorphy_factor (ring_mat2 a b c d) z))`; `wt:int`]
   LTDW_ZPOW_NEG_UNIT) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) = Cx(&0))`
    THEN
    UNDISCH_TAC `~(automorphy_factor (ring_mat2 a b c d) z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `~(Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) = Cx(&0))`
  THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* T3, first form. Gamma0 of the level with the value of the central         *)
(* character at a unit e of the finite adeles that is congruent to the       *)
(* upper left entry modulo the level (SLASH_GAMMA0_FIN for weight wt; the    *)
(* finite part is GAMMA0_FIN_CHAR, which needs no weight).                   *)
(* ------------------------------------------------------------------------- *)

let LTDW_GAMMA0_FIN_TRANSLATE = prove
 (`!(k:A ring) (w:A->real) f xi (n:A->bool) e (wt:int)
    (a:int) (b:int) (c:int) (d:int) (z:complex).
     number_field k /\ w IN real_infinite_places k /\
     ring_ideal (ring_of_integers k) n /\
     complex_embeddings k HAS_SIZE 1 /\
     has_arch_character_at0 k w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\ g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k) g
                   (arch_gl_incl_at k w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) g) = f g) /\
     (!x g. ring_unit (adele_ring k) x /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_scalar (adele_ring k) x) g) = xi x * f g) /\
     (!g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
            x IN adelic_level_one k n INTER
                 {g | g IN group_carrier(general_linear_group(adele_ring k)) /\
                      ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring k))
                                (ring_0(infinite_adele_ring k))
                                (ring_0(infinite_adele_ring k))
                                (ring_1(infinite_adele_ring k))}
            ==> f(ring_matrix_mul (adele_ring k) g x) = f g) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     e IN integral_finite_adeles (ring_of_integers k) /\
     ring_inv (finite_adele_ring(ring_of_integers k)) e IN
       integral_finite_adeles (ring_of_integers k) /\
     ring_sub (finite_adele_ring(ring_of_integers k))
       (finite_adele_map (ring_of_integers k,k) I (ring_of_int k a)) e IN
     finite_adele_ideal_ball (ring_of_integers k) n /\
     ring_of_int k c IN n /\ a * d - b * c = &1 /\ &0 < Im z
     ==> f(arch_gl_incl_at k w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2)) =
         complex_zpow (automorphy_factor (ring_mat2 a b c d) z /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z))) wt /
         Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) *
         xi(ring_1(infinite_adele_ring k),e) *
         f(arch_gl_incl_at k w
            ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LTDW_DESCENT_TRANSLATE_LEFT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL GAMMA0_FIN_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(Im z) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The values of a Dirichlet character at integers:                          *)
(* omega (num_of_int (d rem &D)).                                            *)
(* ------------------------------------------------------------------------- *)

let LTDW_ZCHAR_CONG = prove
 (`!D (omega:num->complex) (m:num) (a:int).
        ~(D = 0) /\ dirichlet_character D omega /\ (&m == a) (mod &D)
        ==> omega m = omega (num_of_int (a rem &D))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `D:num` THEN
  ASM_REWRITE_TAC[num_congruent] THEN
  SUBGOAL_THEN `&0:int <= a rem &D` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_REM_POS THEN ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_CONG_RREM]]);;

let LTDW_ZCHAR_MUL_UNIT = prove
 (`!D (omega:num->complex) (a:int) (d:int).
        ~(D = 0) /\ dirichlet_character D omega /\ (a * d == &1) (mod &D)
        ==> omega (num_of_int (a rem &D)) * omega (num_of_int (d rem &D)) =
            Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
  TRANS_TAC EQ_TRANS `(omega:num->complex) 1` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]] THEN
  MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `D:num` THEN
  ASM_REWRITE_TAC[num_congruent; GSYM INT_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&0:int <= a rem &D /\ &0:int <= d rem &D`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  UNDISCH_TAC `((a:int) * d == &1) (mod &D)` THEN
  MP_TAC(SPECL [`a:int`; `a:int`; `&D:int`] INT_CONG_LREM) THEN
  MP_TAC(SPECL [`d:int`; `d:int`; `&D:int`] INT_CONG_LREM) THEN
  REWRITE_TAC[INT_CONG_REFL] THEN
  SPEC_TAC(`(a:int) rem &D`,`a':int`) THEN
  SPEC_TAC(`(d:int) rem &D`,`d':int`) THEN
  SPEC_TAC(`&D:int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

let LTDW_ZCHAR_MINUS_ONE = prove
 (`!D (omega:num->complex).
        ~(D = 0) ==> omega (num_of_int ((-- &1) rem &D)) = omega(D - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `-- &1 rem &D:int = &(D - 1)`
   (fun th -> REWRITE_TAC[th; NUM_OF_INT_OF_NUM]) THEN
  MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC `-- &1:int` THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; ARITH_RULE `~(D = 0) ==> 1 <= D`] THEN
  UNDISCH_TAC `~(D = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MP_TAC(SPEC `D:num` INT_POS) THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The central character on the units of the finite adeles, when it is a     *)
(* Dirichlet character omega modulo D times the idele norm (hypothesis XI):  *)
(* at the idele p / (uniformizer at p) it is inv(omega p) for the primes p   *)
(* not dividing D (XI_FIN_UNIFORMIZER_CHI, for a character with square 1,    *)
(* from the Hecke eigenvalue), hence it is inv(omega a) at a unit congruent  *)
(* to a modulo the level (RAT_HEPS_OF_REALIZATION, for chi_-3; here by       *)
(* RAT_XI_FIN_UNIT_REP, which is general).                                   *)
(* ------------------------------------------------------------------------- *)

let LTDW_XI_FIN_UNIFORMIZER_DIRICHLET = prove
 (`!(f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)->complex)
    (xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool)->complex)
    (w:real->real) (D:num) (omega:num->complex) (p:num).
     w IN real_infinite_places rational_field /\
     (?g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
          ~(f g = Cx(&0))) /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!x g. ring_unit (adele_ring rational_field) x /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_scalar (adele_ring rational_field) x) g) =
                xi x * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     prime p /\ ~(p divides D)
     ==> xi(ring_1(infinite_adele_ring rational_field),
            ring_mul (finite_adele_ring(ring_of_integers rational_field))
             (finite_adele_map (ring_of_integers rational_field,
                                rational_field) I (&p:real))
             (ring_inv (finite_adele_ring(ring_of_integers rational_field))
               (SND(ring_matrix_det (adele_ring rational_field)
                 (hecke_generator rational_field
                   (ideal_generated (ring_of_integers rational_field)
                     {&p:real})))))) = inv(omega p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`;
   `f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))
       ^2^2)->complex`;
   `xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool)
       ->complex`] XI_CENTRAL_MUL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL
   [`xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool)
       ->complex`; `p:num`] XI_FIN_UNIFORMIZER_QUOT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `complex_embeddings rational_field HAS_SIZE 1` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM]; ALL_TAC]
       THEN
  SUBGOAL_THEN `&0 < (&p:real)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `infinite_place_embedding rational_field w (&p:real) = Cx(&p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_COMPLEX_EMBEDDING_CX THEN REWRITE_TAC[RATIONAL_NUM;
       ETA_AX] THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]; ALL_TAC]
        THEN
  MP_TAC(ISPECL [`rational_field`; `w:real->real`;
   `f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))
       ^2^2)->complex`;
   `xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool)
       ->complex`; `&p:real`; `&p:real`] XI_FIN_PRINCIPAL_ARCH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [ACCEPT_TAC NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIRST_ASSUM
        ACCEPT_TAC;
           EXISTS_TAC
            `g:((((real->complex)->complex)#((real->bool)->(num->real->bool)
                #(num->real->bool)->bool))^2^2)` THEN
           ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field) (ideal_generated
       (ring_of_integers rational_field) {&p:real}) /\
    ~((ideal_generated (ring_of_integers rational_field) {&p:real}) = {ring_0
        rational_field})`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_0 rational_field = ring_0(ring_of_integers
       rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring rational_field)
     (ring_matrix_det (adele_ring rational_field)
       (hecke_generator rational_field
         (ideal_generated (ring_of_integers rational_field) {&p:real})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`;
                   `ideal_generated (ring_of_integers rational_field)
                      {&p:real}`] HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                    GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`D:num`; `omega:num->complex`; `p:num`]
    DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let LTDW_XI_FIN_UNIT_DIRICHLET = prove
 (`!(f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)->complex)
    (xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool)->complex)
    (w:real->real) (n:real->bool) (D:num) (omega:num->complex).
     w IN real_infinite_places rational_field /\
     (?g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
          ~(f g = Cx(&0))) /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!x g. ring_unit (adele_ring rational_field) x /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_scalar (adele_ring rational_field) x) g) =
                xi x * f g) /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0 rational_field}) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x))
     ==> !a:int.
           coprime(a,&(ideal_norm (ring_of_integers rational_field) n)) /\
           coprime(a,&D)
           ==> ?e. ring_unit
                    (finite_adele_ring(ring_of_integers rational_field)) e /\
                   e IN integral_finite_adeles
                         (ring_of_integers rational_field) /\
                   ring_inv
                    (finite_adele_ring(ring_of_integers rational_field)) e IN
                   integral_finite_adeles (ring_of_integers rational_field) /\
                   ring_sub
                    (finite_adele_ring(ring_of_integers rational_field))
                    (finite_adele_map
                      (ring_of_integers rational_field,rational_field) I
                      (ring_of_int rational_field a)) e IN
                   finite_adele_ideal_ball
                    (ring_of_integers rational_field) n /\
                   xi(ring_1(infinite_adele_ring rational_field),e) =
                   inv(omega (num_of_int (a rem &D)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `FINITE(ring_carrier(quotient_ring (ring_of_integers
      rational_field) n))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  ABBREV_TAC `N = ideal_norm (ring_of_integers rational_field) n` THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `1 <= N ==> ~(N = 0)`) THEN EXPAND_TAC "N" THEN
    MATCH_MP_TAC IDEAL_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`;
   `f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool))^2^2)->complex`;
   `xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool)->complex`] XI_CENTRAL_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!c. ring_of_int rational_field c IN n ==> (&N:int) divides c`
      ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "N" THEN
    MATCH_MP_TAC RAT_IDEAL_IN_IMP_NORM_DIVIDES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c. (&N:int) divides c ==> ring_of_int rational_field c IN n`
      ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "N" THEN DISCH_TAC THEN
    MATCH_MP_TAC RAT_IDEAL_NORM_DIVIDES_IMP_IN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(omega:num->complex) 1 = Cx(&1) /\
    (!a b. omega(a * b) = omega a * omega b)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1; DIRICHLET_CHARACTER_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`xi:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool)->complex`;
    `\m:num. inv((omega:num->complex) m)`; `n:real->bool`; `N:num`;
    `D:num`] RAT_XI_FIN_UNIT_REP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_INV_1; COMPLEX_INV_MUL] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC LTDW_XI_FIN_UNIFORMIZER_DIRICHLET THEN
    MAP_EVERY EXISTS_TAC
     [`f:((((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
          real->bool)->bool))^2^2)->complex`;
      `w:real->real`; `D:num`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP PRIME_COPRIME_EQ th)]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "rep")] THEN
  X_GEN_TAC `a:int` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. 0 < m /\ (&m:int == a) (mod &(N * D))`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)
  THENL
   [EXISTS_TAC `num_of_int(a rem &(N * D)) + N * D` THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 0 < m + n`; MULT_EQ_0] THEN
    SUBGOAL_THEN `&0:int <= a rem &(N * D)` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_REM_POS THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; MULT_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; INT_OF_NUM_OF_INT] THEN
    MP_TAC(SPECL [`a:int`; `a:int`; `&(N * D):int`] INT_CONG_LREM) THEN
    REWRITE_TAC[INT_CONG_REFL] THEN
    SPEC_TAC(`(a:int) rem &(N * D)`,`r:int`) THEN
    SPEC_TAC(`&(N * D):int`,`q:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REMOVE_THEN "rep" (MP_TAC o SPECL [`m:num`; `a:int`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[num_coprime] THEN
    UNDISCH_TAC `(&m:int == a) (mod &(N * D))` THEN
    UNDISCH_TAC `coprime(a:int,&D)` THEN
    UNDISCH_TAC `coprime(a:int,&N)` THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    SPEC_TAC(`&m:int`,`m:int`) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
    SPEC_TAC(`&D:int`,`d:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC LTDW_ZCHAR_CONG THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(&m:int == a) (mod &(N * D))` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`&m:int`,`m:int`) THEN SPEC_TAC(`&N:int`,`n:int`) THEN
  SPEC_TAC(`&D:int`,`d:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* T3, second form: for ring_mat2 a b c d in Gamma0 of a common multiple of  *)
(* the norm of the level and of D, with omega(d).                            *)
(* ------------------------------------------------------------------------- *)

let LTDW_GAMMA0_DIRICHLET_TRANSLATE = prove
 (`!(w:real->real) f xi (n:real->bool) (D:num) (omega:num->complex)
    (wt:int) (a:int) (b:int) (c:int) (d:int) (z:complex).
     w IN real_infinite_places rational_field /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0 rational_field}) /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (?g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
          ~(f g = Cx(&0))) /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!x g. ring_unit (adele_ring rational_field) x /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_scalar (adele_ring rational_field) x) g) =
                xi x * f g) /\
     (!g x. g IN group_carrier(general_linear_group
                                (adele_ring rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                                          (adele_ring rational_field)) /\
                      ((lambda i j. FST(g$i$j))
                       :((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     &(ideal_norm (ring_of_integers rational_field) n) divides c /\
     &D divides c /\ a * d - b * c = &1 /\ &0 < Im z
     ==> f(arch_gl_incl_at rational_field w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2)) =
         complex_zpow (automorphy_factor (ring_mat2 a b c d) z /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z))) wt /
         Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) *
         omega (num_of_int (d rem &D)) *
         f(arch_gl_incl_at rational_field w
            ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPEC_ALL LTDW_XI_FIN_UNIT_DIRICHLET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:int`) THEN ANTS_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(a:int) * d - b * c = &1`; `(&D:int) divides c`;
      `(&(ideal_norm (ring_of_integers rational_field) n):int) divides c`]
    THEN
    SPEC_TAC(`&(ideal_norm (ring_of_integers rational_field) n):int`,
             `m:int`) THEN
    SPEC_TAC(`&D:int`,`q:int`) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `e:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL (ISPEC `rational_field` LTDW_GAMMA0_FIN_TRANSLATE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                    RAT_COMPLEX_EMBEDDINGS_SING; HAS_SIZE; FINITE_SING;
                    CARD_SING] THEN
    MATCH_MP_TAC RAT_IDEAL_NORM_DIVIDES_IMP_IN THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD `x * y = Cx(&1) ==> inv x = y`) THEN
  MATCH_MP_TAC LTDW_ZCHAR_MUL_UNIT THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(a:int) * d - b * c = &1`; `(&D:int) divides c`] THEN
  SPEC_TAC(`&D:int`,`q:int`) THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The same for Phi(z) = Im(z)^(-1/2) f(incl(iw z)):                         *)
(*   Phi(A z) = (j / |j|)^wt * omega(d) * Phi(z).                            *)
(* ------------------------------------------------------------------------- *)

let LTDW_PHI_GAMMA0_DIRICHLET = prove
 (`!(w:real->real) f xi (n:real->bool) (D:num) (omega:num->complex)
    (wt:int) (a:int) (b:int) (c:int) (d:int) (z:complex).
     w IN real_infinite_places rational_field /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0 rational_field}) /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (?g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
          ~(f g = Cx(&0))) /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!x g. ring_unit (adele_ring rational_field) x /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_scalar (adele_ring rational_field) x) g) =
                xi x * f g) /\
     (!g x. g IN group_carrier(general_linear_group
                                (adele_ring rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                                          (adele_ring rational_field)) /\
                      ((lambda i j. FST(g$i$j))
                       :((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     &(ideal_norm (ring_of_integers rational_field) n) divides c /\
     &D divides c /\ a * d - b * c = &1 /\ &0 < Im z
     ==> Cx(inv(sqrt(Im(fractional_linear (ring_mat2 a b c d) z)))) *
         f(arch_gl_incl_at rational_field w
            ((lambda i j. Cx(iwasawa_section_gl
                            (fractional_linear (ring_mat2 a b c d)
                             z)$i$j)):complex^2^2)) =
         complex_zpow (automorphy_factor (ring_mat2 a b c d) z /
                       Cx(norm(automorphy_factor (ring_mat2 a b c d) z))) wt *
         omega (num_of_int (d rem &D)) *
         Cx(inv(sqrt(Im z))) *
         f(arch_gl_incl_at rational_field w
            ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP LTDW_GAMMA0_DIRICHLET_TRANSLATE) THEN
  MP_TAC(SPECL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`]
    LTDW_SQRT_IM_MOEBIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(Cx(norm(automorphy_factor (ring_mat2 a b c d) z)) = Cx(&0))`
  THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* T4. Parity: (-1)^wt = omega(-1) = omega(D - 1). It is T3 for the matrix   *)
(* -1 (which fixes every z, with j = -1) at a point where the function is    *)
(* not zero (T5). With LTDW_CENTRAL_CHARACTER_NEG: the central character at  *)
(* the idele -1 at the real place, 1 elsewhere, has the value omega(D - 1).  *)
(* ------------------------------------------------------------------------- *)

let LTDW_PARITY = prove
 (`!(w:real->real) f xi (n:real->bool) (D:num) (omega:num->complex)
    (wt:int).
     w IN real_infinite_places rational_field /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0 rational_field}) /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (?g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
          ~(f g = Cx(&0))) /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!x g. ring_unit (adele_ring rational_field) x /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_scalar (adele_ring rational_field) x) g) =
                xi x * f g) /\
     (!g x. g IN group_carrier(general_linear_group
                                (adele_ring rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                                          (adele_ring rational_field)) /\
                      ((lambda i j. FST(g$i$j))
                       :((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x))
     ==> complex_zpow (--Cx(&1)) wt = omega (num_of_int ((-- &1) rem &D)) /\
         omega (num_of_int ((-- &1) rem &D)) = omega(D - 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC LTDW_ZCHAR_MINUS_ONE THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPEC_ALL(SPEC `Cx` (GEN `om:real->complex`
   (SPEC_ALL LTDW_RAT_DESCENT_NONZERO)))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  MP_TAC(SPECL [`-- &1:int`; `&0:int`; `&0:int`; `-- &1:int`; `z:complex`]
   (GENL [`a:int`; `b:int`; `c:int`; `d:int`; `z:complex`]
     (SPEC_ALL LTDW_GAMMA0_DIRICHLET_TRANSLATE))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_DIVIDES_0] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2) z = z /\
    automorphy_factor (ring_mat2 (-- &1) (&0) (&0) (-- &1):int^2^2) z =
        --Cx(&1)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; AUTOMORPHY_FACTOR_MAT2; int_neg_th;
                int_of_num_th; CX_NEG] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM; COMPLEX_DIV_1] THEN
  MP_TAC(SPEC `wt:int` COMPLEX_ZPOW_MINUS_ONE) THEN
  COND_CASES_TAC THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* T6. Square integrability of the translates near the cusp:                 *)
(* RAT_ADELE_L2_BOX_INTEGRABLE_HAAR at the finite part of the inverse of an  *)
(* integer matrix of determinant 1 (DESCENT_FIN_L2_BOX_RATIONAL, a local     *)
(* lemma of cuspleg.ml, with the weight wt in place of its hypothesis on     *)
(* rotations), the same for Phi_A(z) = (j / |j|)^(-wt) Phi(A z), and for     *)
(* Phi(A z) (the factor has absolute value one).                             *)
(* ------------------------------------------------------------------------- *)

let LTDW_DESCENT_FIN_L2_BOX = prove
 (`!
    (m:((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       measure_space)
    (w:real->real)
    (f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex)
    (wt:int) (a:int) (b:int) (c:int) (d:int) (n:real->bool).
     haar_measure (general_linear_group (adele_ring rational_field))
       (general_linear_topology (adele_ring rational_field)
                                (adele_topology rational_field)) m /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0 rational_field}) /\
     (!g x. g IN group_carrier(general_linear_group
                                (adele_ring rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                                          (adele_ring rational_field)) /\
                      ((lambda i j. FST(g$i$j))
                       :((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     a * d - b * c = &1 /\
     f IN measure_lp
           (restrict_measure m
             (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
                                    (&2))) (&2) /\
     borel_measurable_map
      (subtopology (general_linear_topology (adele_ring rational_field)
                                            (adele_topology rational_field))
        (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2)),
       euclidean) f
     ==> (\p:real^(1,1)finite_sum.
            lift(norm(inv(Cx(Im(Cx(drop(fstcart p)) +
                                Cx(drop(sndcart p)) * ii))) *
                      f(ring_matrix_mul (adele_ring rational_field)
                         (arch_gl_incl_at rational_field w
                           ((lambda i j.
                               Cx(iwasawa_section_gl
                                   (Cx(drop(fstcart p)) +
                                    Cx(drop(sndcart p)) * ii)$i$j))
                            :complex^2^2))
            ((lambda i j. (if i = j
                           then ring_1 (infinite_adele_ring rational_field)
                           else ring_0 (infinite_adele_ring rational_field)),
                          finite_adele_map
                           (ring_of_integers rational_field,rational_field) I
                           ((ring_mat2 (ring_of_int rational_field d)
                                       (ring_of_int rational_field (--b))
                                       (ring_of_int rational_field (--c))
                                       (ring_of_int rational_field a)
                             :real^2^2)$i$j))
             :(((real->complex)->complex)#
               ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
                        )) pow 2 *
                 inv(drop(sndcart p))))
         absolutely_integrable_on
         (interval[vec 0,vec 1] PCROSS {y:real^1 | &1 / &2 <= drop y})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       measure_space`;
    `w:real->real`;
    `f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex`;
    `(lambda i j. finite_adele_map
                   (ring_of_integers rational_field,rational_field) I
                   ((ring_mat2 (ring_of_int rational_field d)
                               (ring_of_int rational_field (--b))
                               (ring_of_int rational_field (--c))
                               (ring_of_int rational_field a)
                     :real^2^2)$i$j))
     :((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2`;
    `n:real->bool`] RAT_ADELE_L2_BOX_INTEGRABLE_HAAR) THEN
  REWRITE_TAC[LTDW_FIN_PART_LAMBDA] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARCH_GL_INCL_SCALAR_CENTRAL];
    MATCH_MP_TAC LTDW_KINF_NORM_OF_ARCH_CHARACTER THEN
    EXISTS_TAC `wt:int` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RAT_INT_MAT2_FIN_IN_FINITE_LEVEL_ZERO THEN
    ASM_REWRITE_TAC[]]);;

let LTDW_PHI_TRANSLATE_L2_BOX = prove
 (`!
    (m:((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       measure_space)
    (w:real->real)
    (f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex)
    (wt:int) (a:int) (b:int) (c:int) (d:int) (n:real->bool).
     haar_measure (general_linear_group (adele_ring rational_field))
       (general_linear_topology (adele_ring rational_field)
                                (adele_topology rational_field)) m /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     ring_ideal (ring_of_integers rational_field) n /\
     ~(n = {ring_0 rational_field}) /\
     (!g x. g IN group_carrier(general_linear_group
                                (adele_ring rational_field)) /\
            x IN adelic_level_one rational_field n INTER
                 {g | g IN group_carrier(general_linear_group
                                          (adele_ring rational_field)) /\
                      ((lambda i j. FST(g$i$j))
                       :((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     a * d - b * c = &1 /\
     f IN measure_lp
           (restrict_measure m
             (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
                                    (&2))) (&2) /\
     borel_measurable_map
      (subtopology (general_linear_topology (adele_ring rational_field)
                                            (adele_topology rational_field))
        (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2)),
       euclidean) f
     ==> (\p:real^(1,1)finite_sum.
            lift(norm(complex_zpow
                       (automorphy_factor (ring_mat2 a b c d)
                             (Cx(drop(fstcart p)) +
                              Cx(drop(sndcart p)) * ii) /
                        Cx(norm(automorphy_factor (ring_mat2 a b c d)
                                     (Cx(drop(fstcart p)) +
                                      Cx(drop(sndcart p)) * ii))))
                       (--wt) *
                      Cx(inv(sqrt(Im(fractional_linear (ring_mat2 a b c d)
                                       (Cx(drop(fstcart p)) +
                                        Cx(drop(sndcart p)) * ii))))) *
                      f(arch_gl_incl_at rational_field w
                         ((lambda i j.
                             Cx(iwasawa_section_gl
                                 (fractional_linear (ring_mat2 a b c d)
                                   (Cx(drop(fstcart p)) +
                                    Cx(drop(sndcart p)) * ii))$i$j))
                          :complex^2^2))) pow 2 *
                 inv(drop(sndcart p) pow 2)))
         absolutely_integrable_on
         (interval[vec 0,vec 1] PCROSS {y:real^1 | &1 / &2 <= drop y})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LTDW_DESCENT_FIN_L2_BOX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "h2")] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_EQ THEN
  USE_THEN "h2" (fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "h2" ACCEPT_TAC] THEN
  REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
              IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN STRIP_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ABBREV_TAC `z = Cx(drop(x:real^1)) + Cx(drop(y:real^1)) * ii` THEN
  SUBGOAL_THEN `Im z = drop(y:real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN
    REWRITE_TAC[IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < drop(y:real^1)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL (ISPEC `rational_field` LTDW_PHI_TRANSLATE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                    RAT_COMPLEX_EMBEDDINGS_SING; HAS_SIZE; FINITE_SING;
                    CARD_SING];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV; COMPLEX_NORM_CX;
              REAL_ABS_INV] THEN
  SUBGOAL_THEN
   `&0 < sqrt(drop(y:real^1)) /\ sqrt(drop y) pow 2 = drop y`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < (x:real) ==> abs x = x`] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 < sqrt(drop(y:real^1))`;
    `sqrt(drop(y:real^1)) pow 2 = drop y`] THEN
  SPEC_TAC(`sqrt(drop(y:real^1))`,`s:real`) THEN GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* T8. The summary for a continuous realization of weight wt with the        *)
(* scalar law SCR and the central character XI.                              *)
(* ------------------------------------------------------------------------- *)

let LTDW_REALIZATION_CLAUSES = prove
 (`!
    (m:((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       measure_space)
    (d:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->bool)
    z u gen n (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    (f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex)
    xi s.
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))
       (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
       (f,xi,s)
     ==>
     haar_measure (general_linear_group (adele_ring rational_field))
       (general_linear_topology (adele_ring rational_field)
                                (adele_topology rational_field)) m /\
     (?g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field)) /\
          ~(f g = Cx(&0))) /\
     (!q g. q IN group_carrier(general_linear_group
                                rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!x g. ring_unit (adele_ring rational_field) x /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_scalar (adele_ring rational_field) x) g) =
                xi x * f g) /\
     (!g x. g IN group_carrier(general_linear_group
                                (adele_ring rational_field)) /\
            x IN adelic_level_one rational_field N INTER
                 {g | g IN group_carrier(general_linear_group
                                          (adele_ring rational_field)) /\
                      ((lambda i j. FST(g$i$j))
                       :((real->complex)->complex)^2^2) =
                      ring_mat2 (ring_1(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_0(infinite_adele_ring rational_field))
                                (ring_1(infinite_adele_ring rational_field))}
            ==> f(ring_matrix_mul (adele_ring rational_field) g x) = f g) /\
     f IN measure_lp
           (restrict_measure m
             (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
                                    (&2))) (&2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[smooth_cusp_realization_at; adelic_cusp_form;
              automorphic_function; production_pins] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_SMT_TAC[]);;

let LTDW_AUTOMORPHIC_OF_REALIZATION = prove
 (`!
    (m:((((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
       measure_space)
    (d:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->bool)
    z u gen n (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    (f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex)
    xi s (w:real->real) (wt:int) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))
       (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map (general_linear_topology (adele_ring rational_field)
                       (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt) f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x))
     ==> (!M A y.
            ideal_norm (ring_of_integers rational_field) N divides M /\
            D divides M /\ A IN congruence_subgroup_0 M /\ y IN upper_halfplane
            ==> Cx(inv(sqrt(Im(fractional_linear A y)))) *
                f(arch_gl_incl_at rational_field w
                   ((lambda i j.
                     Cx(iwasawa_section_gl (fractional_linear A y)$i$j))
                    :complex^2^2)) =
                complex_zpow
                    (automorphy_factor A y / Cx(norm(automorphy_factor A y)))
                        wt *
                omega (num_of_int ((A$2$2) rem &D)) *
                Cx(inv(sqrt(Im y))) *
                f(arch_gl_incl_at rational_field w
                   ((lambda i j. Cx(iwasawa_section_gl y$i$j))
                    :complex^2^2))) /\
         complex_zpow (--Cx(&1)) wt = omega(D - 1) /\
         ~(!y. y IN upper_halfplane
               ==> Cx(inv(sqrt(Im y))) *
                   f(arch_gl_incl_at rational_field w
                      ((lambda i j. Cx(iwasawa_section_gl y$i$j))
                       :complex^2^2)) = Cx(&0)) /\
         (!A. A IN group_carrier modular_group
              ==> (\p:real^(1,1)finite_sum.
                     lift(norm(complex_zpow
                                (automorphy_factor A (Cx(drop(fstcart p)) +
                                         Cx(drop(sndcart p)) * ii) /
                                 Cx(norm(automorphy_factor A
                                          (Cx(drop(fstcart p)) +
                                           Cx(drop(sndcart p)) * ii))))
                                (--wt) *
                               Cx(inv(sqrt(Im(fractional_linear A
                                                (Cx(drop(fstcart p)) +
                                                 Cx(drop(sndcart p)) *
                                                 ii))))) *
                               f(arch_gl_incl_at rational_field w
                                  ((lambda i j.
                                      Cx(iwasawa_section_gl
                                          (fractional_linear A
                                            (Cx(drop(fstcart p)) +
                                             Cx(drop(sndcart p)) * ii))
                                         $i$j))
                                   :complex^2^2))) pow 2 *
                          inv(drop(sndcart p) pow 2)))
                  absolutely_integrable_on
                  (interval[vec 0,vec 1] PCROSS
                   {y:real^1 | &1 / &2 <= drop y}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LTDW_REALIZATION_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `M:num` THEN
    REWRITE_TAC[FORALL_MAT2; IN_CONGRUENCE_SUBGROUP_0_MAT2;
                RING_MAT2_COMPONENT;
                IN_UPPER_HALFPLANE] THEN
    MAP_EVERY X_GEN_TAC
     [`a0:int`; `b0:int`; `c0:int`; `d0:int`; `y:complex`] THEN
    STRIP_TAC THEN MATCH_MP_TAC LTDW_PHI_GAMMA0_DIRICHLET THEN
    MAP_EVERY EXISTS_TAC
     [`xi:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
          ->complex`;
      `N:real->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&M:int) divides c0`; `(D:num) divides M`;
      `ideal_norm (ring_of_integers rational_field) N divides M`] THEN
    REWRITE_TAC[num_divides] THEN
    SPEC_TAC(`&(ideal_norm (ring_of_integers rational_field) N):int`,
             `q:int`) THEN
    SPEC_TAC(`&D:int`,`r:int`) THEN SPEC_TAC(`&M:int`,`t:int`) THEN
    CONV_TAC INTEGER_RULE;
    MP_TAC(ISPECL
     [`w:real->real`;
      `f:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
         ->complex`;
      `xi:((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
          ->complex`;
      `N:real->bool`; `D:num`; `omega:num->complex`; `wt:int`]
     LTDW_PARITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    MP_TAC(ISPECL
     [`w:real->real`;
      `f:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
         ->complex`;
      `Cx`; `wt:int`; `N:real->bool`] LTDW_RAT_DESCENT_NONZERO) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:complex` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `y:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE; COMPLEX_ENTIRE; CX_INJ; REAL_INV_EQ_0;
                    SQRT_EQ_0] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a0:int`; `b0:int`; `c0:int`; `d0:int`] THEN
    DISCH_TAC THEN MATCH_MP_TAC LTDW_PHI_TRANSLATE_L2_BOX THEN
    MAP_EVERY EXISTS_TAC
     [`m:((((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)
         measure_space`;
      `N:real->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_BOREL_MEASURABLE_MAP THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := ltdescentweight_saved_interface;;
