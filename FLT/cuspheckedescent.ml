(* ========================================================================= *)
(* Hecke relation of the weight-one descent over the rationals: for a        *)
(* weight-one cusp realization f as in FLT/cuspdescent.ml and a good         *)
(* prime p (p not 3, prime to the norm of the level N, its ideal outside     *)
(* the finite bad set s), the q-coefficients c of the classical descent      *)
(* F(y) = f(g y) / Im y satisfy c(p r) + chi3(p) c(r / p) = a(p) c(r),       *)
(* the second term only when p divides r (a(p) the Hecke eigenvalue).        *)
(* ========================================================================= *)

needs "Multivariate/paths.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "FLT/adele_l2box.ml";;
needs "FLT/mf_forms.ml";;
needs "FLT/ratidele.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adeles.ml";;
needs "FLT/adelic_lattices.ml";;
needs "FLT/adelic_strong_approx.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/archadelic.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/cuspgeneral.ml";;
needs "FLT/cusprealization.ml";;
needs "FLT/gltopology.ml";;
needs "FLT/ideles.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/localfield.ml";;
needs "FLT/localgl2.ml";;
needs "FLT/ltgalois.ml";;
needs "FLT/mf_character.ml";;
needs "FLT/mf_eisspace.ml";;
needs "FLT/mf_group.ml";;
needs "FLT/mf_heckechar.ml";;
needs "FLT/mf_level.ml";;
needs "FLT/mf_newform_transport.ml";;
needs "FLT/mf_weil.ml";;
needs "FLT/siegelsets.ml";;
needs "FLT/cuspdescent.ml";;

(* ------------------------------------------------------------------------- *)
(* The lemmas of the proof of WEIGHT_ONE_CUSP_FORM_HECKE_RELATION, in the    *)
(* order of the proof. They are top-level theorems, so that other files can  *)
(* use them (FLT/ltheckepointwise.ml). The theorem itself is the last        *)
(* one of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

let FRACTIONATE_IRREDUCIBLE_NE_1 = prove
 (`!(R:A ring) (w:A).
     ring_irreducible R w
     ==> ~(ring_fractionate R {a | ring_regular R a} w = ring_1(fraction_ring
         R))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `R:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  SUBGOAL_THEN `w = ring_1(R:A ring)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[RING_1]; ASM_MESON_TAC[RING_UNIT_1]]);;

let HECKEW_PRIME_WEIGHT_ONE = prove
 (`!(chi:num->complex) p (f:complex->complex) z.
     prime p /\ chi 1 = Cx(&1)
     ==> heckew chi p 1 f z =
         chi p * f(Cx(&p) * z) +
         vsum {b | b < p} (\b. inv(Cx(&p)) * f((z + Cx(&b)) / Cx(&p)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  REWRITE_TAC[heckew; SUB_REFL; complex_pow; COMPLEX_MUL_LID] THEN
  ASM_SIMP_TAC[HNF_PRIME; VSUM_CLAUSES; FINITE_UPMATS] THEN
  SUBGOAL_THEN `~((ring_mat2 (&p) (&0) (&0) (&1):int^2^2) IN upmats p)`
  (fun th ->
      REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IN_UPMATS; MAT2_EQ; INT_OF_NUM_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[upmats] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; MAT2_EQ; INT_OF_NUM_EQ] THEN
       MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[o_DEF; RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM; MODULAR_SLASH_NUM;
              AUTOMORPHY_FACTOR_MAT2;
              FRACTIONAL_LINEAR_MAT2] THEN
  ASM_REWRITE_TAC[int_of_num_th; COMPLEX_POW_1] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_MUL_LID;
      COMPLEX_MUL_RID;
              COMPLEX_ADD_RID; COMPLEX_DIV_1; COMPLEX_INV_1] THEN
  REWRITE_TAC[COMPLEX_ADD_SYM]);;

let INT_NEG_RESIDUE_UNIQUE = prove
 (`!(a:int) p. ~(p = 0) ==> ?!n. n < p /\ (&p:int) divides (a + &n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`--a:int`; `&p:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN STRIP_TAC THEN
    EXISTS_TAC `num_of_int((--a) rem &p)` THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT] THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `--((--a) div &p):int` THEN
    ASM_INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `m:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[num_congruent] THEN
    ASM_MESON_TAC[INTEGER_RULE
     `!p a n m:int. p divides (a + n) /\ p divides (a + m) ==> (n == m) (mod
         p)`]]);;

let RESIDUE_SYSTEMS_VSUM_EQ = prove
 (`!(r:A ring) (P:A->bool) (c:A->bool) (d:A->bool) (h:A->real^N).
     ring_ideal r P /\ c SUBSET ring_carrier r /\ d SUBSET ring_carrier r /\
     (!x. x IN ring_carrier r ==> ?!b. b IN c /\ ring_sub r x b IN P) /\
     (!x. x IN ring_carrier r ==> ?!b. b IN d /\ ring_sub r x b IN P) /\
     (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\ ring_sub r x y IN P
            ==> h x = h y)
     ==> vsum c h = vsum d h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y z. x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
       /\
            ring_sub r x y IN P /\ ring_sub r y z IN P
            ==> ring_sub r x z IN (P:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub r x z = ring_add r (ring_sub r x y) (ring_sub r y
        (z:A))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[] THEN RING_TAC;
        ASM_MESON_TAC[IN_RING_IDEAL_ADD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier r /\ y IN ring_carrier r /\ ring_sub r x y IN P
          ==> ring_sub r y x IN (P:A->bool)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub r y x = ring_neg r (ring_sub r x (y:A))` SUBST1_TAC
        THENL
     [ASM_SIMP_TAC[] THEN RING_TAC; ASM_MESON_TAC[IN_RING_IDEAL_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r ==> ring_sub r x x IN P` ASSUME_TAC
      THENL
   [SIMP_TAC[RING_SUB_REFL] THEN ASM_MESON_TAC[IN_RING_IDEAL_0]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[EXISTS_UNIQUE_DEF]) THEN
  SUBGOAL_THEN `?fc. !x:A. x IN ring_carrier r ==> fc x IN c /\ ring_sub r x
      (fc x) IN P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
       ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?fd. !x:A. x IN ring_carrier r ==> fd x IN d /\ ring_sub r x
      (fd x) IN P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
       ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
  MAP_EVERY EXISTS_TAC [`fd:A->A`; `fc:A->A`] THEN
  CONJ_TAC THEN X_GEN_TAC `u:A` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
    [ASM SET_TAC[]; ALL_TAC]) THENL
   [SUBGOAL_THEN `(fc:A->A) u IN c /\ ring_sub r u (fc u) IN P`
       STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(fc:A->A) u IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(fd:A->A) ((fc:A->A) u) IN d /\ ring_sub r (fc u) (fd (fc
        u)) IN P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[];
    SUBGOAL_THEN `(fd:A->A) u IN d /\ ring_sub r u (fd u) IN P`
        STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(fd:A->A) u IN ring_carrier r` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(fc:A->A) ((fd:A->A) u) IN c /\ ring_sub r (fd u) (fc (fd
        u)) IN P`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ASM_SMT_TAC[]]]);;

let HECKE_RESIDUE_REPS_FINITE = prove
 (`!(k:A ring) (P:A->bool) (c:A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         /\
     c SUBSET ring_carrier(ring_of_integers k) /\
     (!x. x IN ring_carrier(ring_of_integers k)
          ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) x b IN P)
     ==> FINITE c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] RING_OF_INTEGERS_FINITE_QUOTIENT)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_coset (ring_of_integers k) (P:A->bool)`; `c:A->bool`]
    FINITE_IMAGE_INJ_EQ) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub (ring_of_integers k) b1 b2 IN (P:A->bool)`
        ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `b1:A`;
         `b2:A`]
        RING_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b1:A` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)
        THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(b1:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL] THEN
    UNDISCH_TAC `ring_ideal (ring_of_integers k) (P:A->bool)` THEN
    SIMP_TAC[ring_ideal];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `ring_carrier(quotient_ring (ring_of_integers k) (P:A->bool))`
      THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`] (CONJUNCT1
      QUOTIENT_RING)) THEN
  ASM_REWRITE_TAC[ring_homomorphism] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `IMAGE (ring_coset (ring_of_integers k) (P:A->bool))
                (ring_carrier(ring_of_integers k))` THEN
  ASM_SIMP_TAC[IMAGE_SUBSET] THEN SET_TAC[]);;

let LOCAL_HECKE_REPS_VSUM_SPLIT = prove
 (`!(k:A ring) (P:A->bool) W (t:A->(num->A->bool)#(num->A->bool)->bool)
    (c:A->bool)
        (h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
        ->bool))^2^2->real^N).
     prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         FINITE c /\
     ~(W = ring_1(fraction_ring(adic_completion_ring (ring_of_integers (k:A
         ring)) (P:A->bool)))) /\
     (!b b'. b IN c /\ b' IN c /\ t b = t b' ==> b = b')
     ==> vsum (IMAGE (\y:((num->A->bool)#(num->A->bool)->bool)^2^2.
         finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
         k) (P:A->bool) y))
                (ring_mat2 (ring_1(fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) (P:A->bool))))
                    (ring_0(fraction_ring(adic_completion_ring
                    (ring_of_integers (k:A ring)) (P:A->bool))))
                    (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))
                        (W:(num->A->bool)#(num->A->bool)->bool) INSERT
                 IMAGE (\b:A. ring_mat2 W
                     ((t:A->(num->A->bool)#(num->A->bool)->bool) b)
                     (ring_0(fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))))
                     (ring_1(fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))))) c)) h =
         h(finite_gl_embedding k (local_gl_embedding (ring_of_integers (k:A
             ring)) P
             (ring_mat2 (ring_1(fraction_ring(adic_completion_ring
                 (ring_of_integers (k:A ring)) (P:A->bool))))
                 (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                 (k:A ring)) (P:A->bool))))
                    (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))
                        (W:(num->A->bool)#(num->A->bool)->bool)))) +
         vsum c (\b. h(finite_gl_embedding k (local_gl_embedding
             (ring_of_integers (k:A ring)) P
                   (ring_mat2 W (t b)
                       (ring_0(fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))))
                       (ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) (P:A->bool))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((P:A->bool) = {ring_0(ring_of_integers (k:A ring))})`
      ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y1 y2:((num->A->bool)#(num->A->bool)->bool)^2^2.
      finite_gl_embedding k (local_gl_embedding (ring_of_integers (k:A ring))
          P y1) =
      finite_gl_embedding k (local_gl_embedding (ring_of_integers (k:A ring))
          P y2)
      ==> y1 = y2`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM
     `\G:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2.
        ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x
            P)
          (ring_matrix_map SND G)`) THEN
    ASM_SIMP_TAC[FINITE_GL_EMBEDDING_COMPONENTS;
        LOCAL_GL_EMBEDDING_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((ring_mat2 (ring_1(fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) (P:A->bool)))) (ring_0(fraction_ring(adic_completion_ring
       (ring_of_integers (k:A ring)) (P:A->bool))))
                    (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))
                        (W:(num->A->bool)#(num->A->bool)->bool)) IN IMAGE
                        (\b:A. ring_mat2 W
                        ((t:A->(num->A->bool)#(num->A->bool)->bool) b)
                        (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))
                        (ring_1(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))) c)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN X_GEN_TAC `b:A` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\m:((num->A->bool)#(num->A->bool)->bool)^2^2.
        m$1$1` o CONJUNCT1) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:((num->A->bool)#(num->A->bool)->bool)^2^2.
      finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers k)
      (P:A->bool) y)`;
      `h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->real^N`;
                 `(ring_mat2 (ring_1(fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))))
                     (ring_0(fraction_ring(adic_completion_ring
                     (ring_of_integers (k:A ring)) (P:A->bool))))
                    (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))
                        (W:(num->A->bool)#(num->A->bool)->bool)) INSERT IMAGE
                        (\b:A. ring_mat2 W
                        ((t:A->(num->A->bool)#(num->A->bool)->bool) b)
                        (ring_0(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))
                        (ring_1(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (P:A->bool))))) c`]
                        VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_IMAGE] THEN
  MP_TAC(ISPECL [`\b:A. ring_mat2 W
      ((t:A->(num->A->bool)#(num->A->bool)->bool) b)
      (ring_0(fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (P:A->bool)))) (ring_1(fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (P:A->bool))))`;
      `(h:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2->real^N) o (\y:((num->A->bool)#(num->A->bool)->bool)^2^2.
      finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers k)
      (P:A->bool) y))`; `c:A->bool`]
    VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`b1:A`; `b2:A`] THEN STRIP_TAC
       THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM
        `\m:((num->A->bool)#(num->A->bool)->bool)^2^2. m$1$2`) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

let QCOEFF_HECKEW_EIGEN_REL = prove
 (`!k N chi f lam p.
     ~(N = 0) /\ dirichlet_character N chi /\ 1 <= k /\ prime p /\
     modular_form_char k N chi f /\
     (!z. z IN upper_halfplane ==> heckew chi p k f z = lam * f z)
     ==> !m. qcoefficient (&1) f (p * m) +
             (if p divides m
              then chi p * Cx(&p) pow (k - 1) * qcoefficient (&1) f (m DIV p)
              else Cx(&0)) =
             lam * qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 f` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CHAR THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (heckew chi p k f) = \n. lam * qcoefficient (&1) f n`
  MP_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    UNDISCH_TAC `qexp1 f` THEN REWRITE_TAC[qexp1] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `chi:num->complex`; `p:num`; `k:num`;
                `f:complex->complex`] HECKEW_QCOEFF_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `m:num`) THEN
  SUBGOAL_THEN `(chi:num->complex) 1 = Cx(&1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]; ALL_TAC] THEN
  ASM_SIMP_TAC[HECKEWCOEFF_PRIME]);;

let RAT_FINITE_ADELE_COMPONENT_INJ = prove
 (`!(P:real->bool) (x:real) (y:real).
     prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0 rational_field}) /\
     x IN ring_carrier rational_field /\ y IN ring_carrier rational_field /\
     finite_adele_map (ring_of_integers rational_field,rational_field) I x P =
     finite_adele_map (ring_of_integers rational_field,rational_field) I y P
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`rational_field`;
    `fraction_ring(adic_completion_ring (ring_of_integers rational_field)
                     (P:real->bool))`;
    `(\a. a (P:real->bool)) o
     finite_adele_map (ring_of_integers rational_field,rational_field) I`]
   FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `finite_adele_ring (ring_of_integers rational_field)` THEN
      CONJ_TAC THENL
       [SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
                 RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
        MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_COMPONENT THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]];
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN
      MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                     `I:real->real`; `P:real->bool`]
        DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; RING_OF_INTEGERS]
          THEN
      SIMP_TAC[]];
    REWRITE_TAC[ring_monomorphism; o_THM] THEN BETA_TAC THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]);;

let FINITE_ADELE_SPLICE_SELF = prove
 (`!(r:A ring) (P:A->bool)
    (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
     a IN ring_carrier(finite_adele_ring r)
     ==> finite_adele_splice r P a (a P) = a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN STRIP_TAC THEN
  REWRITE_TAC[finite_adele_splice] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:A->bool` THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_CASES_TAC `q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let LOCAL_GL_EMBEDDING_DIAG_ONE_A = prove
 (`!(r:A ring) (P:A->bool) a.
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> local_gl_embedding r P
          (ring_mat2 (ring_1(fraction_ring(adic_completion_ring r P)))
                     (ring_0(fraction_ring(adic_completion_ring r P)))
                     (ring_0(fraction_ring(adic_completion_ring r P))) a) =
         ring_mat2 (ring_1(finite_adele_ring r)) (ring_0(finite_adele_ring r))
                   (ring_0(finite_adele_ring r))
                   (finite_adele_splice r P (ring_1(finite_adele_ring r)) a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADELICGL2_RING_HOMOMORPHISM_EVAL)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_0)
      THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_1)
      THEN
  REWRITE_TAC[CART_EQ; local_gl_embedding; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[FINITE_ADELE_SPLICE_SELF; RING_0; RING_1]);;

let RAT_HECKE_ALPHA_INV = prove
 (`!p. prime p
       ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
             (finite_adele_splice (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p:real})
               (ring_1(finite_adele_ring(ring_of_integers rational_field)))
               (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I
                 (@w. w IN ring_carrier(ring_of_integers rational_field) /\
                      ~(w = ring_0 rational_field) /\
                      dedekind_valuation (ring_of_integers rational_field,
                            rational_field) I
                        (ideal_generated (ring_of_integers rational_field)
                          {&p:real}) w = &1)
                 (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))) /\
           ring_mul (finite_adele_ring(ring_of_integers rational_field))
             (finite_adele_map (ring_of_integers
                 rational_field,rational_field) I
               (inv(&p:real)))
             (finite_adele_splice (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p:real})
               (ring_1(finite_adele_ring(ring_of_integers rational_field)))
               (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I
                 (@w. w IN ring_carrier(ring_of_integers rational_field) /\
                      ~(w = ring_0 rational_field) /\
                      dedekind_valuation (ring_of_integers rational_field,
                            rational_field) I
                        (ideal_generated (ring_of_integers rational_field)
                          {&p:real}) w = &1)
                 (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))) =
           ring_inv (finite_adele_ring(ring_of_integers rational_field))
             (ring_mul (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I
                 (&p:real))
               (ring_inv (finite_adele_ring(ring_of_integers rational_field))
                 (SND(ring_matrix_det (adele_ring rational_field)
                   (hecke_generator rational_field
                     (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field) P /\
    ~(P = {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool).
      ring_unit (adele_ring rational_field) x
      ==> ring_unit (finite_adele_ring(ring_of_integers rational_field))
                    (SND x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (SND(ring_matrix_det (adele_ring rational_field)
        (hecke_generator rational_field P)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `P:real->bool`] HECKE_GENERATOR) THEN
    SUBGOAL_THEN
     `ring_0 rational_field = ring_0(ring_of_integers rational_field)`
    SUBST1_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
        GENERAL_LINEAR_GROUP;
                    IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field /\
                ~((&p:real) = ring_0 rational_field)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM;
                REAL_OF_NUM_EQ] THEN
    ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (&p:real))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `&p:real`] RING_UNIT_ADELE_MAP) THEN
    ASM_SIMP_TAC[adele_map; adele_ring; RING_UNIT_PROD_RING;
                 NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FIELD_UNIT;
                 FIELD_RATIONAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I
      (inv(&p:real)) =
    ring_inv (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (&p:real))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                   `I:real->real`] RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN
    DISCH_THEN(MP_TAC o SPEC `&p:real` o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD; RATIONAL_FIELD_OPS;
        RATIONAL_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ring_matrix_det (adele_ring rational_field)
        (hecke_generator rational_field P)) =
    finite_adele_splice (ring_of_integers rational_field) P
      (ring_1(finite_adele_ring(ring_of_integers rational_field)))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (@w. w IN ring_carrier(ring_of_integers rational_field) /\
             ~(w = ring_0 rational_field) /\
             dedekind_valuation (ring_of_integers rational_field,
                            rational_field) I P w = &1) P)`
  SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`]
      HECKE_GENERATOR_DET_UNIFORMIZER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
      ASM_MESON_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[finite_adele_splice; SND] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:real->bool` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers rational_field) q /\
                   ~(q = {ring_0 rational_field})` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q:real->bool = P` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `q:real->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_unit (finite_adele_ring(ring_of_integers rational_field)) x
        ==> x IN ring_carrier(finite_adele_ring(ring_of_integers
            rational_field))`
  ASSUME_TAC THENL [MESON_TAC[ring_unit]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_INV_INV]);;

let RAT_HECKE_GENERATOR_DET_SPLICE = prove
 (`!p. prime p
       ==> SND(ring_matrix_det (adele_ring rational_field)
                (hecke_generator rational_field (ideal_generated
                    (ring_of_integers rational_field) {&p:real}))) =
           finite_adele_splice (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p:real})
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
             (finite_adele_map (ring_of_integers
                 rational_field,rational_field) I
               (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field) P /\ ~(P =
       {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`rational_field`; `P:real->bool`]
      HECKE_GENERATOR_DET_UNIFORMIZER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
      ASM_MESON_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[finite_adele_splice; SND] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:real->bool` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers rational_field) q /\
                   ~(q = {ring_0 rational_field})` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q:real->bool = P` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `q:real->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    REWRITE_TAC[] THEN MESON_TAC[]);;

let RAT_HECKE_DIAG_REP_CENTRAL = prove
 (`!p (g:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool))^2^2).
     prime p /\ g IN group_carrier(general_linear_group(adele_ring
         rational_field))
     ==> finite_gl_embedding rational_field
          (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
              rational_field)) (finite_adele_splice (ring_of_integers
              rational_field) (ideal_generated (ring_of_integers
              rational_field) {&p:real})
              (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
                (ring_0(finite_adele_ring(ring_of_integers rational_field)))
                (ring_1(finite_adele_ring(ring_of_integers rational_field))))
                IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
         ring_matrix_mul (adele_ring rational_field) g
          (finite_gl_embedding rational_field
          (local_gl_embedding (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&p:real})
            (ring_mat2 (ring_1(fraction_ring(adic_completion_ring
                (ring_of_integers rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
                       (ring_0(fraction_ring(adic_completion_ring
                       (ring_of_integers rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
              (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                  rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
              (finite_adele_map (ring_of_integers
                  rational_field,rational_field) I
                (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))) =
         ring_matrix_mul (adele_ring rational_field)
          (ring_matrix_scalar (adele_ring rational_field)
            (ring_matrix_det (adele_ring rational_field)
              (hecke_generator rational_field (ideal_generated
                  (ring_of_integers rational_field) {&p:real}))))
          (ring_matrix_mul (adele_ring rational_field) g
            (finite_gl_embedding rational_field
          (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
              rational_field)) (finite_adele_splice (ring_of_integers
              rational_field) (ideal_generated (ring_of_integers
              rational_field) {&p:real})
              (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
                (ring_0(finite_adele_ring(ring_of_integers rational_field)))
                (ring_1(finite_adele_ring(ring_of_integers
                rational_field))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_HECKE_ALPHA_INV) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_HECKE_GENERATOR_DET_SPLICE) THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers rational_field) P /\ ~(P =
      {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_DIAG_ONE_A] THEN
  ABBREV_TAC `S = finite_adele_splice (ring_of_integers rational_field) P
      (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)` THEN
  SUBGOAL_THEN
   `S IN ring_carrier(finite_adele_ring(ring_of_integers rational_field)) /\
       ring_inv (finite_adele_ring(ring_of_integers rational_field)) S IN
       ring_carrier(finite_adele_ring(ring_of_integers rational_field)) /\
    ring_unit (finite_adele_ring(ring_of_integers rational_field)) (ring_inv
        (finite_adele_ring(ring_of_integers rational_field)) S)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; RING_INV; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det (adele_ring rational_field) (hecke_generator
       rational_field P) =
    (ring_1(infinite_adele_ring rational_field),S)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `P:real->bool`]
      HECKE_GENERATOR_DET_UNIFORMIZER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
      ASM_SMT_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      UNDISCH_TAC `SND(ring_matrix_det (adele_ring rational_field)
                     (hecke_generator rational_field P)) = S` THEN
      REWRITE_TAC[th]) THEN
    REWRITE_TAC[PAIR_EQ; SND] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ring_1(infinite_adele_ring rational_field),S) IN
      ring_carrier(adele_ring rational_field)` ASSUME_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_1] THEN
       ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers rational_field))
      (ring_mat2 S (ring_0(finite_adele_ring(ring_of_integers
          rational_field))) (ring_0(finite_adele_ring(ring_of_integers
          rational_field)))
          S:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) /\
    ring_matrix (finite_adele_ring(ring_of_integers rational_field))
      (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
          rational_field)) S) (ring_0(finite_adele_ring(ring_of_integers
          rational_field))) (ring_0(finite_adele_ring(ring_of_integers
          rational_field)))
         (ring_1(finite_adele_ring(ring_of_integers
             rational_field))):((real->bool)->(num->real->bool)#(num->real->
             bool)->bool)^2^2) /\
    ring_matrix (finite_adele_ring(ring_of_integers rational_field))
      (ring_mat2 (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (ring_0(finite_adele_ring(ring_of_integers rational_field)))
          (ring_0(finite_adele_ring(ring_of_integers rational_field)))
          S:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2) /\
    ring_matrix (adele_ring rational_field)
        (g:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
        real->bool)->bool))^2^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
    UNDISCH_TAC
        `(g:(((real->complex)->complex)#((real->bool)->(num->real->bool)
        #(num->real->bool)->bool))^2^2) IN
        group_carrier(general_linear_group(adele_ring rational_field))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `rational_field` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO; RING_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_RING_MATRIX; RING_MATRIX_MUL_ASSOC;
      RING_MATRIX_SCALAR;
               RING_MATRIX_SCALAR_CENTRAL] THEN
  ASM_SIMP_TAC[ADELICGL2_FGE_RING_MATRIX; GSYM RING_MATRIX_MUL_ASSOC;
               RING_MATRIX_SCALAR] THEN
  SUBGOAL_THEN
   `ring_matrix_scalar (adele_ring rational_field) (ring_1(infinite_adele_ring
       rational_field),S) =
    finite_gl_embedding rational_field
     (ring_mat2 S (ring_0(finite_adele_ring(ring_of_integers rational_field)))
         (ring_0(finite_adele_ring(ring_of_integers rational_field)))
         S:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; finite_gl_embedding;
             RING_MATRIX_SCALAR_COMPONENT; RING_MAT2_COMPONENT; ARITH] THEN
    REWRITE_TAC[adele_ring; PROD_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM ADELICGL2_FGE_MUL] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_INV; RING_MUL_RZERO;
               RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID; RING_ADD_RZERO;
               RING_ADD_LZERO; RING_MUL_RINV]);;

let ARCH_FIN_TRANSFER = prove
 (`!(k:A ring) (w:A->real)
    (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2
       ->complex) U (c:A^2^2) (C:complex^2^2) (Z:complex^2^2)
    (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
        bool))^2^2).
     number_field k /\ w IN real_infinite_places k /\
     complex_embeddings k HAS_SIZE 1 /\
     c IN group_carrier(general_linear_group k) /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> real(C$i$j) /\ infinite_place_embedding k w (c$i$j) = C$i$j)
                /\
     (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> real(Z$i$j)) /\
     ~(ring_matrix_det complex_ring C = Cx(&0)) /\
     ~(ring_matrix_det complex_ring Z = Cx(&0)) /\
     x IN group_carrier(general_linear_group(adele_ring k)) /\
     (!q g. q IN group_carrier(general_linear_group k:(A^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> f(ring_matrix_mul (adele_ring k)
                   (ring_matrix_map (adele_map k) q) g) = f g) /\
     (!g y. g IN group_carrier(general_linear_group(adele_ring k)) /\ y IN U
            ==> f(ring_matrix_mul (adele_ring k) g y) = f g) /\
     ring_matrix_mul (adele_ring k)
       ((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     finite_adele_map (ring_of_integers k,k) I (c$i$j))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) x IN U
     ==> f(ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w Z) x) =
         f(arch_gl_incl_at k w (ring_matrix_mul complex_ring C Z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix (k:A ring) (c:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group k)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:A. t IN ring_carrier k
          ==> finite_adele_map (ring_of_integers k,k) I t IN
              ring_carrier(finite_adele_ring(ring_of_integers k))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                    FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `t:A` o CONJUNCT1 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `c:A^2^2`; `C:complex^2^2`]
    ADELE_MAP_ARCH_FIN_SPLIT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`;
    `ring_matrix_map (finite_adele_map (ring_of_integers k,k) I) (c:A^2^2)`;
    `Z:complex^2^2`] FIN_ARCH_COMMUTE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN SIMP_TAC[ring_matrix_map; LAMBDA_BETA; DIMINDEX_2]
       THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_matrix (k:A ring) (c:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `e = (lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                      else ring_0 (infinite_adele_ring k)),
                     finite_adele_map (ring_of_integers k,k) I
                         ((c:A^2^2)$i$j))
        :(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  SUBGOAL_THEN
   `((lambda i j. (if i = j then ring_1 (infinite_adele_ring k)
                   else ring_0 (infinite_adele_ring k)),
                  (ring_matrix_map (finite_adele_map (ring_of_integers k,k) I)
                     (c:A^2^2))$i$j)
     :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) = e`
  SUBST1_TAC THENL
   [EXPAND_TAC "e" THEN SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring k)
      (e:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
    REPEAT STRIP_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `ring_matrix (k:A ring) (c:A^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `arch_gl_incl_at k w (C:complex^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring))) /\
    arch_gl_incl_at k w (Z:complex^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_GL THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring)) (arch_gl_incl_at k w (C:complex^2^2))
       /\
    ring_matrix (adele_ring (k:A ring)) (arch_gl_incl_at k w (Z:complex^2^2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ARCH_GL_INCL_REAL_MATRIX THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->real`; `C:complex^2^2`; `Z:complex^2^2`]
    ARCH_GL_INCL_REAL_MUL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!a b:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2.
      a IN group_carrier(general_linear_group(adele_ring (k:A ring))) /\
      b IN group_carrier(general_linear_group(adele_ring k))
      ==> ring_matrix (adele_ring k) a /\
          ring_matrix_mul (adele_ring k) a b IN
          group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(a:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
          group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ASM_MESON_TAC[GENERAL_LINEAR_GROUP; GROUP_MUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix (adele_ring (k:A ring))
      (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
      bool))^2^2)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2->complex)
      (ring_matrix_mul (adele_ring k)
        (ring_matrix_mul (adele_ring (k:A ring))
          (arch_gl_incl_at k w (C:complex^2^2)) (arch_gl_incl_at k w
              (Z:complex^2^2)))
        (ring_matrix_mul (adele_ring k)
            (e:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2)
            (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
            bool)->bool))^2^2))) =
    f(ring_matrix_mul (adele_ring (k:A ring))
          (arch_gl_incl_at k w (C:complex^2^2)) (arch_gl_incl_at k w
              (Z:complex^2^2)))`
  (SUBST1_TAC o SYM) THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k)
      (ring_matrix_mul (adele_ring (k:A ring))
        (arch_gl_incl_at k w (C:complex^2^2)) (arch_gl_incl_at k w
            (Z:complex^2^2)))
      (ring_matrix_mul (adele_ring k)
          (e:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)
          (x:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
          bool)->bool))^2^2)) =
    ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (c:A^2^2))
      (ring_matrix_mul (adele_ring k) (arch_gl_incl_at k w Z) x)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC;
       RING_MATRIX_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let RAT_FINITE_LEVEL_ONE_UPPER_UNIT = prove
 (`!(n:real->bool) (a:(real->bool)->(num->real->bool)#(num->real->bool)->bool)
     b.
  ring_ideal (ring_of_integers rational_field) n /\
  ring_unit (finite_adele_ring(ring_of_integers rational_field)) a /\
  a IN integral_finite_adeles(ring_of_integers rational_field) /\
  ring_inv (finite_adele_ring(ring_of_integers rational_field)) a IN
    integral_finite_adeles(ring_of_integers rational_field) /\
  b IN integral_finite_adeles(ring_of_integers rational_field)
  ==> ring_mat2 a b (ring_0(finite_adele_ring(ring_of_integers
      rational_field)))
        (ring_1(finite_adele_ring(ring_of_integers rational_field))) IN
      finite_level_one (ring_of_integers rational_field) n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[finite_level_one; IN_ELIM_THM; finite_level_one_matrix;
              finite_level_zero_matrix] THEN
  MP_TAC(ISPEC `ring_of_integers rational_field`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_0(finite_adele_ring(ring_of_integers rational_field)) IN
                finite_adele_ideal_ball (ring_of_integers rational_field) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
       `I:real->real`;
                   `n:real->bool`; `ring_0(ring_of_integers rational_field)`]
      FINITE_ADELE_MAP_IN_IDEAL_BALL) THEN
    ASM_SIMP_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; IN_RING_IDEAL_0; I_THM]
        THEN
    MATCH_MP_TAC(MESON[] `!(x:A) y s. x = y ==> x IN s ==> y IN s`) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP;
        RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN `a IN ring_carrier(finite_adele_ring(ring_of_integers
      rational_field)) /\
                b IN ring_carrier(finite_adele_ring(ring_of_integers
                    rational_field))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_0; RING_1; RING_MAT2_COMPONENT;
      FORALL_2;
               RING_MUL_RID; RING_MUL_RZERO; RING_SUB_RZERO; RING_NEG_0;
                   RING_MUL_LINV;
               RING_INV; RING_SUB_REFL; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 <=>
                          (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
  ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_MUL; IN_SUBRING_NEG]);;

let RAT_HECKE_DIAG_REP_ADELIC = prove
 (`!p (N:real->bool).
     prime p /\ ring_ideal (ring_of_integers rational_field) N
     ==> ring_matrix_mul (adele_ring rational_field)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring
              rational_field)
                         else ring_0 (infinite_adele_ring rational_field)),
                        finite_adele_map (ring_of_integers
                            rational_field,rational_field) I
                         ((ring_mat2 (&p) (&0) (&0) (&1):real^2^2)$i$j))
           :(((real->complex)->complex)#((real->bool)->(num->real->bool)
               #(num->real->bool)->bool))^2^2)
          (finite_gl_embedding rational_field
            (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
                rational_field))
         (finite_adele_splice (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p:real})
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))))
         IN adelic_level_one rational_field N INTER
            {g | g IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
                 ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
                 ring_mat2 (ring_1(infinite_adele_ring rational_field))
                     (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_HECKE_ALPHA_INV) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
  MP_TAC(SPEC `p:num` lemma_yv) THEN
  ASM_SIMP_TAC[RAT_HECKE_GENERATOR_DET_SPLICE] THEN STRIP_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers rational_field) P /\ ~(P =
      {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `e = ring_mul (finite_adele_ring(ring_of_integers
      rational_field)) (finite_adele_map (ring_of_integers
      rational_field,rational_field) I (&p:real))
     (ring_inv (finite_adele_ring(ring_of_integers rational_field))
         (finite_adele_splice (ring_of_integers rational_field) P
         (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)))` THEN
  SUBGOAL_THEN
   `e IN integral_finite_adeles(ring_of_integers rational_field) /\
    ring_inv (finite_adele_ring(ring_of_integers rational_field)) e IN
        integral_finite_adeles(ring_of_integers rational_field)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ADELE_VALUATION_ZERO_INTEGRAL THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. ring_unit (finite_adele_ring(ring_of_integers
      rational_field)) x ==> x IN
      ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL [MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier rational_field ==> finite_adele_map
       (ring_of_integers rational_field,rational_field) I x IN
       ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:real) IN ring_carrier rational_field` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM; RATIONAL_NUM]; ALL_TAC]
       THEN
  SUBGOAL_THEN `finite_adele_map (ring_of_integers
      rational_field,rational_field) I (&0) =
      ring_0(finite_adele_ring(ring_of_integers rational_field)) /\
      finite_adele_map (ring_of_integers rational_field,rational_field) I (&1)
      = ring_1(finite_adele_ring(ring_of_integers rational_field))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                            GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (finite_adele_ring(ring_of_integers rational_field))
       (finite_adele_splice (ring_of_integers rational_field) P
       (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)) IN ring_carrier(finite_adele_ring(ring_of_integers
                  rational_field))`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers rational_field))
       (ring_mat2 (finite_adele_map (ring_of_integers
       rational_field,rational_field) I (&p:real))
       (ring_0(finite_adele_ring(ring_of_integers rational_field)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))) /\
    ring_matrix (finite_adele_ring(ring_of_integers rational_field))
        (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
        rational_field))
         (finite_adele_splice (ring_of_integers rational_field) P
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (finite_adele_ring(ring_of_integers rational_field))
       (ring_mat2 (finite_adele_map (ring_of_integers
       rational_field,rational_field) I (&p:real))
       (ring_0(finite_adele_ring(ring_of_integers rational_field)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field))))
            (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
            rational_field))
         (finite_adele_splice (ring_of_integers rational_field) P
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))) IN
            finite_level_one (ring_of_integers rational_field) N`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID; RING_ADD_RZERO;
                 RING_ADD_LZERO; RING_MUL] THEN
    MATCH_MP_TAC RAT_FINITE_LEVEL_ONE_UPPER_UNIT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `ring_of_integers rational_field`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                         else ring_0 (infinite_adele_ring rational_field)),
                        finite_adele_map (ring_of_integers
                            rational_field,rational_field) I
                         ((ring_mat2 (&p) (&0) (&0) (&1):real^2^2)$i$j))
           :(((real->complex)->complex)#((real->bool)->(num->real->bool)
               #(num->real->bool)->bool))^2^2) =
    finite_gl_embedding rational_field (ring_mat2 (finite_adele_map
        (ring_of_integers rational_field,rational_field) I (&p:real))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA;
       finite_gl_embedding;
                 RING_MAT2_COMPONENT; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `ring_mat2 (finite_adele_map
      (ring_of_integers rational_field,rational_field) I (&p:real))
      (ring_0(finite_adele_ring(ring_of_integers rational_field)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))`;
            `ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
            rational_field))
         (finite_adele_splice (ring_of_integers rational_field) P
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))`]
            ADELICGL2_FGE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `finite_level_one (ring_of_integers rational_field) N SUBSET
    group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        rational_field)))`
  ASSUME_TAC THENL [SIMP_TAC[finite_level_one; SUBSET; IN_ELIM_THM]; ALL_TAC]
      THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN
  CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `rational_field` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN ASM_REWRITE_TAC[];
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; finite_gl_embedding;
             RING_MAT2_COMPONENT; FST; ARITH]]);;

let RAT_HECKE_DIAG_TERM = prove
 (`!(f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool))^2^2->complex) (N:real->bool) p (z:complex)
     (w:real->real).
     prime p /\ ring_ideal (ring_of_integers rational_field) N /\
     &0 < Im z /\ w IN real_infinite_places rational_field /\
     (!q g. q IN group_carrier(general_linear_group
         rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring
                rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!g y. g IN group_carrier(general_linear_group(adele_ring
         rational_field)) /\ y IN (adelic_level_one rational_field N INTER
            {g | g IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
                 ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
                 ring_mat2 (ring_1(infinite_adele_ring rational_field))
                     (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))})
            ==> f(ring_matrix_mul (adele_ring rational_field) g y) = f g)
     ==> f(ring_matrix_mul (adele_ring rational_field)
            (arch_gl_incl_at rational_field w ((lambda i j.
                Cx(iwasawa_section_gl z$i$j)):complex^2^2))
            (finite_gl_embedding rational_field
            (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
                rational_field))
         (finite_adele_splice (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p:real})
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))))) =
         f(arch_gl_incl_at rational_field w ((lambda i j.
             Cx(iwasawa_section_gl (Cx(&p) * z)$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `complex_embeddings rational_field HAS_SIZE 1` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&p = &0:real)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]
       THEN
  SUBGOAL_THEN `!x. rational x ==> infinite_place_embedding rational_field w x
      = Cx x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_COMPLEX_EMBEDDING_CX THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]; ALL_TAC]
        THEN
  SUBGOAL_THEN `finite_gl_embedding rational_field
            (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
                rational_field))
         (finite_adele_splice (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p:real})
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))) IN
            group_carrier(general_linear_group(adele_ring rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`;
      `group_id(general_linear_group(adele_ring
          rational_field)):(((real->complex)->complex)#((real->bool)->(num->
          real->bool)#(num->real->bool)->bool))^2^2`]
      RAT_HECKE_DIAG_REP_CENTRAL) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `w:real->real`;
      `f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool))^2^2->complex`;
    `adelic_level_one rational_field N INTER
            {g | g IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
                 ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
                 ring_mat2 (ring_1(infinite_adele_ring rational_field))
                     (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))}`;
    `ring_mat2 (&p) (&0) (&0) (&1):real^2^2`;
    `ring_mat2 (Cx(&p)) (Cx(&0)) (Cx(&0)) (Cx(&1))`;
    `(lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2`]
   ARCH_FIN_TRANSFER) THEN
  DISCH_THEN(MP_TAC o SPEC `finite_gl_embedding rational_field
            (ring_mat2 (ring_inv (finite_adele_ring(ring_of_integers
                rational_field))
         (finite_adele_splice (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p:real})
             (ring_1(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field))))`)
            THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
       RAT_HECKE_DIAG_REP_ADELIC] THEN
    REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 <=>
                            (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[ring_sub; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_MUL_RID; REAL_MUL_RZERO;
          REAL_MUL_LZERO; REAL_SUB_RZERO;
                   REAL_NEG_0; REAL_ADD_RID; REAL_INV_EQ_0];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED];
      REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX];
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID;
          COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_NEG_0; COMPLEX_ADD_RID; CX_INJ;
                  REAL_INV_EQ_0] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID;
          COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_NEG_0; COMPLEX_ADD_RID; CX_INJ]
                      THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[RING_MAT2_EQ; RE_MUL_CX; IM_MUL_CX; RE_CX; IM_CX;
                GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `~(&p = &0:real)` THEN CONV_TAC REAL_FIELD]);;

let RAT_HECKE_GENERATOR_LOCAL_ENTRY = prove
 (`!(P:real->bool) (W:(num->real->bool)#(num->real->bool)->bool).
     prime_ideal (ring_of_integers rational_field) P /\
     ~(P = {ring_0 rational_field}) /\
     finite_gl_embedding rational_field
       (local_gl_embedding (ring_of_integers rational_field) P
         (ring_mat2 W
           (ring_0(fraction_ring(adic_completion_ring
                    (ring_of_integers rational_field) P)))
           (ring_0(fraction_ring(adic_completion_ring
                    (ring_of_integers rational_field) P)))
           (ring_1(fraction_ring(adic_completion_ring
                    (ring_of_integers rational_field) P))))) =
     hecke_generator rational_field P
     ==> W = finite_adele_map (ring_of_integers rational_field,rational_field)
         I
               (@w. w IN ring_carrier(ring_of_integers rational_field) /\
                    ~(w = ring_0 rational_field) /\
                    dedekind_valuation (ring_of_integers rational_field,
                            rational_field) I P w = &1) P`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
   `\g:(((real->complex)->complex)#((real->bool)->(num->real->bool)#
        (num->real->bool)->bool))^2^2.
      (ring_matrix_map
          (\x:(real->bool)->(num->real->bool)#(num->real->bool)->bool.
                          x (P:real->bool))
        (ring_matrix_map SND g))$1$1`) THEN
  REWRITE_TAC[hecke_generator; FINITE_GL_EMBEDDING_COMPONENTS] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS;
      RING_MAT2_COMPONENT]);;

let LOCAL_GL_EMBEDDING_UPPER = prove
 (`!(r:A ring) (P:A->bool) a b.
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> local_gl_embedding r P
          (ring_mat2 a b (ring_0(fraction_ring(adic_completion_ring r P)))
                         (ring_1(fraction_ring(adic_completion_ring r P)))) =
         ring_mat2 (finite_adele_splice r P (ring_1(finite_adele_ring r)) a)
                   (finite_adele_splice r P (ring_0(finite_adele_ring r)) b)
                   (ring_0(finite_adele_ring r)) (ring_1(finite_adele_ring
                       r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] ADELICGL2_RING_HOMOMORPHISM_EVAL)
      THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_0)
      THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o BETA_RULE o MATCH_MP RING_HOMOMORPHISM_1)
      THEN
  REWRITE_TAC[CART_EQ; local_gl_embedding; DIMINDEX_2; FORALL_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; RING_MAT2_COMPONENT] THEN
  SIMP_TAC[FINITE_ADELE_SPLICE_SELF; RING_0; RING_1]);;

let FINITE_ADELE_EQ_COMPONENTS = prove
 (`!(r:A ring) (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) y.
     x IN ring_carrier(finite_adele_ring r) /\
     y IN ring_carrier(finite_adele_ring r) /\
     (!q. prime_ideal r q /\ ~(q = {ring_0 r}) ==> x q = y q)
     ==> x = y`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP ADELICGL2_FINITE_ADELE_CARTESIAN))
      THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM; EXTENSIONAL] THEN
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `q:A->bool` THEN
  ASM_CASES_TAC `prime_ideal r (q:A->bool) /\ ~(q = {ring_0 r})` THEN
  ASM_MESON_TAC[]);;

let RAT_HECKE_BETA_INTEGRAL = prove
 (`!p b. prime p /\ b IN ring_carrier(ring_of_integers rational_field)
     ==> ring_add (finite_adele_ring(ring_of_integers rational_field))
           (ring_mul (finite_adele_ring(ring_of_integers rational_field))
             (finite_adele_map (ring_of_integers
                 rational_field,rational_field) I
               (inv(&p:real)))
             (finite_adele_splice (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p:real})
               (ring_0(finite_adele_ring(ring_of_integers rational_field)))
               (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I
                 b (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))))
           (finite_adele_map (ring_of_integers rational_field,rational_field)
               I
             (--(b / &p)))
         IN integral_finite_adeles(ring_of_integers rational_field)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (inv(&p:real)))
      (finite_adele_splice (ring_of_integers rational_field)
        (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_1(finite_adele_ring(ring_of_integers rational_field)))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
               ~(w = ring_0 rational_field) /\
               dedekind_valuation (ring_of_integers rational_field,
                            rational_field) I
                 (ideal_generated (ring_of_integers rational_field)
                   {&p:real}) w = &1)
          (ideal_generated (ring_of_integers rational_field) {&p:real}))) IN
    integral_finite_adeles(ring_of_integers rational_field)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_HECKE_ALPHA_INV] THEN
    MP_TAC(SPEC `p:num` lemma_yv) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `ring_of_integers rational_field`
      FINITE_ADELE_VALUATION_ZERO_INTEGRAL) THEN
    REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field) P /\
    ~(P = {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `ring_of_integers rational_field`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(rational_field,
                      finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I)`
  ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
                  RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(&p:real) IN ring_carrier rational_field /\
    b IN ring_carrier rational_field /\
    --(b / &p) IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `b IN ring_carrier rational_field` MP_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I
      (--(b / &p)) =
    ring_neg (finite_adele_ring(ring_of_integers rational_field))
      (ring_mul (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
            b)
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (inv(&p:real))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `--(b / &p) = ring_neg rational_field
                    (ring_mul rational_field b (inv(&p:real)))`
    SUBST1_TAC THENL [REWRITE_TAC[RATIONAL_FIELD_CLAUSES; real_div]; ALL_TAC]
        THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th; RING_MUL]);
    ALL_TAC] THEN
  ABBREV_TAC
   `alpha = ring_mul (finite_adele_ring(ring_of_integers rational_field))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (inv(&p:real)))
      (finite_adele_splice (ring_of_integers rational_field) P
        (ring_1(finite_adele_ring(ring_of_integers rational_field)))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
               ~(w = ring_0 rational_field) /\
               dedekind_valuation (ring_of_integers rational_field,
                            rational_field) I P w = &1) P))` THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier rational_field
        ==> finite_adele_map (ring_of_integers rational_field,rational_field)
            I x
            IN ring_carrier(finite_adele_ring(ring_of_integers
                rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers rational_field) q /\
        ~(q = {ring_0(ring_of_integers rational_field)})
        ==> !x. x IN ring_carrier(finite_adele_ring(ring_of_integers
                            rational_field))
                ==> x q IN ring_carrier(fraction_ring(adic_completion_ring
                            (ring_of_integers rational_field) q))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `q:real->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `alpha IN ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (finite_adele_ring(ring_of_integers rational_field))
      (ring_mul (finite_adele_ring(ring_of_integers rational_field))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (inv(&p:real)))
        (finite_adele_splice (ring_of_integers rational_field) P
          (ring_0(finite_adele_ring(ring_of_integers rational_field)))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            b P)))
      (ring_neg (finite_adele_ring(ring_of_integers rational_field))
        (ring_mul (finite_adele_ring(ring_of_integers rational_field))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
              b)
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
            (inv(&p:real))))) =
    finite_adele_splice (ring_of_integers rational_field) P
      (ring_neg (finite_adele_ring(ring_of_integers rational_field))
        (ring_mul (finite_adele_ring(ring_of_integers rational_field))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
              b)
          alpha))
      (ring_0(fraction_ring(adic_completion_ring
                (ring_of_integers rational_field) P)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPEC `ring_of_integers rational_field`
                    FINITE_ADELE_EQ_COMPONENTS) THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers rational_field,rational_field) I b P
         IN
      ring_carrier(fraction_ring(adic_completion_ring
                     (ring_of_integers rational_field) P))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
          ASM_REWRITE_TAC[RING_0]];
        MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[]];
      MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN REWRITE_TAC[RING_0]
          THEN
      MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `q:real->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers rational_field,rational_field) I
        (inv(&p:real)) q IN
      ring_carrier(fraction_ring(adic_completion_ring
                     (ring_of_integers rational_field) q)) /\
      finite_adele_map (ring_of_integers rational_field,rational_field) I b q
          IN
      ring_carrier(fraction_ring(adic_completion_ring
                     (ring_of_integers rational_field) q))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "alpha" THEN
    REWRITE_TAC[FINITE_ADELE_RING; finite_adele_splice; RESTRICTION;
                IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q:real->bool = P` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_MUL_SYM; RING_ADD_RNEG; RING_MUL];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_MUL_RID; RING_NEG;
                   RING_MUL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`; `b:real`] FINITE_ADELE_MAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS; IMAGE_I] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
     `ring_neg (finite_adele_ring(ring_of_integers rational_field))
        (ring_mul (finite_adele_ring(ring_of_integers rational_field))
          (finite_adele_map (ring_of_integers rational_field,rational_field) I
              b)
          alpha)`;
     `ring_0(fraction_ring(adic_completion_ring
               (ring_of_integers rational_field) P))`]
    ADELICGL2_SPLICE_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`;
     `ring_0(finite_adele_ring(ring_of_integers rational_field))`;
     `ring_0(fraction_ring(adic_completion_ring
               (ring_of_integers rational_field) P))`]
    ADELICGL2_SPLICE_INTEGRAL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[subring_of]; DISCH_THEN(SUBST1_TAC o SYM)]
      THEN
  SUBGOAL_THEN
   `finite_adele_splice (ring_of_integers rational_field) P
      (ring_0(finite_adele_ring(ring_of_integers rational_field)))
      (ring_0(fraction_ring(adic_completion_ring
                (ring_of_integers rational_field) P))) =
    ring_0(finite_adele_ring(ring_of_integers rational_field))`
  SUBST1_TAC THENL
   [REWRITE_TAC[finite_adele_splice; FINITE_ADELE_RING] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `q:real->bool` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[subring_of]]);;

let RAT_HECKE_UPPER_REP_LEVEL_ONE = prove
 (`!p (N:real->bool) b.
     prime p /\ ring_ideal (ring_of_integers rational_field) N /\
     b IN ring_carrier(ring_of_integers rational_field)
     ==> ring_matrix_mul (finite_adele_ring(ring_of_integers rational_field))
           (ring_mat2 (finite_adele_map (ring_of_integers
               rational_field,rational_field) I (inv(&p:real)))
                      (finite_adele_map (ring_of_integers
                          rational_field,rational_field) I (--(b / &p)))
                      (ring_0(finite_adele_ring(ring_of_integers
                          rational_field)))
                          (ring_1(finite_adele_ring(ring_of_integers
                          rational_field))))
           (local_gl_embedding (ring_of_integers rational_field)
               (ideal_generated (ring_of_integers rational_field) {&p:real})
             (ring_mat2
               (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I
                 (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1)
                 (ideal_generated (ring_of_integers rational_field)
                     {&p:real}))
               (finite_adele_map (ring_of_integers
                   rational_field,rational_field) I b (ideal_generated
                   (ring_of_integers rational_field) {&p:real}))
               (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                   rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
               (ring_1(fraction_ring(adic_completion_ring (ring_of_integers
                   rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))))
         IN finite_level_one (ring_of_integers rational_field) N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_HECKE_ALPHA_INV) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `b:real`] RAT_HECKE_BETA_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` lemma_yv) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  ABBREV_TAC `e = ring_mul (finite_adele_ring(ring_of_integers
      rational_field)) (finite_adele_map (ring_of_integers
      rational_field,rational_field) I (&p:real))
     (ring_inv (finite_adele_ring(ring_of_integers rational_field))
         (SND(ring_matrix_det (adele_ring rational_field)
        (hecke_generator rational_field P))))` THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field) P /\ ~(P =
       {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `e IN integral_finite_adeles(ring_of_integers rational_field) /\
    ring_inv (finite_adele_ring(ring_of_integers rational_field)) e IN
        integral_finite_adeles(ring_of_integers rational_field)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_ADELE_VALUATION_ZERO_INTEGRAL THEN
    ASM_REWRITE_TAC[RATIONAL_INTEGERS_DEDEKIND_FRACTIONS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. ring_unit (finite_adele_ring(ring_of_integers rational_field)) x ==> x
       IN ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL [MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier rational_field
        ==> finite_adele_map (ring_of_integers rational_field,rational_field)
            I x IN ring_carrier(finite_adele_ring(ring_of_integers
            rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(&p:real) IN ring_carrier rational_field /\
    b IN ring_carrier rational_field /\
    --(b / &p) IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `b IN ring_carrier rational_field` MP_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I
       (inv(&p:real)) IN ring_carrier(finite_adele_ring(ring_of_integers
       rational_field)) /\
    finite_adele_map (ring_of_integers rational_field,rational_field) I (--(b
        / &p)) IN ring_carrier(finite_adele_ring(ring_of_integers
        rational_field)) /\
    finite_adele_map (ring_of_integers rational_field,rational_field) I b IN
        ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I b P IN
       ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
       rational_field)
                   P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `finite_adele_map (ring_of_integers
        rational_field,rational_field) I b` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_UPPER] THEN
  SUBGOAL_THEN
   `finite_adele_splice (ring_of_integers rational_field) P
       (ring_1(finite_adele_ring(ring_of_integers rational_field)))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P) IN ring_carrier(finite_adele_ring(ring_of_integers
                  rational_field)) /\
    finite_adele_splice (ring_of_integers rational_field) P
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I b
          P) IN ring_carrier(finite_adele_ring(ring_of_integers
          rational_field))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
      ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_RZERO;
               RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID; RING_ADD_RZERO;
               RING_ADD_LZERO; RING_MUL] THEN
  MATCH_MP_TAC RAT_FINITE_LEVEL_ONE_UPPER_UNIT THEN
  SUBGOAL_THEN `ring_inv (finite_adele_ring(ring_of_integers rational_field))
      e IN ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
      ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_UNIT_INV; RING_INV_INV]);;

let RAT_HECKE_UPPER_REP_ADELIC = prove
 (`!p (N:real->bool) b.
     prime p /\ ring_ideal (ring_of_integers rational_field) N /\
     b IN ring_carrier(ring_of_integers rational_field)
     ==> ring_matrix_mul (adele_ring rational_field)
          ((lambda i j. (if i = j then ring_1 (infinite_adele_ring
              rational_field)
                         else ring_0 (infinite_adele_ring rational_field)),
                        finite_adele_map (ring_of_integers
                            rational_field,rational_field) I
                         ((ring_mat2 (inv(&p)) (--(b / &p)) (&0)
                             (&1):real^2^2)$i$j))
           :(((real->complex)->complex)#((real->bool)->(num->real->bool)
               #(num->real->bool)->bool))^2^2)
          (finite_gl_embedding rational_field
            (local_gl_embedding (ring_of_integers rational_field)
                (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_mat2 (finite_adele_map (ring_of_integers
            rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
             b (ideal_generated (ring_of_integers rational_field) {&p:real}))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
             rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
                       (ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real})))))))
         IN adelic_level_one rational_field N INTER
            {g | g IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
                 ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
                 ring_mat2 (ring_1(infinite_adele_ring rational_field))
                     (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `N:real->bool`; `b:real`]
      RAT_HECKE_UPPER_REP_LEVEL_ONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `p:num` RAT_HECKE_ALPHA_INV) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers rational_field) P /\ ~(P =
      {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. ring_unit (finite_adele_ring(ring_of_integers
      rational_field)) x ==> x IN
      ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL [MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier rational_field ==> finite_adele_map
       (ring_of_integers rational_field,rational_field) I x IN
       ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `inv(&p:real) IN ring_carrier rational_field /\
    b IN ring_carrier rational_field /\
    --(b / &p) IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `b IN ring_carrier rational_field` MP_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    SIMP_TAC[RATIONAL_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_adele_map (ring_of_integers
      rational_field,rational_field) I (&0) =
      ring_0(finite_adele_ring(ring_of_integers rational_field)) /\
      finite_adele_map (ring_of_integers rational_field,rational_field) I (&1)
      = ring_1(finite_adele_ring(ring_of_integers rational_field))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_0 th);
                            GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_adele_map (ring_of_integers
      rational_field,rational_field) I b P IN
      ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
      rational_field) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `finite_adele_map (ring_of_integers
        rational_field,rational_field) I b` o CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_splice (ring_of_integers rational_field) P
       (ring_1(finite_adele_ring(ring_of_integers rational_field)))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P) IN ring_carrier(finite_adele_ring(ring_of_integers
                  rational_field)) /\
    finite_adele_splice (ring_of_integers rational_field) P
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I b
          P) IN ring_carrier(finite_adele_ring(ring_of_integers
          rational_field))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_ADELE_SPLICE_IN_CARRIER THEN
      ASM_REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers rational_field))
       (ring_mat2 (finite_adele_map (ring_of_integers
       rational_field,rational_field) I (inv(&p:real))) (finite_adele_map
       (ring_of_integers rational_field,rational_field) I (--(b / &p)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))) /\
    ring_matrix (finite_adele_ring(ring_of_integers rational_field))
        (local_gl_embedding (ring_of_integers rational_field) P
        (ring_mat2 (finite_adele_map (ring_of_integers
            rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
             b P)
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
             rational_field) P))) (ring_1(fraction_ring(adic_completion_ring
             (ring_of_integers rational_field) P)))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_UPPER; RING_MATRIX_MAT2; RING_0; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((lambda i j. (if i = j then ring_1 (infinite_adele_ring rational_field)
                   else ring_0 (infinite_adele_ring rational_field)),
                  finite_adele_map (ring_of_integers
                      rational_field,rational_field) I
                   ((ring_mat2 (inv(&p)) (--(b / &p)) (&0)
                       (&1):real^2^2)$i$j))
     :(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
         real->bool)->bool))^2^2) =
    finite_gl_embedding rational_field (ring_mat2 (finite_adele_map
        (ring_of_integers rational_field,rational_field) I (inv(&p:real)))
        (finite_adele_map (ring_of_integers rational_field,rational_field) I
        (--(b / &p)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA;
       finite_gl_embedding;
                 RING_MAT2_COMPONENT; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `ring_mat2 (finite_adele_map
      (ring_of_integers rational_field,rational_field) I (inv(&p:real)))
      (finite_adele_map (ring_of_integers rational_field,rational_field) I
      (--(b / &p)))
        (ring_0(finite_adele_ring(ring_of_integers rational_field)))
            (ring_1(finite_adele_ring(ring_of_integers rational_field)))`;
            `local_gl_embedding (ring_of_integers rational_field) P
        (ring_mat2 (finite_adele_map (ring_of_integers
            rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              P w = &1) P)
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
             b P)
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
             rational_field) P))) (ring_1(fraction_ring(adic_completion_ring
             (ring_of_integers rational_field) P))))`] ADELICGL2_FGE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `finite_level_one (ring_of_integers rational_field) N SUBSET
    group_carrier(general_linear_group(finite_adele_ring(ring_of_integers
        rational_field)))`
  ASSUME_TAC THENL [SIMP_TAC[finite_level_one; SUBSET; IN_ELIM_THM]; ALL_TAC]
      THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[FINITE_GL_EMBEDDING_ADELIC_LEVEL] THEN
  CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:2`,`:N`]
      (ISPEC `rational_field` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
    REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET;
        FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN ASM_REWRITE_TAC[];
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; finite_gl_embedding;
             RING_MAT2_COMPONENT; FST; ARITH]]);;

let RAT_HECKE_UPPER_REP_GL = prove
 (`!p b.
     prime p /\ b IN ring_carrier(ring_of_integers rational_field)
     ==> finite_gl_embedding rational_field
          (local_gl_embedding (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_mat2 (finite_adele_map (ring_of_integers
            rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
             b (ideal_generated (ring_of_integers rational_field) {&p:real}))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
             rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
                       (ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real})))))) IN
         group_carrier(general_linear_group(adele_ring rational_field))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` RAT_HECKE_GENERATOR_DET_SPLICE) THEN ASM_REWRITE_TAC[]
      THEN
  DISCH_TAC THEN
  ABBREV_TAC `P = ideal_generated (ring_of_integers rational_field) {&p:real}`
      THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers rational_field) P /\ ~(P =
      {ring_0(ring_of_integers rational_field)})`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RAT_IDELE_PRIME_IDEALS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
       real->bool)->bool). ring_unit (adele_ring rational_field) x ==>
       ring_unit (finite_adele_ring(ring_of_integers rational_field)) (SND x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; adele_ring; RING_UNIT_PROD_RING] THEN
       SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers rational_field))
      (SND(ring_matrix_det (adele_ring rational_field) (hecke_generator
          rational_field P)))`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `P:real->bool`] HECKE_GENERATOR) THEN
    SUBGOAL_THEN `ring_0 rational_field = ring_0(ring_of_integers
        rational_field)` SUBST1_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; GENERAL_LINEAR_GROUP;
        IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[ring_unit] th)))] THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_UPPER] THEN
  SUBGOAL_THEN `b IN ring_carrier rational_field` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_adele_map (ring_of_integers
      rational_field,rational_field) I b IN
                ring_carrier(finite_adele_ring(ring_of_integers
                    rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP RING_HOMOMORPHISM_FINITE_ADELE_MAP
              RATIONAL_INTEGERS_DEDEKIND_FRACTIONS) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `finite_adele_map (ring_of_integers
      rational_field,rational_field) I b P IN
                ring_carrier(fraction_ring(adic_completion_ring
                    (ring_of_integers rational_field) P))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `P:real->bool`]
      ADELICGL2_RING_HOMOMORPHISM_EVAL) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `finite_adele_map (ring_of_integers
        rational_field,rational_field) I b` o
               CONJUNCT1) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:N`]
    (ISPEC `rational_field` GROUP_MONOMORPHISM_FINITE_GL_EMBEDDING)) THEN
  REWRITE_TAC[group_monomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE]
      THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_RZERO; RING_SUB_RZERO;
                   FINITE_ADELE_SPLICE_IN_CARRIER]);;

let RAT_HECKE_UPPER_TERM = prove
 (`!(f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
     real->bool)->bool))^2^2->complex) (N:real->bool) p b (z:complex)
     (w:real->real).
     prime p /\ ring_ideal (ring_of_integers rational_field) N /\ b IN
         ring_carrier(ring_of_integers rational_field) /\
     &0 < Im z /\ w IN real_infinite_places rational_field /\
     (!q g. q IN group_carrier(general_linear_group
         rational_field:(real^2^2)group) /\
            g IN group_carrier(general_linear_group(adele_ring
                rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field)
                   (ring_matrix_map (adele_map rational_field) q) g) = f g) /\
     (!g y. g IN group_carrier(general_linear_group(adele_ring
         rational_field)) /\ y IN (adelic_level_one rational_field N INTER
            {g | g IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
                 ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
                 ring_mat2 (ring_1(infinite_adele_ring rational_field))
                     (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))})
            ==> f(ring_matrix_mul (adele_ring rational_field) g y) = f g)
     ==> f(ring_matrix_mul (adele_ring rational_field)
            (arch_gl_incl_at rational_field w ((lambda i j.
                Cx(iwasawa_section_gl z$i$j)):complex^2^2))
            (finite_gl_embedding rational_field (local_gl_embedding
                (ring_of_integers rational_field) (ideal_generated
                (ring_of_integers rational_field) {&p:real})
        (ring_mat2 (finite_adele_map (ring_of_integers
            rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
             b (ideal_generated (ring_of_integers rational_field) {&p:real}))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
             rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
                       (ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real})))))))) =
         f(arch_gl_incl_at rational_field w ((lambda i j.
             Cx(iwasawa_section_gl ((z - Cx b) / Cx(&p))$i$j)):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `complex_embeddings rational_field HAS_SIZE 1` ASSUME_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_CLAUSES] THEN
    REWRITE_TAC[RATIONAL_FIELD_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
  SUBGOAL_THEN `b IN ring_carrier rational_field` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `rational b /\ ~(&p = &0:real)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `b IN ring_carrier rational_field` THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      REWRITE_TAC[REAL_OF_NUM_EQ] THEN ASM_SMT_TAC[PRIME_IMP_NZ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. rational x ==> infinite_place_embedding rational_field w x
      = Cx x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RAT_COMPLEX_EMBEDDING_CX THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]; ALL_TAC]
        THEN
  MP_TAC(ISPECL [`rational_field`; `w:real->real`;
      `f:(((real->complex)->complex)#((real->bool)->(num->real->bool)#(num->
      real->bool)->bool))^2^2->complex`;
    `adelic_level_one rational_field N INTER
            {g | g IN group_carrier(general_linear_group(adele_ring
                rational_field)) /\
                 ((lambda i j. FST(g$i$j)):((real->complex)->complex)^2^2) =
                 ring_mat2 (ring_1(infinite_adele_ring rational_field))
                     (ring_0(infinite_adele_ring rational_field))
                           (ring_0(infinite_adele_ring rational_field))
                               (ring_1(infinite_adele_ring rational_field))}`;
    `ring_mat2 (inv(&p)) (--(b / &p)) (&0) (&1):real^2^2`;
    `ring_mat2 (Cx(inv(&p))) (Cx(--(b / &p))) (Cx(&0)) (Cx(&1))`;
    `(lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2`]
   ARCH_FIN_TRANSFER) THEN
  DISCH_THEN(MP_TAC o SPEC `finite_gl_embedding rational_field
          (local_gl_embedding (ring_of_integers rational_field)
              (ideal_generated (ring_of_integers rational_field) {&p:real})
        (ring_mat2 (finite_adele_map (ring_of_integers
            rational_field,rational_field) I
          (@w. w IN ring_carrier(ring_of_integers rational_field) /\
            ~(w = ring_0 rational_field) /\
            dedekind_valuation (ring_of_integers
                rational_field,rational_field) I
              (ideal_generated (ring_of_integers rational_field) {&p:real}) w
                  = &1) (ideal_generated (ring_of_integers rational_field)
                  {&p:real}))
         (finite_adele_map (ring_of_integers rational_field,rational_field) I
             b (ideal_generated (ring_of_integers rational_field) {&p:real}))
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
             rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))
                       (ring_1(fraction_ring(adic_completion_ring
                       (ring_of_integers rational_field)
                   (ideal_generated (ring_of_integers rational_field)
                       {&p:real}))))))`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; RAT_HECKE_UPPER_REP_GL;
                 RAT_HECKE_UPPER_REP_ADELIC] THEN
    REWRITE_TAC[ARITH_RULE `1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 <=>
                            (i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      SIMP_TAC[FIELD_UNIT; FIELD_RATIONAL_FIELD] THEN
      REWRITE_TAC[ring_sub; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_MUL_RID; REAL_MUL_RZERO;
          REAL_SUB_RZERO;
                   REAL_NEG_0; REAL_ADD_RID; REAL_INV_EQ_0];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED];
      REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT; REAL_CX];
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID;
          COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_NEG_0; COMPLEX_ADD_RID; CX_INJ;
                  REAL_INV_EQ_0] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
      SIMP_TAC[RING_MATRIX_DET_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REWRITE_TAC[ring_sub; COMPLEX_RING_CLAUSES; COMPLEX_MUL_RID;
          COMPLEX_MUL_RZERO;
                  COMPLEX_SUB_RZERO; COMPLEX_NEG_0; COMPLEX_ADD_RID; CX_INJ]
                      THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IWASAWA_SECTION_CX_MAT2] THEN
    SIMP_TAC[RING_MATRIX_MUL_MAT2; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REWRITE_TAC[RING_MAT2_EQ; RE_DIV_CX; IM_DIV_CX; RE_SUB; IM_SUB; RE_CX;
        IM_CX;
                GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
    UNDISCH_TAC `~(&p = &0:real)` THEN CONV_TAC REAL_FIELD]);;

let PINS_INFINITE_IDENTITY_EQ = prove
 (`!k:A ring.
     {g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
         bool))^2^2 |
      g IN group_carrier(general_linear_group(adele_ring k)) /\
          ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
          ring_mat2 (ring_1(infinite_adele_ring k))
              (ring_0(infinite_adele_ring k))
                    (ring_0(infinite_adele_ring k))
                        (ring_1(infinite_adele_ring k))} =
     finite_adelic_gl_subgroup k`,
  GEN_TAC THEN REWRITE_TAC[finite_adelic_gl_subgroup; EXTENSION; IN_ELIM_THM]
      THEN
  X_GEN_TAC
   `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2` THEN
  AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; ring_mat2] THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`;
      RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[FORALL_2; ARITH_EQ]);;

let SMOOTH_CUSP_HECKE_ANY_SYSTEM = prove
 (`!(k:A ring) D m d z u gen n N a b f xi s P (t:K->bool) reps g.
     number_field k /\
     production_pins k D (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at k (m,d,z,u,gen,n) (N,a,b) (f,xi,s) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s) /\
     hecke_coset_system (general_linear_group(adele_ring k)) (u N) (gen P) t
         reps /\
     g IN group_carrier(general_linear_group(adele_ring k))
     ==> vsum t (\i. f(ring_matrix_mul (adele_ring k) g (reps i))) = a P * f
         g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[production_pins; smooth_cusp_realization_at]
      THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && mem (fst(dest_var(lhs(concl th)))) ["u";
        "gen"]))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PINS_INFINITE_IDENTITY_EQ]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool` o
    check (is_exists o rand o snd o strip_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `r0:num->(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)
       ->bool))^2^2`
   STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..ideal_norm (ring_of_integers k) P)
     (\i. (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
         bool)->bool))^2^2
             ->complex)
          (ring_matrix_mul (adele_ring k)
            (g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->
                bool)->bool))^2^2)
            (r0 i)))` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `!x y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->
       bool))^2^2.
      group_mul (general_linear_group(adele_ring k)) x y = ring_matrix_mul
          (adele_ring k) x y`
  (fun th -> REWRITE_TAC[GSYM th] THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]))
      THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC HECKE_COSET_SYSTEM_SUM_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k`;
    `hecke_generator (k:A ring) P`] THEN
  ASM_SIMP_TAC[HECKE_GENERATOR; SUBGROUP_OF_INTER; ADELIC_LEVEL_ONE_SUBGROUP;
               FINITE_ADELIC_GL_SUBGROUP] THEN
  REWRITE_TAC[hecke_coset_system] THEN ASM_REWRITE_TAC[]);;

let SMOOTH_CUSP_HECKE_EXPLICIT = prove
 (`!(k:A ring) D m d z u gen n N a b f xi s P.
     number_field k /\
     production_pins k D (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at k (m,d,z,u,gen,n) (N,a,b) (f,xi,s) /\
     ring_ideal (ring_of_integers k) N /\ ~(N SUBSET P) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s)
     ==> ?w:num->A->bool.
           w IN ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
           ring_irreducible (adic_completion_ring (ring_of_integers k) P) w /\
           finite_gl_embedding k
            (local_gl_embedding (ring_of_integers k) P
              (ring_mat2
                (ring_fractionate (adic_completion_ring (ring_of_integers k)
                    P)
                  {a | ring_regular (adic_completion_ring (ring_of_integers k)
                      P) a}
                  w)
                (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                    k) P)))
                (ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                    k) P)))
                (ring_1(fraction_ring(adic_completion_ring (ring_of_integers
                    k) P))))) =
           hecke_generator k P /\
           ?c. c SUBSET ring_carrier(ring_of_integers k) /\
               (!x. x IN ring_carrier(ring_of_integers k)
                    ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) x b IN P)
                        /\
               !g. g IN group_carrier(general_linear_group(adele_ring k))
                   ==> vsum
                        (IMAGE
                          (\y. finite_gl_embedding k
                            (local_gl_embedding (ring_of_integers k) P y))
                          (ring_mat2
                            (ring_1(fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                            (ring_0(fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                            (ring_0(fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)))
                            (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) P)
                            {a | ring_regular (adic_completion_ring
                            (ring_of_integers k) P) a}
                            w) INSERT
                           IMAGE
                            (\b. ring_mat2
                            (ring_fractionate
                            (adic_completion_ring (ring_of_integers k) P)
                            {a | ring_regular (adic_completion_ring
                            (ring_of_integers k) P) a}
                            w)
                            (finite_adele_map (ring_of_integers k,k) I b P)
                            (ring_0(fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)))
                            (ring_1(fraction_ring
                            (adic_completion_ring (ring_of_integers k) P))))
                            c))
                        (\y. f(ring_matrix_mul (adele_ring k) g y)) =
                       a P * f g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(t:((((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2)->bool) reps g.
      hecke_coset_system (general_linear_group(adele_ring (k:A ring)))
        ((u:(A->bool)->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2->bool) N)
        ((gen:(A->bool)->(((A->complex)->complex)#((A->bool)->(num->A->bool)#
            (num->A->bool)->bool))^2^2) P) t reps /\
      g IN group_carrier(general_linear_group(adele_ring k))
      ==> vsum t (\i. (f:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                        (num->A->bool)->bool))^2^2->complex)
                       (ring_matrix_mul (adele_ring k) g (reps i))) =
          (a:(A->bool)->complex) P * f g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_CUSP_HECKE_ANY_SYSTEM THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[production_pins] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
        "production_pins"
                     with Failure _ -> false)) THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_var(lhs(concl th)) && mem (fst(dest_var(lhs(concl th)))) ["u";
        "gen"]))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PINS_INFINITE_IDENTITY_EQ]) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] GL2_ADELIC_HECKE_COSET_SYSTEM) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `c:A->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
                (num->A->bool)->bool))^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`IMAGE
     (\y. finite_gl_embedding (k:A ring) (local_gl_embedding (ring_of_integers
         k) P y))
     (ring_mat2 (ring_1(fraction_ring(adic_completion_ring (ring_of_integers
         k) P)))
       (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
       (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
       (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a} w)
             INSERT
      IMAGE (\b. ring_mat2
         (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
           {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
               w)
         (finite_adele_map (ring_of_integers k,k) I b P)
         (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))
         (ring_1(fraction_ring(adic_completion_ring (ring_of_integers k) P))))
             c)`;
    `\y:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2. y`;
    `g:(((A->complex)->complex)#((A->bool)->(num->A->bool)#
         (num->A->bool)->bool))^2^2`]) THEN
  BETA_TAC THEN ASM_SIMP_TAC[]);;
