(* ========================================================================= *)
(* The data of Langlands and Tunnell, from the lemmas of                     *)
(* FLT/mg_s_ltdata.ml.                                                       *)
(*                                                                           *)
(*   MGSL_NEWFORM_FULL the newform of an eigenform of weight one             *)
(*   MG_S_DS_TAME_NEW  the newform of the tame conductor (Deligne and        *)
(*                     Serre), as a normalized newform of its level          *)
(*   LTWF_G3_RESIDUAL, LT_PINNING_OF_WEIGHT_ONE_FORM, LTWF_FORM_PAIR_PINNED  *)
(*                     the residual representation of a classical form of    *)
(*                     weight one and the pinning theorem from it            *)
(*   MG_S_LT_WT1       the weight one form of Langlands and Tunnell, from    *)
(*                     the Galois representations of the eigenforms of       *)
(*                     weight two                                            *)
(*   MGSL_NEWFORM_DATA the newform of Langlands and Tunnell, with the        *)
(*                     character chi_-3 and the tame levels                  *)
(*   MG_S_LT_DATA      the data mgs_lt_data for a semistable curve whose     *)
(*                     representation on the 3-torsion is irreducible        *)
(*                                                                           *)
(* The proofs rest on the representation on the 3-torsion points             *)
(* (LT_E3_REP), the weight one form (MG_S_LT_WT1, with the two lines, the    *)
(* descent and the residual statement), two recursions of                    *)
(* Hecke eigenvalues, the clauses of a normalized newform of weight one and  *)
(* the Euler factors with the tame level                                     *)
(* (DS_EULER_FACTOR_TAME_LEVEL_LIFT48).                                      *)
(*                                                                           *)
(* Loading. The files of the curves below FLT/mg_top_g1.ml use the name      *)
(* eta as a variable, and eta is a constant once the first needs line has    *)
(* loaded Autoformalization/fourier_transform.ml: so the needs lines of the  *)
(* files of the curves, down to that of FLT/mg_top_g1.ml, are under a        *)
(* bracket that hides the constant. Seven of these lines are there for the   *)
(* numeral priorities alone: with them every file of the curves is read      *)
(* under an order of the priorities under which it has been read before.     *)
(* ========================================================================= *)

let mg_s_ltjoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltgaloisrepjoin.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/cohlevel.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/gl2_projective_line.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_s_ltdata.ml";;
let mg_s_ltjoin_eta_hidden = is_hidden "eta";;
hide_constant "eta";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/curvetaterank.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/padics_state.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_tateorigin.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Library/dedekind_sums.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ecdivcomp.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_top_g1.ml";;
if not mg_s_ltjoin_eta_hidden then unhide_constant "eta";;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := mg_s_ltjoin_saved_tie;;

let mg_s_ltjoin_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The newform of an eigenform of weight one, with the clause that it is a   *)
(* normalized newform of its level M for its character.                      *)
(* ------------------------------------------------------------------------- *)

let MGSL_NEWFORM_FULL = prove
 (`!(N:num) (f:complex->complex) (chi:num->complex).
     ~(N = 0) /\ cusp_form 1 (congruence_subgroup_1 N) f /\
         qcoefficient (&1) f 1 = Cx(&1) /\
     (!p n. prime p /\ ~(p divides N)
            ==> qcoefficient (&1) f (p * n) +
                chi p * (if p divides n then qcoefficient (&1) f (n DIV p)
                         else Cx(&0)) =
                qcoefficient (&1) f p * qcoefficient (&1) f n) /\
     (!l n. prime l /\ l divides N
            ==> qcoefficient (&1) f (l * n) =
                qcoefficient (&1) f l * qcoefficient (&1) f n)
     ==> ?M (eps:num->complex) (g:complex->complex) (g':complex->complex) c.
           ~(M = 0) /\ M divides N /\ dirichlet_character M eps /\
           normnew_char M 1 eps g /\
           cusp_form 1 (congruence_subgroup_1 M) g /\
               cusp_form 1 (congruence_subgroup_1 M) g' /\
           qcoefficient (&1) g 1 = Cx(&1) /\
           (!p n. prime p /\ ~(p divides M)
                  ==> qcoefficient (&1) g (p * n) +
                      eps p *
                          (if p divides n then qcoefficient (&1) g (n DIV p)
                               else Cx(&0)) =
                      qcoefficient (&1) g p * qcoefficient (&1) g n) /\
           (!l n. prime l /\ l divides M
                  ==> qcoefficient (&1) g (l * n) =
                      qcoefficient (&1) g l * qcoefficient (&1) g n) /\
           (!A z. A IN congruence_subgroup_0 M /\ z IN upper_halfplane
                  ==> g(fractional_linear A z) =
                      eps (num_of_int ((A$2$2) rem &M)) *
                          (automorphy_factor A z * g z)) /\
           (!n. qcoefficient (&1) g' n = cnj(qcoefficient (&1) g n)) /\
           ~(c = Cx(&0)) /\
           (!z z'. z IN upper_halfplane /\ z' IN upper_halfplane /\
            z' * (Cx(&M) * z) = --Cx(&1)
                   ==> g z' = c * z * g' z) /\
           (!l. prime l /\ l divides M ==> norm(qcoefficient (&1) g l) <= &1)
               /\
           (!p. prime p /\ ~(p divides N)
                ==> qcoefficient (&1) g p = qcoefficient (&1) f p /\
                    eps p = chi p)`,
  MP_TAC(end_itlist CONJ
   [HECKEREL_OF_PRIME_RECURSION; HECKE_EIGEN_PRIME_RECURSION;
    NORMNEW_CHAR_WEIGHT_ONE_CLAUSES]) THEN
  DISCH_THEN(fun th ->
    let hpr,th1 = CONJ_PAIR th in
    let hepr,ncl = CONJ_PAIR th1 in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
    `~(!z. z IN upper_halfplane ==> (f:complex->complex) z = Cx(&0))`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP MGSL_QCOEFF_ZERO) THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `1`; `f:complex->complex`; `chi:num->complex`]
      CUSP_FORM_EXISTS_HAS_NEBENTYPUS_OF_QCOEFF_HECKE_EIGEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) (f:complex->complex) p` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUB_REFL; complex_pow; COMPLEX_MUL_RID] THEN
    DISCH_THEN(X_CHOOSE_THEN `eps0:num->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `cusp_form_char 1 N (eps0:num->complex) f` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]; ALL_TAC] THEN
    SUBGOAL_THEN `heckerel (eps0:num->complex) 1 (qcoefficient (&1) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC hpr THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC hepr THEN EXISTS_TAC `N:num` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `1`; `eps0:num->complex`; `f:complex->complex`]
      HECKEREL_EIGEN) THEN
    ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `eps0:num->complex`; `f:complex->complex`]
      WEIGHT_ONE_NEWFORM_OF_EIGEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) (f:complex->complex) n` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `h:complex->complex`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `N:num`; `eps0:num->complex`] LIFTCHAR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `liftchar M N (eps0:num->complex)`;
      `h:complex->complex`] ncl) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `liftchar M N (eps0:num->complex)`;
      `h:complex->complex`; `conjform(h:complex->complex)`; `c:complex`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(p:num,N)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[PRIME_IMP_NZ]));;

(* ------------------------------------------------------------------------- *)
(* The newform of the tame conductor: a cusp form of weight one whose        *)
(* coefficients at almost all primes are the traces of Frobenius elements    *)
(* in the lift of a representation onto GL2(F_3) has a normalized newform    *)
(* f' of a level N' with a character eps, with the same traces at the primes *)
(* not dividing N', eps the determinant there, and the exponent of N' at a   *)
(* tame prime is 2 minus the dimension of the inertia invariants.            *)
(* ------------------------------------------------------------------------- *)

let mgsl_ds_tame_new_tm =
 `!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (N:num) (f:complex->complex).
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi g) = g) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        ~(N = 0) /\ cusp_form 1 (congruence_subgroup_1 N) f /\
            qcoefficient (&1) f 1 = Cx(&1) /\
        (!p v m s n.
           prime p /\ ~(p divides N) /\ valuation_lies_over k (v,m) p /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) p s
           ==> qcoefficient (&1) f p =
               ring_matrix_trace complex_ring
                 (ring_matrix_map iota (psi(rho s))) /\
               qcoefficient (&1) f (p * n) +
               ring_matrix_det complex_ring
                 (ring_matrix_map iota (psi(rho s))) *
               (if p divides n then qcoefficient (&1) f (n DIV p) else Cx(&0))
                   =
               qcoefficient (&1) f p * qcoefficient (&1) f n) /\
        (!l n. prime l /\ l divides N
               ==> qcoefficient (&1) f (l * n) =
                   qcoefficient (&1) f l * qcoefficient (&1) f n)
        ==> ?N' (eps:num->complex) f'.
              ~(N' = 0) /\ dirichlet_character N' eps /\
              normnew_char N' 1 eps f' /\
              cusp_form 1 (congruence_subgroup_1 N') f' /\
              qcoefficient (&1) f' 1 = Cx(&1) /\
              (!p v m s n.
                 prime p /\ ~(p divides N') /\
                 valuation_lies_over k (v,m) p /\
                 is_frobenius_at (subfield_generated k {},k) I
                   (v,m) p s
                 ==> qcoefficient (&1) f' p =
                     ring_matrix_trace complex_ring
                       (ring_matrix_map iota (psi(rho s))) /\
                     qcoefficient (&1) f' (p * n) +
                     ring_matrix_det complex_ring
                       (ring_matrix_map iota (psi(rho s))) *
                     (if p divides n then qcoefficient (&1) f' (n DIV p)
                      else Cx(&0)) =
                     qcoefficient (&1) f' p * qcoefficient (&1) f' n) /\
              (!l n. prime l /\ l divides N'
                     ==> qcoefficient (&1) f' (l * n) =
                         qcoefficient (&1) f' l * qcoefficient (&1) f' n) /\
              (!l v m.
                 prime l /\ valuation_lies_over k (v,m) l /\
                 coprime(CARD(IMAGE (\t. ring_matrix_map iota (psi(rho t)))
                          (group_carrier
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m))),l)
                 ==> (!e. l EXP e divides N' <=>
                          e + ds_invariants_dim complex_ring
                                (inertia_group
                                   (subfield_generated k {},k) I
                                   (subring_generated k v) m)
                                (\t. ring_matrix_map iota (psi(rho t)))
                          <= 2) /\
                     (!s. is_frobenius_at
                            (subfield_generated k {},k) I (v,m) l s
                          ==> (!x. x IN ds_invariants complex_ring
                                         (inertia_group
                                            (subfield_generated k {},k) I
                                            (subring_generated k v) m)
                                         (\t. ring_matrix_map iota
                                                (psi(rho t)))
                                   ==> matrix_action complex_ring
                                         (\t. ring_matrix_map iota
                                                (psi(rho t))) s x IN
                                       ds_invariants complex_ring
                                         (inertia_group
                                            (subfield_generated k {},k) I
                                            (subring_generated k v) m)
                                         (\t. ring_matrix_map iota
                                                (psi(rho t)))) /\
                              qcoefficient (&1) f' l =
                              ds_invariants_trace complex_ring
                                (inertia_group
                                   (subfield_generated k {},k) I
                                   (subring_generated k v) m)
                                (\t. ring_matrix_map iota (psi(rho t))) s)) /\
              (!p v m s.
                 prime p /\ ~(p divides N') /\
                 valuation_lies_over k (v,m) p /\
                 is_frobenius_at (subfield_generated k {},k) I
                   (v,m) p s
                 ==> eps p =
                     ring_matrix_det complex_ring
                       (ring_matrix_map iota (psi(rho s))))`;;

(* The statement in words. Given: a field k with qbar_setting k; a           *)
(* representation rho modulo 3 of its Galois group onto GL_2(Z/3) whose      *)
(* determinant is the cyclotomic character; a homomorphism psi from          *)
(* GL_2(Z/3) to GL_2 of zsqrtd_ring(-2) that is a section of the reduction;  *)
(* a ring homomorphism iota from that ring to the complex numbers; and a     *)
(* cusp form f of weight one on Gamma_1(N) with first coefficient 1 such     *)
(* that at every prime p not dividing N its p-th coefficient is the trace    *)
(* of iota(psi(rho s)) for the Frobenius elements s at p, with the           *)
(* recursion of the coefficients at p by the determinant of that matrix,     *)
(* and such that its coefficients are multiplicative at the primes dividing  *)
(* N. Then there are N' > 0, a Dirichlet character eps modulo N' and a       *)
(* normalized newform f' of level N', weight one and character eps with      *)
(* the same properties for N', such that eps p is that determinant for the   *)
(* primes p not dividing N', and such that for a prime l at which the        *)
(* image of the inertia group has order prime to l: l^e divides N' exactly   *)
(* if e plus the dimension of the invariants of the inertia group is at      *)
(* most 2, the Frobenius elements at l map the invariants to themselves,     *)
(* and the l-th coefficient of f' is the trace of a Frobenius element on     *)
(* the invariants.                                                           *)
(*                                                                           *)
(* The newform of the tame conductor (Deligne and Serre) for one kind of     *)
(* representation: the one that a section psi into the matrices over         *)
(* zsqrtd_ring(-2) gives from a representation modulo 3 onto GL_2(Z/3) with  *)
(* cyclotomic determinant; the form found is a normalized newform with a     *)
(* character whose values are the determinants.                              *)
let MG_S_DS_TAME_NEW = prove
 (mgsl_ds_tame_new_tm,
  MP_TAC DS_EULER_FACTOR_TAME_LEVEL_LIFT48 THEN
  DISCH_THEN(fun l48 ->
    let full = MGSL_NEWFORM_FULL in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!p (v:A->bool) (m:A->bool) s.
        prime p /\ ~(p divides N) /\ valuation_lies_over (k:A ring) (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p s
        ==> ring_matrix_det complex_ring
              (ring_matrix_map (iota:int#int->complex)
                ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))) =
            qcoefficient (&1) (f:complex->complex) p * qcoefficient (&1) f p -
            qcoefficient (&1) f (p * p)`
     (LABEL_TAC "det") THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
        `s:A->A`; `p:num`]) THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN
      ASM_SIMP_TAC[DIV_REFL; PRIME_IMP_NZ] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `f:complex->complex`;
      `\p. qcoefficient (&1) (f:complex->complex) p * qcoefficient (&1) f p -
           qcoefficient (&1) f (p * p)`] full) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
        (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC))) THEN
      USE_THEN "det" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
        `s:A->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
        `s:A->A`; `n:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SMT_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `eps:num->complex`
     (X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_THEN `g':complex->complex`
     (X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC))))) THEN
    MP_TAC(SPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `M:num`;
      `eps:num->complex`; `g:complex->complex`; `g':complex->complex`;
      `c:complex`; `N:num`] l48) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
          `s:A->A`; `0`]) THEN
        ASM_SIMP_TAC[];
        USE_THEN "det" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
          `s:A->A`]) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "good")
     (CONJUNCTS_THEN2 (LABEL_TAC "tame") (LABEL_TAC "bad"))) THEN
    SUBGOAL_THEN
     `!p (v:A->bool) (m:A->bool) s n.
        prime p /\ ~(p divides M) /\ valuation_lies_over (k:A ring) (v,m) p /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) p s
        ==> qcoefficient (&1) (g:complex->complex) p =
            ring_matrix_trace complex_ring
              (ring_matrix_map (iota:int#int->complex)
                ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))) /\
            qcoefficient (&1) g (p * n) +
            ring_matrix_det complex_ring
              (ring_matrix_map iota (psi(rho s))) *
            (if p divides n then qcoefficient (&1) g (n DIV p) else Cx(&0)) =
            qcoefficient (&1) g p * qcoefficient (&1) g n`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "good" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`])
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`M:num`; `eps:num->complex`; `g:complex->complex`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num`; `v:A->bool`; `m:A->bool`] THEN
      STRIP_TAC THEN
      USE_THEN "tame" (MP_TAC o SPECL [`l:num`; `v:A->bool`; `m:A->bool`])
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN
      REWRITE_TAC[PRIMEPOW_DIVIDES_INDEX] THEN
      ASM_SIMP_TAC[MESON[PRIME_1] `prime l ==> ~(l = 1)`] THEN
      ASM_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `s:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "good" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`])
      THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `s:A->A` o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT2)]));;

(* ------------------------------------------------------------------------- *)
(* The residual representation and the pinning theorem from a classical      *)
(* form. LTWF_G3_RESIDUAL is LT_G3_RESIDUAL of FLT/ltresidual.ml with the    *)
(* holomorphic realization replaced by a nonzero form f of weight one and    *)
(* level M with character chi_-3 whose q-coefficients satisfy the Hecke      *)
(* relations with the eigenvalues al(lt_rat_prime L p) at the primes p       *)
(* outside a finite set B that do not divide M (the hypotheses of            *)
(* W1_ENGINE). The proof is that of LT_G3_RESIDUAL with W1_ENGINE (for the   *)
(* finite set t0) in place of WEIGHT_ONE_EIGENFORM_OF_REALIZATION; the       *)
(* finite set s0 of that proof does not occur. LT_PINNING_OF_WEIGHT_ONE_FORM *)
(* is the pinning theorem LT_PINNING_OF_RESIDUAL_DS with the same change in  *)
(* its hypothesis 2 (so the binding of Qr is gone); its proof is the main    *)
(* proof of that theorem with LTWF_G3_RESIDUAL for LT_G3_RESIDUAL. Neither   *)
(* has the antecedent lt_residual_ds_hyp of the originals: it is the theorem *)
(* LT_RESIDUAL_DS_OF_EIGENFORM_GALOIS_REP of                                 *)
(* FLT/rds_ltresidual.ml.                                                    *)
(* ------------------------------------------------------------------------- *)

let LTWF_G3_RESIDUAL = prove
 (`!(L:B ring) (qb:(B#num) ring) (al:(B->bool)->complex)
       (bl:(B->bool)->complex) (ph:complex->int) t0.
     field qb /\ ring_char qb = 0 /\ algebraically_closed_field qb /\
     algebraic_extension(subfield_generated qb {},qb) I /\
     ring_homomorphism
       (subring_generated complex_ring
          {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))},
        integer_mod_ring 409) ph /\
     (?M f B. ~(M = 0) /\ 3 divides M /\
              cusp_form_char 1 M
                (\n. Cx(real_of_int(chi_neg_three n))) f /\
              ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\ FINITE B /\
              !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                    ==> qcoefficient (&1) f (p * n) +
                        Cx(real_of_int(chi_neg_three p)) *
                        (if p divides n then qcoefficient (&1) f (n DIV p)
                         else Cx(&0)) =
                        al(lt_rat_prime L p) * qcoefficient (&1) f n) /\
     (?s. FINITE s /\
          !p. prime p /\ ~(p IN s)
              ==> bl(lt_rat_prime L p) = Cx(real_of_int(chi_neg_three p))) /\
     FINITE t0 /\
     (!p. prime p /\ ~(p IN t0)
          ==> al(lt_rat_prime L p) IN
              ring_carrier(subring_generated complex_ring
                {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))}))
     ==> ?(r1:(B#num->B#num)->int^2^2) S1.
           residual_galois_rep (subfield_generated qb {},qb) I
             (integer_mod_ring 409) r1 /\
           FINITE S1 /\
           !p v m f.
             prime p /\ ~(p IN S1) /\ valuation_lies_over qb (v,m) p /\
             is_frobenius_at (subfield_generated qb {},qb) I
               (v,m) p f
             ==> ring_matrix_trace (integer_mod_ring 409) (r1 f) =
                 ph(al(lt_rat_prime L p)) /\
                 ring_matrix_det (integer_mod_ring 409) (r1 f) =
                 ph(bl(lt_rat_prime L p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `M0:num` (X_CHOOSE_THEN `f0:complex->complex`
         (X_CHOOSE_THEN `B0:num->bool` STRIP_ASSUME_TAC)))
       STRIP_ASSUME_TAC)))))) THEN
  MP_TAC(BETA_RULE(SPECL
   [`M0:num`; `f0:complex->complex`; `B0:num->bool`;
    `\p:num. (al:(B->bool)->complex)(lt_rat_prime (L:B ring) p)`;
    `t0:num->bool`] W1_ENGINE)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `g:complex->complex`
      (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC)))] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [formal_hecke_eigensystem] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                    "formal_hecke_eigensystem" with Failure _ -> false)) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hk"))) THEN
  MP_TAC(ISPECL [`M:num`;
    `\n. if coprime(n,M) then Cx(real_of_int(chi_neg_three n)) else Cx(&0)`]
    LT_G3_EPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. prime p /\ ~(p divides M) ==> ~(p divides 3 * M)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p divides 3 \/ p divides M` MP_TAC THENL
     [ASM_SMT_TAC[PRIME_DIVPROD]; ASM_REWRITE_TAC[]] THEN
    ASM_SMT_TAC[DIVIDES_PRIME_PRIME; EQT_ELIM(PRIME_CONV `prime 3`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p = 409)
        ==> ~(ring_of_num (integer_mod_ring 409) p =
              ring_0 (integer_mod_ring 409))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `ring_of_num (integer_mod_ring 409) p =
                 ring_0 (integer_mod_ring 409)` THEN
    REWRITE_TAC[INTEGER_MOD_RING_OF_NUM; INTEGER_MOD_RING; INT_REM_EQ_0;
                GSYM num_divides] THEN
    ASM_SMT_TAC[DIVIDES_PRIME_PRIME; EQT_ELIM(PRIME_CONV `prime 409`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:(B#num)ring`; `integer_mod_ring 409`]
    LT_RESIDUAL_DS_OF_EIGENFORM_GALOIS_REP) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`M:num`;
    `\n. if coprime(n,M) then Cx(real_of_int(chi_neg_three n)) else Cx(&0)`;
    `g:complex->complex`;
    `ring_carrier(subring_generated complex_ring
       {cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &24))})`;
    `ph:complex->int`]) THEN
  CONV_TAC(REDEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBRING_SUBRING_GENERATED;
      SUBRING_GENERATED_BY_SUBRING_GENERATED; FIELD_INTEGER_MOD_RING;
      FINITE_INTEGER_MOD_RING; EQT_ELIM(PRIME_CONV `prime 409`); ARITH_EQ]
        THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [REMOVE_THEN "hk" (MP_TAC o SPEC `p:num`) THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      SUBGOAL_THEN `~((p:num) IN t0)` ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `r:(B#num->B#num)->int^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rp")))] THEN
  EXISTS_TAC `r:(B#num->B#num)->int^2^2` THEN
  EXISTS_TAC `{p | p divides M} UNION {409} UNION s` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_DIVISORS; FINITE_SING] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_SING; NOT_IN_EMPTY;
              DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  USE_THEN "rp" (MP_TAC o SPEC `p:num`) THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

let LT_PINNING_OF_WEIGHT_ONE_FORM = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     let Q0 = subfield_generated L {} in
     let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
     number_field L /\ galois_extension(Q0,L) I /\
     group_isomorphism
       (galois_group(Q0,L) I,general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     hecke_eigensystem Q0 complex_ring (N,a,b) /\
     (?M f B. ~(M = 0) /\ 3 divides M /\
              cusp_form_char 1 M
                (\n. Cx(real_of_int(chi_neg_three n))) f /\
              ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\ FINITE B /\
              !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                    ==> qcoefficient (&1) f (p * n) +
                        Cx(real_of_int(chi_neg_three p)) *
                        (if p divides n then qcoefficient (&1) f (n DIV p)
                         else Cx(&0)) =
                        a(lt_rat_prime L p) * qcoefficient (&1) f n) /\
     (?s. FINITE s /\
          !p. prime p /\ ~(p IN s)
              ==> b(lt_rat_prime L p) = Cx(real_of_int(chi_neg_three p))) /\
     agrees_away_from_finite K6
       (formal_base_change (Q0,K6) I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?c t.
           (c = (\v. Cx(&1)) \/ c = (\v. lt_iota(lt_chi3_weight L v))) /\
           FINITE t /\
           !l Q. prime l /\ ~(l IN t) /\
                 prime_ideal (ring_of_integers L) Q /\ ring_of_num L l IN Q /\
                 FINITE(ring_carrier(quotient_ring (ring_of_integers L) Q))
                 ==> ?M. M IN lt_lift_closure /\
                         ring_matrix_map lt_red M =
                         e(frobenius_element(Q0,L) I (ring_of_integers L) Q)
                           /\
                         c(lt_rat_prime L l) * a(lt_rat_prime L l) =
                         lt_iota(ring_matrix_trace (zsqrtd_ring(--(&2))) M) /\
                         b(lt_rat_prime L l) =
                         lt_iota(ring_matrix_det (zsqrtd_ring(--(&2))) M)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_G5_QBAR_EMBED) THEN
  DISCH_THEN(X_CHOOSE_THEN `qb:(B#num)ring`
   (X_CHOOSE_THEN `j:B->B#num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:(B#num)ring`; `j:B->B#num`]
    LT_G5_RESTRICT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `res:(B#num->B#num)->(B->B)`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> ASSUME_TAC th THEN
                X_CHOOSE_THEN `B0:B->bool` STRIP_ASSUME_TAC th)))) THEN
  MP_TAC LT_G1_HOM THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:complex->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N:B->bool`;
                 `a:(B->bool)->complex`; `b:(B->bool)->complex`]
    LT_G9_T0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`L:B ring`; `qb:(B#num)ring`; `a:(B->bool)->complex`;
    `b:(B->bool)->complex`; `ph:complex->int`; `t0:num->bool`]
   LTWF_G3_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r1:(B#num->B#num)->int^2^2`
   (X_CHOOSE_THEN `S1:num->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [residual_galois_rep])
    THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qb:(B#num)ring`; `j:B->B#num`;
    `res:(B#num->B#num)->(B->B)`; `e:(B->B)->int^2^2`; `N:B->bool`;
    `a:(B->bool)->complex`; `b:(B->bool)->complex`;
    `r1:(B#num->B#num)->int^2^2`; `ph:complex->int`; `S1:num->bool`]
   LT_G4_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qb:(B#num)ring`; `j:B->B#num`;
    `res:(B#num->B#num)->(B->B)`; `B0:B->bool`; `e:(B->B)->int^2^2`;
    `r1:(B#num->B#num)->int^2^2`; `ph:complex->int`]
   LT_G7_USE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eps:int`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qb:(B#num)ring`; `res:(B#num->B#num)->(B->B)`;
    `e:(B->B)->int^2^2`; `r1:(B#num->B#num)->int^2^2`; `ph:complex->int`;
    `eps:int`] LT_G9_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LT_G5_UNRAMIFIED_COFINITE) THEN
  DISCH_THEN(X_CHOOSE_THEN `tU:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`; `N:B->bool`;
                 `a:(B->bool)->complex`; `b:(B->bool)->complex`]
    LT_G4_AP_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tA:num->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `if eps = ring_1(integer_mod_ring 409) then (\v:B->bool. Cx(&1))
    else (\v. lt_iota(lt_chi3_weight (L:B ring) v))` THEN
  EXISTS_TAC `tA UNION tU UNION S1 UNION {3}` THEN
  REWRITE_TAC[FINITE_UNION; FINITE_SING; IN_UNION; IN_SING; NOT_IN_EMPTY;
              DE_MORGAN_THM]
    THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `Q:B->bool`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ramification_index (integer_ring,ring_of_integers L) (ring_of_int L)
      (Q:B->bool) = 1`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `Q:B->bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:complex`
   (X_CHOOSE_THEN `w2:complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`L:B ring`; `qb:(B#num)ring`; `j:B->B#num`; `l:num`;
                 `Q:B->bool`] LT_G5_FROB_LIFT_EMBED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B#num->bool` (X_CHOOSE_THEN `m:B#num->bool`
   (X_CHOOSE_THEN `g:B#num->B#num` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`l:num`; `v:B#num->bool`; `m:B#num->bool`; `g:B#num->B#num`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3)
      ((e:(B->B)->int^2^2)
        (frobenius_element(subfield_generated L {},L) I
          (ring_of_integers L) Q)) =
    ring_of_num (integer_mod_ring 3) l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `lt_det_dictionary_row (L:B ring) e` THEN
    REWRITE_TAC[lt_det_dictionary_row] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_G9_UNRAM_INERTIA THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `Q:B->bool`; `l:num`;
                 `ring_of_num (integer_mod_ring 3) l`] LT_G8_CHI3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `qb:(B#num)ring`; `j:B->B#num`;
    `res:(B#num->B#num)->(B->B)`; `e:(B->B)->int^2^2`;
    `a:(B->bool)->complex`; `b:(B->bool)->complex`;
    `r1:(B#num->B#num)->int^2^2`; `ph:complex->int`; `eps:int`; `l:num`;
    `Q:B->bool`; `v:B#num->bool`; `m:B#num->bool`; `g:B#num->B#num`;
    `w1:complex`; `w2:complex`] LT_G9_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `eps = ring_1(integer_mod_ring 409)` THEN
  ASM_REWRITE_TAC[COND_ID] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `lt_lift_of((e:(B->B)->int^2^2)
      (frobenius_element(subfield_generated L {},L) I
         (ring_of_integers L) Q))` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The classical pair, pinned. LTWF_FORM_PAIR_PINNED is the counterpart of   *)
(* LTWA_DESCENT_PAIR_PINNED (FLT/ltwt1assembly.ml): the member c = 1 is      *)
(* hypothesis 2 of LT_PINNING_OF_WEIGHT_ONE_FORM, and the member with the    *)
(* twist that the pinning theorem names has eigenvalues al l = lt_iota(tr M) *)
(* at almost all primes l, M the element of lt_lift_closure over e(Frobenius *)
(* at Q), Q over l.                                                          *)
(* ------------------------------------------------------------------------- *)

let LTWF_FORM_PAIR_PINNED =
  let th_pin = CONV_RULE(TOP_DEPTH_CONV let_CONV)
                 LT_PINNING_OF_WEIGHT_ONE_FORM in
  let pick_tac cc al =
    FIRST_X_ASSUM(MP_TAC o SPEC cc) THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M0:num`
     (X_CHOOSE_THEN `f0:complex->complex`
       (X_CHOOSE_THEN `B0:num->bool` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [al; `M0:num`; `f0:complex->complex`; `B0:num->bool`; `t:num->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `Q:A->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `Q:A->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LTWA_CHI3_WEIGHT_RAT_PRIME; LTWA_IOTA_REAL] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:(int#int)^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (ASSUME_TAC o CONJUNCT1)))) THEN
    EXISTS_TAC `M:(int#int)^2^2` THEN ASM_SIMP_TAC[] in
  prove
   (`!(L:A ring) (e:(A->A)->int^2^2) (N:A->bool) a b.
       let Q0 = subfield_generated L {} in
       let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
       number_field L /\ galois_extension(Q0,L) I /\
       group_isomorphism
         (galois_group(Q0,L) I,general_linear_group(integer_mod_ring 3)) e /\
       lt_det_dictionary_row L e /\
       hecke_eigensystem Q0 complex_ring (N,a,b) /\
       agrees_away_from_finite K6
         (formal_base_change (Q0,K6) I complex_ring (N,a,b))
         (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e))) /\
       (?s. FINITE s /\
            !p. prime p /\ ~(p IN s)
                ==> b(lt_rat_prime L p) = Cx(real_of_int(chi_neg_three p))) /\
       (!c. c = (\p:num. Cx(&1)) \/
            c = (\p. Cx(real_of_int(chi_neg_three p)))
            ==> ?M f B.
                  ~(M = 0) /\ 3 divides M /\
                  cusp_form_char 1 M
                    (\n. Cx(real_of_int(chi_neg_three n))) f /\
                  ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\ FINITE B /\
                  !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                        ==> qcoefficient (&1) f (p * n) +
                            Cx(real_of_int(chi_neg_three p)) *
                            (if p divides n then qcoefficient (&1) f (n DIV p)
                             else Cx(&0)) =
                            (c p * a(lt_rat_prime L p)) *
                                qcoefficient (&1) f n)
       ==> ?(al:num->complex) M f B t.
             ~(M = 0) /\ 3 divides M /\
             cusp_form_char 1 M (\n. Cx(real_of_int(chi_neg_three n))) f /\
             ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\ FINITE B /\
             (!p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                    ==> qcoefficient (&1) f (p * n) +
                        Cx(real_of_int(chi_neg_three p)) *
                        (if p divides n then qcoefficient (&1) f (n DIV p)
                         else Cx(&0)) =
                        al p * qcoefficient (&1) f n) /\
             FINITE t /\
             !l Q. prime l /\ ~(l IN t) /\
                   prime_ideal (ring_of_integers L) Q /\
                   ring_of_num L l IN Q /\
                   FINITE(ring_carrier
                           (quotient_ring (ring_of_integers L) Q))
                   ==> ?M1. M1 IN lt_lift_closure /\
                            ring_matrix_map lt_red M1 =
                            e(frobenius_element(Q0,L) I
                                (ring_of_integers L) Q) /\
                            al l =
                            lt_iota(ring_matrix_trace
                                      (zsqrtd_ring(--(&2))) M1)`,
    REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`;
      `a:(A->bool)->complex`; `b:(A->bool)->complex`]
     th_pin) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `\p:num. Cx(&1)`) THEN
      REWRITE_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':(A->bool)->complex`
     (X_CHOOSE_THEN `t:num->bool`
       (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))) THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [pick_tac `\p:num. Cx(&1)`
        `\p:num. Cx(&1) * (a:(A->bool)->complex)(lt_rat_prime (L:A ring) p)`;
      pick_tac `\p:num. Cx(real_of_int(chi_neg_three p))`
        `\p:num. Cx(real_of_int(chi_neg_three p)) *
                 (a:(A->bool)->complex)(lt_rat_prime (L:A ring) p)`]);;

(* ------------------------------------------------------------------------- *)
(* The weight one form of Langlands and Tunnell. The classical pair          *)
(* lt_weight_one_form_pair L e holds for all L, e (the local lemma pair,     *)
(* from the descent); with it the proof is that of LT_WT1_OF_DESCENT_PAIR,   *)
(* with LTWF_FORM_PAIR_PINNED and LTWF_ZSQRTD_FORM_OF_WEIGHT_ONE_FORM in     *)
(* place of LTWA_DESCENT_PAIR_PINNED and                                     *)
(* LTWA_WEIGHT_ONE_FORM_OF_REALIZATION.                                      *)
(* ------------------------------------------------------------------------- *)

let MG_S_LT_WT1 =
  let th_pp = CONV_RULE(TOP_DEPTH_CONV let_CONV) LTWF_FORM_PAIR_PINNED in
  let pair = prove
   (`!(L:A ring) (e:(A->A)->int^2^2).
        number_field L /\
        galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
          (galois_group(subfield_generated L {},L) I,
           general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> lt_weight_one_form_pair L e`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC LT_WEIGHT_ONE_FORM_PAIR_OF_DESCENT_STAR THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LT_DESCENT_STAR THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2).
           qbar_setting k /\
           residual_galois_rep (subfield_generated k {},k) I
             (integer_mod_ring 3) rho /\
           IMAGE rho (group_carrier
                       (galois_group(subfield_generated k {},k) I)) =
           group_carrier(general_linear_group(integer_mod_ring 3)) /\
           (!g. g IN group_carrier
                       (galois_group(subfield_generated k {},k) I)
                ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                    cyclotomic_character k 3 g) /\
           group_homomorphism
             (general_linear_group(integer_mod_ring 3),
              general_linear_group(zsqrtd_ring(--(&2)))) psi /\
           (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
                ==> ring_matrix_map lt_red (psi g) = g)
           ==> ?N b. ~(N = 0) /\
                     formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
                       (\l. if l divides N then (&0,&0)
                            else (chi_neg_three l,&0)) b /\
                     weight_one_chi3_realized N b /\
                     !p v m g.
                       prime p /\ ~(p divides 3 * N) /\
                       valuation_lies_over k (v,m) p /\
                       is_frobenius_at (subfield_generated k {},k) I
                         (v,m) p g
                       ==> b p = ring_matrix_trace (zsqrtd_ring(--(&2)))
                                   (psi(rho g))`,
    MP_TAC pair THEN
    PURE_REWRITE_TAC[lt_weight_one_form_pair] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(LABEL_TAC "pair") THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`] LT_TOWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:A ring`
     (X_CHOOSE_THEN `e:(A->A)->int^2^2` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `rho:(A->A)->int^2^2`; `L:A ring`; `e:(A->A)->int^2^2`]
     LTWA_DET_DICTIONARY_ROW) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    USE_THEN "pair" (MP_TAC o SPECL [`L:A ring`; `e:(A->A)->int^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:A->bool`
     (X_CHOOSE_THEN `a:(A->bool)->complex`
       (X_CHOOSE_THEN `b:(A->bool)->complex` (LABEL_TAC "nab")))) THEN
    MP_TAC(SPECL
     [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`;
      `a:(A->bool)->complex`; `b:(A->bool)->complex`]
     th_pp) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `al:num->complex`
     (X_CHOOSE_THEN `M0:num`
       (X_CHOOSE_THEN `f0:complex->complex`
         (X_CHOOSE_THEN `B0:num->bool`
           (X_CHOOSE_THEN `t:num->bool`
             (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                   (CONJUNCTS_THEN2 ASSUME_TAC
                     (LABEL_TAC "pin"))))))))))))) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `tu:num->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "unr")) o
      MATCH_MP LT_G5_UNRAMIFIED_COFINITE) THEN
    MP_TAC(SPECL
     [`M0:num`; `f0:complex->complex`; `B0:num->bool`; `al:num->complex`;
      `(t:num->bool) UNION tu`] LTWF_ZSQRTD_FORM_OF_WEIGHT_ONE_FORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
      X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`L:A ring`; `l:num`]
        NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `Q:A->bool` STRIP_ASSUME_TAC) THEN
      USE_THEN "pin" (MP_TAC o SPECL [`l:num`; `Q:A->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `M1:(int#int)^2^2` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `g:complex->complex`
     (X_CHOOSE_THEN `c:num->int#int` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `c:num->int#int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[weight_one_chi3_realized] THEN
      MAP_EVERY EXISTS_TAC [`lt_iota`; `g:complex->complex`] THEN
      ASM_REWRITE_TAC[LTWA_IOTA_RING_HOMOMORPHISM];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~((p:num) IN t) /\ ~(p IN tu)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~((p:num) divides 3 * M)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[IN_UNION; PRIME_IMP_NZ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `L:A ring`; `p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]
     LTWA_FROBENIUS_RESTRICTION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      USE_THEN "unr" (MATCH_MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:A->A) IN group_carrier
                   (galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated k {},k) I (v,m) p (f:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(rho:(A->A)->int^2^2) f IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
    ASSUME_TAC THENL
     [UNDISCH_THEN
       `IMAGE (rho:(A->A)->int^2^2)
          (group_carrier(galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3))`
       (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "pin" (MP_TAC o SPECL
     [`p:num`; `m INTER ring_carrier(ring_of_integers (L:A ring))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M1:(int#int)^2^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(c:num->int#int) p =
      ring_matrix_trace (zsqrtd_ring(--(&2))) (M1:(int#int)^2^2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LTWA_IOTA_INJ] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`psi:int^2^2->(int#int)^2^2`; `(rho:(A->A)->int^2^2) f`]
     LT_SECTION_TRACE_LIFT_OF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC LT_RED_INJ_LIFT_CLOSURE THEN
    MP_TAC(SPEC `(rho:(A->A)->int^2^2) f` LT_LIFT_OF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(rho:(A->A)->int^2^2) f =
      e(\x. if x IN ring_carrier L then f x else x)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The newform of Langlands and Tunnell for a representation rho onto        *)
(* GL2(F_3) with the cyclotomic determinant and a section psi: a normalized  *)
(* newform f1 of a level N1 divisible by 3 with the character chi_-3, the    *)
(* traces of the lift at the Frobenius elements, and the tame levels.        *)
(* ------------------------------------------------------------------------- *)

let mgsl_newform_data_tm =
 `!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2).
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi g) = g)
        ==> ?(iota:int#int->complex) N1 f1.
              ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
              ~(N1 = 0) /\ 3 divides N1 /\
              dirichlet_character N1 (mgs_chi3 N1) /\
              normnew_char N1 1 (mgs_chi3 N1) f1 /\
              cusp_form 1 (congruence_subgroup_1 N1) f1 /\
              qcoefficient (&1) f1 1 = Cx(&1) /\
              (!p v m s n.
                 prime p /\ ~(p divides N1) /\
                 valuation_lies_over k (v,m) p /\
                 is_frobenius_at (subfield_generated k {},k) I
                   (v,m) p s
                 ==> qcoefficient (&1) f1 p =
                     ring_matrix_trace complex_ring
                       (ring_matrix_map iota (psi(rho s))) /\
                     qcoefficient (&1) f1 (p * n) +
                     ring_matrix_det complex_ring
                       (ring_matrix_map iota (psi(rho s))) *
                     (if p divides n then qcoefficient (&1) f1 (n DIV p)
                      else Cx(&0)) =
                     qcoefficient (&1) f1 p * qcoefficient (&1) f1 n) /\
              (!l n. prime l /\ l divides N1
                     ==> qcoefficient (&1) f1 (l * n) =
                         qcoefficient (&1) f1 l * qcoefficient (&1) f1 n) /\
              (!l v m.
                 prime l /\ valuation_lies_over k (v,m) l /\
                 coprime(CARD(IMAGE (\t. ring_matrix_map iota (psi(rho t)))
                          (group_carrier
                            (inertia_group
                               (subfield_generated k {},k) I
                               (subring_generated k v) m))),l)
                 ==> (!e. l EXP e divides N1 <=>
                          e + ds_invariants_dim complex_ring
                                (inertia_group
                                   (subfield_generated k {},k) I
                                   (subring_generated k v) m)
                                (\t. ring_matrix_map iota (psi(rho t)))
                          <= 2) /\
                     (!s. is_frobenius_at
                            (subfield_generated k {},k) I (v,m) l s
                          ==> (!x. x IN ds_invariants complex_ring
                                         (inertia_group
                                            (subfield_generated k {},k) I
                                            (subring_generated k v) m)
                                         (\t. ring_matrix_map iota
                                                (psi(rho t)))
                                   ==> matrix_action complex_ring
                                         (\t. ring_matrix_map iota
                                                (psi(rho t))) s x IN
                                       ds_invariants complex_ring
                                         (inertia_group
                                            (subfield_generated k {},k) I
                                            (subring_generated k v) m)
                                         (\t. ring_matrix_map iota
                                                (psi(rho t)))) /\
                              qcoefficient (&1) f1 l =
                              ds_invariants_trace complex_ring
                                (inertia_group
                                   (subfield_generated k {},k) I
                                   (subring_generated k v) m)
                                (\t. ring_matrix_map iota (psi(rho t))) s))`;;
let MGSL_NEWFORM_DATA = prove
 (mgsl_newform_data_tm,
  MP_TAC MG_S_LT_WT1 THEN
  DISCH_THEN(fun wt1 ->
    let dst = MG_S_DS_TAME_NEW in
    MAP_EVERY X_GEN_TAC [`k:A ring`; `rho:(A->A)->int^2^2`;
                         `psi:int^2^2->(int#int)^2^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qb") (CONJUNCTS_THEN2
     (LABEL_TAC "res") (CONJUNCTS_THEN2 (LABEL_TAC "surj") (CONJUNCTS_THEN2
     (LABEL_TAC "det") (CONJUNCTS_THEN2 (LABEL_TAC "psih")
     (LABEL_TAC "sec")))))) THEN
    SUBGOAL_THEN
     `group_homomorphism
       (galois_group(subfield_generated k {},(k:A ring)) I,
        general_linear_group(integer_mod_ring 3)) (rho:(A->A)->int^2^2)`
     (LABEL_TAC "rhoh") THENL
     [USE_THEN "res" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [residual_galois_rep]);
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
                  `psi:int^2^2->(int#int)^2^2`] wt1) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N0:num` (X_CHOOSE_THEN `b0:num->int#int`
     (CONJUNCTS_THEN2 (LABEL_TAC "n0nz") (CONJUNCTS_THEN2 (LABEL_TAC "fh0")
     (CONJUNCTS_THEN2 (LABEL_TAC "rz0") (LABEL_TAC "frob0")))))) THEN
    REMOVE_THEN "rz0" (MP_TAC o
      GEN_REWRITE_RULE I [weight_one_chi3_realized]) THEN
    DISCH_THEN(X_CHOOSE_THEN `iota:int#int->complex`
     (X_CHOOSE_THEN `f0:complex->complex` (CONJUNCTS_THEN2 (LABEL_TAC "iota")
     (CONJUNCTS_THEN2 (LABEL_TAC "cf0") (LABEL_TAC "q0"))))) THEN
    MP_TAC(SPECL [`N0:num`; `3 * (N0:num)`; `1:num`; `f0:complex->complex`]
      GAMMA1_DEPLETION) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[LE_REFL; MULT_EQ_0; ARITH_EQ] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "qf"))) THEN
    MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N0:num`;
      `b0:num->int#int`; `f0:complex->complex`; `f:complex->complex`]
     LT_DS_TAME_INPUT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "q1")
     (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "ml"))) THEN
    MP_TAC(SPECL
     [`k:A ring`; `rho:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`;
      `iota:int#int->complex`;
      `(N0:num) * (3 * N0) EXP 2`; `f:complex->complex`] dst) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ; DE_MORGAN_THM;
                  ASSUME `~((N0:num) = 0)`];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `N1:num` (X_CHOOSE_THEN `eps:num->complex`
     (X_CHOOSE_THEN `f1:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "n1nz") (CONJUNCTS_THEN2 (LABEL_TAC "epsc")
     (CONJUNCTS_THEN2 (LABEL_TAC "new") (CONJUNCTS_THEN2 (LABEL_TAC "cf1")
     (CONJUNCTS_THEN2 (LABEL_TAC "q11") (CONJUNCTS_THEN2 (LABEL_TAC "hk1")
     (CONJUNCTS_THEN2 (LABEL_TAC "ml1") (CONJUNCTS_THEN2 (LABEL_TAC "ds1")
     (LABEL_TAC "epsd")))))))))))) THEN
    MP_TAC(SPECL [`N1:num`; `eps:num->complex`] MGSL_CHAR_CHI3) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "n1nz" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "epsc" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(p = 3) /\ ~(p divides N1)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN DISCH_TAC THEN
        UNDISCH_TAC `~(p divides 3 * N1)` THEN REWRITE_TAC[] THENL
         [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC DIVIDES_RMUL THEN
          REWRITE_TAC[DIVIDES_REFL];
          MATCH_MP_TAC DIVIDES_LMUL THEN FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
        (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC))) THEN
      USE_THEN "epsd" (MP_TAC o SPECL
       [`p:num`; `v:A->bool`; `m:A->bool`; `s:A->A`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
        `psi:int^2^2->(int#int)^2^2`; `p:num`; `v:A->bool`; `m:A->bool`;
        `s:A->A`] LT_DET_LIFT_CHI3) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sG") (LABEL_TAC "dchi")) THEN
      MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
        `(rho:(A->A)->int^2^2) s`] LT_LIFTC_TRACE_DET) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "iota" ACCEPT_TAC; USE_THEN "psih" ACCEPT_TAC;
          USE_THEN "rhoh" (MP_TAC o CONJUNCT1 o
            GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN MATCH_MP_TAC THEN USE_THEN "sG" ACCEPT_TAC];
        DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
      USE_THEN "dchi" SUBST1_TAC THEN
      USE_THEN "iota" (fun th ->
        REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th]);
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "3n1") SUBST_ALL_TAC)] THEN
    MAP_EVERY EXISTS_TAC
     [`iota:int#int->complex`; `N1:num`; `f1:complex->complex`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* The data of Langlands and Tunnell for a semistable curve whose            *)
(* representation on the 3-torsion points is irreducible. The level is N1    *)
(* (with h = f1) when an inertia group at 3 fixes a nonzero 3-torsion point, *)
(* and 3 N1 (with h the depletion of f1 at 3) otherwise.                     *)
(* ------------------------------------------------------------------------- *)

let MG_S_LT_DATA = prove
 (`!(k:A ring) w.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
     ec_semistable_model w /\ ec_mod_rep_irreducible k w 3
     ==> ?rb psi iota N1 f1 N b h. mgs_lt_data k w rb psi iota N1 f1 N b h`,
  MP_TAC(PURE_REWRITE_RULE[lt_e3_rep_hyp] LT_E3_REP) THEN
  DISCH_THEN(fun e3 ->
    let nfd = MGSL_NEWFORM_DATA in
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qb") (CONJUNCTS_THEN2
     (LABEL_TAC "disc") (CONJUNCTS_THEN2 (LABEL_TAC "ss")
     (LABEL_TAC "irr")))) THEN
    MP_TAC(SPECL [`k:A ring`; `(A1,A2,A3,A4,A6):int#int#int#int#int`] e3) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `rb:(A->A)->int^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "res") (CONJUNCTS_THEN2 (LABEL_TAC "surj")
     (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "tr"))))) THEN
    X_CHOOSE_THEN `psi:int^2^2->(int#int)^2^2`
     (CONJUNCTS_THEN2 (LABEL_TAC "psih") (CONJUNCTS_THEN2 (LABEL_TAC "sec")
       (K ALL_TAC))) LT_LIFT_SECTION_EXISTS THEN
    MP_TAC(SPECL [`k:A ring`; `rb:(A->A)->int^2^2`;
                  `psi:int^2^2->(int#int)^2^2`] nfd) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `iota:int#int->complex`
     (X_CHOOSE_THEN `N1:num` (X_CHOOSE_THEN `f1:complex->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "iota") (CONJUNCTS_THEN2 (LABEL_TAC "n1nz")
     (CONJUNCTS_THEN2 (LABEL_TAC "3n1") (CONJUNCTS_THEN2 (LABEL_TAC "chic")
     (CONJUNCTS_THEN2 (LABEL_TAC "new") (CONJUNCTS_THEN2 (LABEL_TAC "cf1")
     (CONJUNCTS_THEN2 (LABEL_TAC "q11") (CONJUNCTS_THEN2 (LABEL_TAC "hk1")
     (CONJUNCTS_THEN2 (LABEL_TAC "ml1") (LABEL_TAC "ds1"))))))))))))) THEN
    SUBGOAL_THEN
     `group_homomorphism
       (galois_group(subfield_generated k {},(k:A ring)) I,
        general_linear_group(integer_mod_ring 3)) (rb:(A->A)->int^2^2)`
     (LABEL_TAC "rbh") THENL
     [USE_THEN "res" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [residual_galois_rep]);
      ALL_TAC] THEN
    MP_TAC(SPECL [`k:A ring`; `(A1,A2,A3,A4,A6):int#int#int#int#int`;
                  `rb:(A->A)->int^2^2`] MGSL_E3_TAME) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "tame") THEN
    SUBGOAL_THEN `cusp_form_char 1 N1 (mgs_chi3 N1) f1` (LABEL_TAC "cfc")
    THENL
     [USE_THEN "new" (MP_TAC o GEN_REWRITE_RULE I [normnew_char]) THEN
      REWRITE_TAC[newform_char; IN_NEWSPACE_CHAR] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT1 o CONJUNCT1);
      ALL_TAC] THEN
    MP_TAC(SPECL [`N1:num`; `mgs_chi3 N1`; `f1:complex->complex`]
      MGSL_NORMNEW_CHAR_HECKE_NEWFORMS) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "hn") THEN
    SUBGOAL_THEN
     `group_homomorphism
       (galois_group(subfield_generated k {},(k:A ring)) I,
        general_linear_group complex_ring)
       (\t. ring_matrix_map (iota:int#int->complex)
        ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t)))`
     (LABEL_TAC "rh") THENL
     [MATCH_MP_TAC LT_LIFTC_HOMOMORPHISM THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q (v:A->bool) (m:A->bool).
        prime q /\ ~(q = 3) /\ valuation_lies_over (k:A ring) (v,m) q
        ==> coprime(CARD(IMAGE (\t. ring_matrix_map (iota:int#int->complex)
              ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t)))
             (group_carrier(inertia_group (subfield_generated k {},k)
                I (subring_generated k v) m))),q)`
     (LABEL_TAC "cpr") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_INERTIA_CARD_LIFT THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      USE_THEN "tame" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!q. prime q /\ ~(q = 3)
          ==> (q divides N1 <=>
               ~galois_rep_unramified_at
                  (subfield_generated k {},(k:A ring)) I
                  (general_linear_group (integer_mod_ring 3))
                  (rb:(A->A)->int^2^2) q) /\
              (q divides N1
               ==> q EXP 2 divides N1 /\ ~(q EXP 3 divides N1))`
     (LABEL_TAC "it2") THENL
     [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC MGSL_LEVEL_AT_Q THEN
      MAP_EVERY EXISTS_TAC
       [`(A1,A2,A3,A4,A6):int#int#int#int#int`;
        `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REPEAT STRIP_TAC THEN USE_THEN "tame" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN
        USE_THEN "ds1" (MP_TAC o SPECL [`q:num`; `v:A->bool`; `m:A->bool`])
        THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISCH_THEN(MATCH_ACCEPT_TAC o CONJUNCT1)]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. prime l /\ l divides N1 /\ ~(l = 3)
          ==> qcoefficient (&1) (f1:complex->complex) l = Cx(&0)`
     (LABEL_TAC "lvl0") THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`;
        `\t. ring_matrix_map (iota:int#int->complex)
          ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t))`;
        `N1:num`; `f1:complex->complex`; `l:num`] LT_TAME_LEVEL_FACTS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        REPEAT STRIP_TAC THEN USE_THEN "cpr" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "it2" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?M (h:complex->complex) (cf:num->complex).
        (M = 1 /\ (?x. qcoefficient (&1) (f1:complex->complex) 3 =
                       (iota:int#int->complex) x) \/ M = 3) /\
        cusp_form 1 (congruence_subgroup_1 (N1 * M)) h /\
        (!n. qcoefficient (&1) h n =
             if coprime(n,M) then qcoefficient (&1) f1 n else Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> h z = vsum {d | d divides M} (\d. cf d * f1(Cx(&d) * z))) /\
        (3 EXP 2 divides N1 * M
         ==> ec_no_inertia_fixed_torsion (k:A ring) (A1,A2,A3,A4,A6) 3)`
    MP_TAC THENL
     [ASM_CASES_TAC
       `?(v:A->bool) (m:A->bool) (x:(A#A)option).
          valuation_lies_over (k:A ring) (v,m) 3 /\
          x IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                        ring_of_int k A3,ring_of_int k A4,
                        ring_of_int k A6) 3 /\
          ~(x = NONE) /\
          (!g. g IN group_carrier
                      (inertia_group
                         (subfield_generated k {},k) I
                         (subring_generated k v) m)
               ==> ec_map g x = x)` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `v3:A->bool` (X_CHOOSE_THEN `m3:A->bool`
          (X_CHOOSE_THEN `x:(A#A)option` STRIP_ASSUME_TAC))) THEN
        MP_TAC(SPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                      `A6:int`; `rb:(A->A)->int^2^2`; `v3:A->bool`;
                      `m3:A->bool`; `x:(A#A)option`] MGSL_E3_TWO) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
        MP_TAC(SPECL [`k:A ring`; `rb:(A->A)->int^2^2`;
          `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
          `f1:complex->complex`; `v3:A->bool`; `m3:A->bool`]
          MGSL_LEVEL_AT_THREE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q3pm"))) THEN
        MAP_EVERY EXISTS_TAC
         [`1`; `f1:complex->complex`; `\d:num. Cx(&1)`] THEN
        REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; COPRIME_1; DIVIDES_ONE;
                    SING_GSPEC; VSUM_SING; COMPLEX_MUL_LID] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "q3pm" (DISJ_CASES_THEN SUBST1_TAC) THENL
           [EXISTS_TAC `(&1:int,&0:int)`;
            EXISTS_TAC `(--(&1):int,&0:int)`] THEN
          USE_THEN "iota" (fun th ->
            REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th]) THEN
          REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG];
          USE_THEN "cf1" ACCEPT_TAC;
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]];
        MP_TAC(SPECL [`N1:num`; `mgs_chi3 N1`; `f1:complex->complex`]
          MGSL_DEPLETE_THREE) THEN
        ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          GEN_TAC THEN USE_THEN "ml1" MATCH_MP_TAC THEN
          REWRITE_TAC[PRIME_3] THEN USE_THEN "3n1" ACCEPT_TAC;
          STRIP_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`3`;
          `\z. (f1:complex->complex) z -
               qcoefficient (&1) f1 3 * f1(Cx(&3) * z)`;
          `\d:num. if d = 1 then Cx(&1)
                   else --(qcoefficient (&1) (f1:complex->complex) 3)`] THEN
        REWRITE_TAC[ARITH_EQ] THEN
        SUBGOAL_THEN `N1 * 3 = 3 * N1` SUBST1_TAC THENL
         [ARITH_TAC; ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          SUBGOAL_THEN `{d | d divides 3} = {1,3}` SUBST1_TAC THENL
           [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
            X_GEN_TAC `d:num` THEN EQ_TAC THENL
             [MP_TAC PRIME_3 THEN REWRITE_TAC[prime] THEN MESON_TAC[];
              STRIP_TAC THEN ASM_REWRITE_TAC[DIVIDES_1; DIVIDES_REFL]];
            ALL_TAC] THEN
          GEN_TAC THEN DISCH_TAC THEN
          SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
          REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; ARITH_EQ; COMPLEX_VEC_0;
                      COMPLEX_MUL_LID] THEN
          CONV_TAC COMPLEX_RING;
          DISCH_THEN(K ALL_TAC) THEN
          REWRITE_TAC[ec_no_inertia_fixed_torsion] THEN
          REPEAT STRIP_TAC THEN ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `h:complex->complex`
     (X_CHOOSE_THEN `cf:num->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "mc") (CONJUNCTS_THEN2 (LABEL_TAC "ch")
     (CONJUNCTS_THEN2 (LABEL_TAC "qh") (CONJUNCTS_THEN2 (LABEL_TAC "sum")
     (LABEL_TAC "nin")))))))) THEN
    MP_TAC(SPECL [`k:A ring`; `rb:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`; `N1:num`;
      `f1:complex->complex`; `M:num`; `h:complex->complex`]
      MGSL_COEFF_DATA) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->int#int`
     (CONJUNCTS_THEN2 (LABEL_TAC "fb") (CONJUNCTS_THEN2 (LABEL_TAC "qb1")
       (LABEL_TAC "frb")))) THEN
    MAP_EVERY EXISTS_TAC
     [`rb:(A->A)->int^2^2`; `psi:int^2^2->(int#int)^2^2`;
      `iota:int#int->complex`; `N1:num`; `f1:complex->complex`;
      `N1 * M`; `b:num->int#int`; `h:complex->complex`] THEN
    MATCH_MP_TAC MGSL_LT_DATA_ASSEMBLE THEN
    EXISTS_TAC `cf:num->complex` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [USE_THEN "cfc" (ACCEPT_TAC o REWRITE_RULE[cusp_form_char]);
      MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
      STRIP_TAC THEN
      USE_THEN "hk1" (MP_TAC o SPECL
       [`p:num`; `v:A->bool`; `m:A->bool`; `sg:A->A`; `0`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      USE_THEN "mc" (DISJ_CASES_THEN2 (SUBST1_TAC o CONJUNCT1) SUBST1_TAC)
      THEN REWRITE_TAC[ARITH_EQ];
      USE_THEN "mc" (DISJ_CASES_THEN2 (SUBST1_TAC o CONJUNCT1) SUBST1_TAC)
      THEN MESON_TAC[DIVIDES_ONE; PRIME_1; DIVIDES_PRIME_PRIME; PRIME_3]]));;

the_interface := mg_s_ltjoin_saved_interface;;
type_invention_error := mg_s_ltjoin_saved_tie;;
