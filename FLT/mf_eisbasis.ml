(* ========================================================================= *)
(* The Eisenstein space, part 3: the basis. Let N >= 1, chi a Dirichlet      *)
(* character mod N and k >= 3. The admissible quintuples (eisadm) are the    *)
(* (u,v,t,psi,xi) with u v t dividing N, psi and xi primitive characters mod *)
(* u and v, psi(-1) xi(-1) = (-1)^k and psi xi = chi on the units mod N.     *)
(* There are finitely many of them (FINITE_EISADM), and each gives a dilate  *)
(*   E_i(z) = E_k^{psi,xi}(t z)     (eisdil)                                 *)
(* in M_k(N,chi) (EISDIL_MODULAR_FORM). Every f in M_k(N,chi) has unique     *)
(* coefficients c_i on the admissible quintuples such that f - sum_i c_i E_i *)
(* is a cusp form (EISENSTEIN_SPAN, EISENSTEIN_BASIS), so M_k(N,chi) is the  *)
(* direct sum of the span of the E_i and S_k(N,chi)                          *)
(* (EISENSTEIN_DECOMPOSITION). Uniqueness is the independence modulo cusp    *)
(* forms of mf_eisspace.ml (EISENSTEIN_INDEP_MOD_CUSP). Existence identifies *)
(* the lattice sums of mf_eisconst.ml with combinations of dilates.          *)
(*                                                                           *)
(* Conductors. Every Dirichlet character alpha mod M is induced by a         *)
(* primitive character psi mod some u dividing M                             *)
(* (CHARACTER_PRIMITIVE_INDUCED): u is the least divisor d of M such that    *)
(* alpha is 1 on the units mod M that are 1 mod d, and psi(a) is alpha at a  *)
(* lift of a that is coprime to M (PRIME_IN_RESIDUE_CLASS). The choice       *)
(* primind selects such a pair (u,psi).                                      *)
(*                                                                           *)
(* The coefficient function. For a weight F that is equivariant under        *)
(* Gamma0(N), the q_N-coefficients of the lattice sum L_F are                *)
(*   a(n) = C_k N^-k sum_{d | n} J(n/d,d) d^(k-1)   (n >= 1)                 *)
(* with J = latj (LATSUMCOEFF_LATJ). J is periodic mod N in both variables,  *)
(* J(m,l) = 0 unless N divides m l (LATJ_SUPPORT, by the invariance under    *)
(* T), and J(m d,l d) = chi(d) J(m,l) for d coprime to N (LATJ_DIAG, by a    *)
(* diagonal element of Gamma0(N)).                                           *)
(*                                                                           *)
(* Character expansions. A function h that is periodic mod N is a finite     *)
(* sum, over g dividing N and characters alpha mod N/g, of the coefficients  *)
(* tcoeff times [g | m] alpha(m/g) (TYPE_EXPANSION), and similarly in two    *)
(* variables (TYPE_EXPANSION_2). For J as above the coefficient at           *)
(* (g1,alpha1),(g2,alpha2) vanishes unless N divides g1 g2 (COEFF_SUPPORT),  *)
(* and when it is nonzero alpha1 alpha2 = chi on the units mod N             *)
(* (COEFF_CHAR). Replacing each alpha by the primitive character that        *)
(* induces it, with a Moebius expansion of the coprimality condition         *)
(* (LIFT_MOBIUS, TYPE_FUNCTION_PRIMITIVE), J becomes a finite sum over       *)
(* jindex of multiples of [G1 | m] psi(m/G1) [G2 | l] xi(l/G2)               *)
(* (J_EXPANSION_FLAT). The divisor sum of such a product is                  *)
(* G2^(k-1) [G1 G2 | n] sigma_{psi,xi}(n/(G1 G2)) (DSIGGEN_DILATE_PRODUCT,   *)
(* DSIGGEN_J_EXPANSION). For the terms with nonzero coefficient t = G1 G2/N  *)
(* is a positive integer and the quintuple (u,v,t,psi,xi) is admissible      *)
(* (JCOEFF_ADMISSIBLE, LATJ_INDEX_ADMISSIBLE).                               *)
(*                                                                           *)
(* The identification. So the coefficients of L_F at q^n for n >= 1 agree    *)
(* with those of the corresponding combination of dilates, and the two agree *)
(* on the upper half-plane (LATSUM_EISENSTEIN), since a form in M_k(N,chi)   *)
(* with k >= 1 whose nonconstant coefficients vanish is 0                    *)
(* (MODULAR_FORM_CHAR_CONST_ZERO, MODULAR_FORM_CHAR_QCOEFF_EQ). If chi(-1)   *)
(* is not (-1)^k then M_k(N,chi) = 0 (MODULAR_FORM_CHAR_PARITY). Grouping    *)
(* the terms by quintuples (EISDIL_REGROUP) and the decomposition            *)
(* f = L_F + (cusp form) of mf_eisconst.ml give EISENSTEIN_SPAN.             *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 65 theorems of this file are kept.   *)

needs "FLT/mf_eisconst.ml";;
let mf_eisbasis_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Every Dirichlet character is induced by a primitive character.            *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_LIFT_COPRIME = prove
 (`!M u a. ~(M = 0) /\ ~(u = 0) /\ coprime(a,u)
           ==> ?b. (b == a) (mod u) /\ coprime(b,M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&a:int`; `&u:int`; `M:num`] PRIME_IN_RESIDUE_CLASS) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; GSYM num_coprime; GSYM num_congruent] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC PRIME_GT_COPRIME THEN ASM_REWRITE_TAC[]);;

let CONDUCTOR_WELLDEF = prove
 (`!M alpha u b b'.
        dirichlet_character M alpha /\ u divides M /\
        (!a. coprime(a,M) /\ (a == 1) (mod u) ==> alpha a = Cx(&1)) /\
        coprime(b,M) /\ coprime(b',M) /\ (b == b') (mod u)
        ==> alpha b = alpha b'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `1`; `M:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c:num`) THEN
  SUBGOAL_THEN `(alpha:num->complex)(b' * c) = Cx(&1)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`coprime(b':num,M)`; `(b * c:num == 1) (mod M)`; `(b:num == b') (mod u)`;
      `(u:num) divides M`] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(alpha:num->complex)(b * b' * c)` THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      ONCE_REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID];
    MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(b * c:num == 1) (mod M)` THEN CONV_TAC NUMBER_RULE]);;

let CONDUCTOR_CHAR = prove
 (`!M alpha u.
        ~(M = 0) /\ dirichlet_character M alpha /\ u divides M /\
        (!a. coprime(a,M) /\ (a == 1) (mod u) ==> alpha a = Cx(&1))
        ==> (!a b. coprime(b,M) /\ (b == a) (mod u)
                   ==> (\a. if coprime(a,u)
                            then alpha(@b. (b == a) (mod u) /\ coprime(b,M))
                            else Cx(&0)) a = alpha b) /\
            dirichlet_character u
              (\a. if coprime(a,u)
                   then alpha(@b. (b == a) (mod u) /\ coprime(b,M))
                   else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  ABBREV_TAC
   `chr = \a. if coprime(a,u)
              then (alpha:num->complex)(@b. (b == a) (mod u) /\ coprime(b,M))
              else Cx(&0)` THEN
  SUBGOAL_THEN
   `!a b. coprime(b:num,M) /\ (b == a) (mod u)
          ==> chr a = (alpha:num->complex) b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "chr" THEN
    SUBGOAL_THEN `coprime(a:num,u)` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`coprime(b:num,M)`; `(b:num == a) (mod u)`; `(u:num) divides M`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[]] THEN
    MP_TAC(SPECL [`M:num`; `u:num`; `a:num`] CHARACTER_LIFT_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `b0 = @b. (b == a) (mod u) /\ coprime(b,M)` THEN STRIP_TAC THEN
    MATCH_MP_TAC CONDUCTOR_WELLDEF THEN
    MAP_EVERY EXISTS_TAC [`M:num`; `u:num`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(b0:num == a) (mod u)`; `(b:num == a) (mod u)`] THEN
    CONV_TAC NUMBER_RULE;
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!a. ~coprime(a:num,u) ==> chr a = Cx(&0)` ASSUME_TAC THENL
   [EXPAND_TAC "chr" THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. coprime(a:num,u) ==> ?b. coprime(b,M) /\ (b == a) (mod u)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `u:num`; `a:num`] CHARACTER_LIFT_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[dirichlet_character] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN ASM_CASES_TAC `coprime(n,u)` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(alpha:num->complex) b` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC(ASSUME
       `!a b. coprime(b:num,M) /\ (b == a) (mod u)
              ==> chr a = (alpha:num->complex) b`) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(b:num == n) (mod u)` THEN CONV_TAC NUMBER_RULE;
      SUBGOAL_THEN `~coprime(n + u,u)` ASSUME_TAC THENL
       [UNDISCH_TAC `~coprime(n:num,u)` THEN REWRITE_TAC[CONTRAPOS_THM] THEN
        CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[]]];
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `coprime(n,u)` THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `chr(n:num) = (alpha:num->complex) b` SUBST1_TAC THENL
     [MATCH_MP_TAC(ASSUME
       `!a b. coprime(b:num,M) /\ (b == a) (mod u)
              ==> chr a = (alpha:num->complex) b`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`M:num`; `alpha:num->complex`; `b:num`]
      DIRICHLET_CHARACTER_EQ_0) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    ASM_CASES_TAC `coprime(m * n,u)` THENL
     [SUBGOAL_THEN `coprime(m,u) /\ coprime(n,u)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `coprime(m * n:num,u)` THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      MP_TAC(MATCH_MP (ASSUME
       `!a. coprime(a:num,u) ==> ?b. coprime(b,M) /\ (b == a) (mod u)`)
       (ASSUME `coprime(m:num,u)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `bm:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(MATCH_MP (ASSUME
       `!a. coprime(a:num,u) ==> ?b. coprime(b,M) /\ (b == a) (mod u)`)
       (ASSUME `coprime(n:num,u)`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `bn:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `chr(m:num) = (alpha:num->complex) bm /\ chr(n:num) = alpha bn /\
        chr(m * n) = alpha(bm * bn)`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC(ASSUME
         `!a b. coprime(b:num,M) /\ (b == a) (mod u)
                ==> chr a = (alpha:num->complex) b`) THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC
         [`coprime(bm:num,M)`; `coprime(bn:num,M)`; `(bm:num == m) (mod u)`;
          `(bn:num == n) (mod u)`] THEN
        CONV_TAC NUMBER_RULE;
        ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_MUL THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~coprime(m,u) \/ ~coprime(n,u)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `~coprime(m * n:num,u)` THEN
        REWRITE_TAC[GSYM DE_MORGAN_THM; CONTRAPOS_THM] THEN
        CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[COMPLEX_MUL_LZERO];
        ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]]]);;

let CHARACTER_PRIMITIVE_INDUCED = prove
 (`!M alpha.
        ~(M = 0) /\ dirichlet_character M alpha
        ==> ?u chr. u divides M /\ primchar u chr /\
                    !a. alpha a = if coprime(a,M) then chr a else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\d. d divides M /\
        (!a. coprime(a,M) /\ (a == 1) (mod d) ==> alpha a = Cx(&1))`
   num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [EXISTS_TAC `M:num` THEN REWRITE_TAC[DIVIDES_REFL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(alpha:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
    DISCH_THEN(X_CHOOSE_THEN `u:num` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`M:num`; `alpha:num->complex`; `u:num`] CONDUCTOR_CHAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `chr = \a. if coprime(a,u)
              then (alpha:num->complex)(@b. (b == a) (mod u) /\ coprime(b,M))
              else Cx(&0)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!a. coprime(a,M) ==> chr a = (alpha:num->complex) a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `chr:num->complex`] THEN
  ASM_REWRITE_TAC[primchar] THEN CONJ_TAC THENL
   [X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:num` o check
      (fun th -> is_forall(concl th) &&
                 is_imp(snd(dest_forall(concl th))) &&
                 is_neg(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `d divides M` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`coprime(a:num,M)`; `(u:num) divides M`] THEN
      CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[]];
    X_GEN_TAC `a:num` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]]);;

let primind = new_definition
 `primind M (alpha:num->complex) =
    @p. FST p divides M /\ primchar (FST p) (SND p) /\
        !a. alpha a = if coprime(a,M) then SND p a else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* The coefficient function of a lattice sum: support and equivariance.      *)
(* ------------------------------------------------------------------------- *)

let ROOTU_POW_EQ_1 = prove
 (`!r j. ~(r = 0) /\ rootu r pow j = Cx(&1) ==> r divides j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `j:num`] ROOTU_SUM) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE] THEN
  SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID; CX_INJ; REAL_OF_NUM_EQ] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Moebius reduction to primitive characters, and the divisor sums of the    *)
(* resulting products.                                                       *)
(* ------------------------------------------------------------------------- *)

let dmul = new_definition
 `dmul G (chr:num->complex) m = if G divides m then chr(m DIV G) else Cx(&0)`;;

let ju = define
 `ju N ((g1:num,a1:num->complex),(g2:num,a2:num->complex),
        (c1:num,c2:num)) = FST(primind (N DIV g1) a1)`;;

(* ------------------------------------------------------------------------- *)
(* The lattice sums are combinations of the admissible dilates, and the      *)
(* decomposition M_k(N,chi) = E_k(N,chi) + S_k(N,chi).                       *)
(* ------------------------------------------------------------------------- *)

let QNOME_1_POW = prove
 (`!N z. ~(N = 0) ==> nome (&1) z = nome (&N) z pow N`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N] THEN
  AP_TERM_TAC THEN UNDISCH_TAC `~(N = 0)` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The admissible dilates span M_k(N,chi) modulo cusp forms and form a basis *)
(* of the complement: M_k(N,chi) = E_k(N,chi) + S_k(N,chi) for k >= 3.      *)
(* ------------------------------------------------------------------------- *)
the_interface := mf_eisbasis_saved_interface;;
