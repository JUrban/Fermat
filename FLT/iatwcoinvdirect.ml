(* ========================================================================= *)
(* The coinvariants of the Hecke modules at Taylor-Wiles levels.             *)
(*                                                                           *)
(* Let L = N * prod Q be a Taylor-Wiles level, th the eigensystem at L made  *)
(* from thetabar and a root al q of the Hecke polynomial at each prime q of  *)
(* Q, and for a set T of prime divisors of L let M(T) be the module          *)
(* Hom(Gamma_H(L),O) localized at th, where H is the group of the units u    *)
(* modulo L such that u is a p'-element modulo every prime of T              *)
(* (cohcarrier_ml_at at cohcarrier_tw_units p L T). For V inside Tp UNION Q  *)
(* the quotient of M(Tp UNION Q) by the span of the <d> x - x, d a unit that *)
(* is 1 modulo L / prod V (a diamond at V), is isomorphic to                 *)
(* M((Tp UNION Q) DIFF V):                                                   *)
(*                                                                           *)
(*   IA_TW_COINV_HYP_DISCHARGE                                               *)
(*                                                                           *)
(* Proof. The transfer from Hom(Gamma_H(L),O) to Hom(Gamma_H'(L),O), H in    *)
(* H', becomes onto after localization at th, with kernel the span of the    *)
(* <d> x - x for d in a set D with H' = H D, as soon as there is a prime     *)
(* r >= 5 outside S, not dividing L, with (r - 1) th(T_r) or (r - 1)(r + 1)  *)
(* nonzero in k (COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_HECKE). Such a prime *)
(* exists (IA_TW_TRANSFER_PRIME_EXISTS): the prime r of                      *)
(* IA_TW_AUX_PRIME_EXISTS is not 1 modulo p, and r tr(f)^2 <> (r + 1)^2      *)
(* det(f) for a Frobenius element f at r, where tr(f) = th(T_r): so th(T_r)  *)
(* and r + 1 do not both vanish in k. The unit groups of the two modules     *)
(* differ by the diamonds at V (COHCARRIER_TW_UNITS_DIAMONDS_AT_SPLIT),      *)
(* because the primes of Tp UNION Q divide L exactly once                    *)
(* (COHCARRIER_TW_LEVEL_NPRODUCT_DIVIDES). An epimorphism whose kernel is a  *)
(* span induces an isomorphism from the quotient by that span.               *)
(*                                                                           *)
(* Beside these: the primes of a Taylor-Wiles set lie outside S and N        *)
(* (IA_TW_SET_PRIMES_OUTSIDE); the eigensystem th has its values in k and    *)
(* agrees with thetabar at T_l for l outside Q (IA_TW_THETA_CARRIER,         *)
(* IA_TW_THETA_INL).                                                         *)
(* ========================================================================= *)

let iatwcoinvdirect_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cohtransferlocal.ml";;
type_invention_error := false;;
needs "FLT/iaavoid.ml";;
type_invention_error := false;;
needs "FLT/qbarunram_reps.ml";;
type_invention_error := false;;
needs "FLT/iatwauxprime.ml";;
type_invention_error := iatwcoinvdirect_saved_tie;;

let iatwcoinvdirect_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A general lemma: a product of distinct primes, each dividing M exactly    *)
(* once, divides M and is coprime to the cofactor (statement and proof as in *)
(* FLT/iatwcoinv2.ml).                                                       *)
(* ------------------------------------------------------------------------- *)

let NPRODUCT_PRIMES_SQUAREFREE_DIVIDES = prove
 (`!M (V:num->bool).
     ~(M = 0) /\ FINITE V /\
     (!v. v IN V ==> prime v /\ v divides M /\ ~((v * v) divides M))
     ==> nproduct V I divides M /\
         coprime(nproduct V I,M DIV nproduct V I)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nproduct V I divides M` ASSUME_TAC THENL
   [UNDISCH_TAC
     `!v. v IN V ==> prime v /\ v divides M /\ ~((v * v) divides M)` THEN
    UNDISCH_TAC `FINITE (V:num->bool)` THEN
    SPEC_TAC(`V:num->bool`,`V:num->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC[NPRODUCT_CLAUSES; DIVIDES_1; I_THM; IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `s:num->bool`] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `coprime(a,nproduct s (I:num->num))` MP_TAC THENL
     [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; I_THM] THEN
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:num) divides M /\ nproduct s (I:num->num) divides M`
    MP_TAC THENL [ASM_MESON_TAC[]; CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; I_THM] THEN
  X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(((v:num) * v) divides M)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:num) divides nproduct V I` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:num->num`; `V:num->bool`; `v:num`] NPRODUCT_DELETE)
      THEN ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `M = nproduct V I * M DIV nproduct V I` SUBST1_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC DIVIDES_MUL2 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The primes of Tp UNION Q divide the Taylor-Wiles level N * prod Q exactly *)
(* once (the primes of Tp divide N exactly once, those of Q do not divide    *)
(* N), and the level is not zero. So for V inside Tp UNION Q the product of  *)
(* V divides the level and is coprime to the cofactor, and the other primes  *)
(* of Tp UNION Q divide the cofactor.                                        *)
(* ------------------------------------------------------------------------- *)

let COHCARRIER_TW_LEVEL_NPRODUCT_DIVIDES = prove
 (`!N (Tp:num->bool) (Q:num->bool) (V:num->bool).
     ~(N = 0) /\ FINITE Q /\
     (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
     (!q. q IN Q ==> prime q /\ ~(q divides N)) /\
     V SUBSET Tp UNION Q
     ==> ~(cohcarrier_tw_level N Q = 0) /\ FINITE V /\
         (!v. v IN Tp UNION Q
              ==> prime v /\ v divides cohcarrier_tw_level N Q /\
                  ~((v * v) divides cohcarrier_tw_level N Q)) /\
         nproduct V I divides cohcarrier_tw_level N Q /\
         coprime(nproduct V I,cohcarrier_tw_level N Q DIV nproduct V I) /\
         (!v. v IN (Tp UNION Q) DIFF V
              ==> v divides cohcarrier_tw_level N Q DIV nproduct V I)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cohcarrier_tw_level] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * nproduct Q (I:num->num) = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; NPRODUCT_EQ_0; I_THM] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (V:num->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Tp UNION Q:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d divides N}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN Tp UNION Q
        ==> prime v /\ v divides N * nproduct Q I /\
            ~((v * v) divides N * nproduct Q I)`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `prime v /\ v divides N /\ ~((v * v) divides N)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL] THEN
      SUBGOAL_THEN `coprime(v,nproduct Q (I:num->num))` MP_TAC THENL
       [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; I_THM] THEN
        X_GEN_TAC `q:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_MESON_TAC[];
        UNDISCH_TAC `~(((v:num) * v) divides N)` THEN
        MATCH_MP_TAC(TAUT `(c /\ b ==> a) ==> ~a ==> c ==> ~b`) THEN
        CONV_TAC NUMBER_RULE];
      SUBGOAL_THEN `prime v /\ ~(v divides N)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`I:num->num`; `Q:num->bool`; `v:num`] NPRODUCT_DELETE)
        THEN ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `coprime(v,nproduct (Q DELETE v) (I:num->num)) /\
                    coprime(v,N) /\ ~(v = 0)` MP_TAC THENL
       [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; FINITE_DELETE; I_THM; IN_DELETE;
                     PRIME_COPRIME_EQ; PRIME_IMP_NZ] THEN
        REPEAT CONJ_TAC THEN TRY(X_GEN_TAC `q:num` THEN STRIP_TAC) THEN
        ASM_MESON_TAC[DIVIDES_PRIME_PRIME];
        STRIP_TAC THEN
        SUBGOAL_THEN `N * v * nproduct (Q DELETE v) I =
                      v * (N * nproduct (Q DELETE v) (I:num->num))`
        SUBST1_TAC THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
        ASM_SIMP_TAC[DIVIDES_LMUL2_EQ; GSYM PRIME_COPRIME_EQ; COPRIME_RMUL;
                     DIVIDES_RMUL; DIVIDES_REFL]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N * nproduct Q (I:num->num)`; `V:num->bool`]
    NPRODUCT_PRIMES_SQUAREFREE_DIVIDES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[SUBSET]];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(v,nproduct V (I:num->num))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; I_THM] THEN X_GEN_TAC `w:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:num) divides N * nproduct Q I` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!v P K L:num. L = P * K /\ v divides L /\ coprime(v,P) ==> v divides K`)
    THEN
  MAP_EVERY EXISTS_TAC
   [`nproduct V (I:num->num)`; `N * nproduct Q (I:num->num)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[DIVIDES_DIV_MULT; MULT_SYM];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The primes of a Taylor-Wiles set lie outside S and do not divide N, when  *)
(* Sg holds the ideals of the primes of S and of N p.                        *)
(* ------------------------------------------------------------------------- *)

let IA_TW_SET_PRIMES_OUTSIDE = prove
 (`!(qb:A ring) (k:K ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p n
    (Q:num->bool) N (S:num->bool).
     tw_set qb k rb Sg p n Q /\
     (!l. prime l /\ l divides N * p
          ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb l} IN Sg) /\
     (!l. prime l /\ l IN S
          ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb l} IN Sg)
     ==> FINITE Q /\
         (!q. q IN Q ==> prime q /\ ~(q IN S) /\ ~(q divides N))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tw_set] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tw")) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  REMOVE_THEN "tw" (MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
       {})) {ring_of_num qb q} IN Sg)` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC th THEN ASM_SIMP_TAC[DIVIDES_RMUL] THEN NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The eigensystem at a Taylor-Wiles level takes its values in k, and is     *)
(* thetabar at T_l for the primes l outside Q.                               *)
(* ------------------------------------------------------------------------- *)

let IA_TW_THETA_CARRIER = prove
 (`!(k:K ring) (thetabar:num+int->K) (Q:num->bool) (al:num->K).
     (!g. thetabar g IN ring_carrier k) /\ ia_tw_alpha k thetabar Q al
     ==> !g. ia_tw_theta thetabar Q al g IN ring_carrier k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ia_tw_theta; ia_tw_alpha] THEN
  STRIP_TAC THEN X_GEN_TAC `g:num+int` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `q:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[OUTL]);;

let IA_TW_THETA_INL = prove
 (`!(thetabar:num+int->K) (Q:num->bool) (al:num->K) l.
     ~(l IN Q) ==> ia_tw_theta thetabar Q al (INL l) = thetabar (INL l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ia_tw_theta; injectivity "sum"] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The prime of the transfer statement at a Taylor-Wiles level: a prime      *)
(* rr >= 5 outside S, not dividing the level N * prod Q, such that           *)
(* (rr - 1) th(T_rr) or (rr - 1)(rr + 1) is nonzero in k, th the eigensystem *)
(* of the level. These are the hypotheses on the prime in                    *)
(* COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_HECKE. The prime of                *)
(* IA_TW_AUX_PRIME_EXISTS outside p, 2, 3 and Q is one: it is not 1 modulo   *)
(* p, and if th(T_rr) and rr + 1 both vanished in k then                     *)
(* rr tr(f)^2 = (rr + 1)^2 det(f) for a Frobenius element f at rr, as        *)
(* tr(f) = thetabar(T_rr) = th(T_rr).                                        *)
(* ------------------------------------------------------------------------- *)

let IA_TW_TRANSFER_PRIME_EXISTS = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) p N (S:num->bool)
    (k:K ring) (thetabar:num+int->K) n (Q:num->bool) (al:num->K).
     prime p /\ ~(p = 2) /\ field k /\ FINITE(ring_carrier k) /\
     ring_char k = p /\
     (!g:num+int. thetabar g IN ring_carrier k) /\
     qbar_setting qb /\ FINITE Sg /\
     residual_galois_rep (subfield_generated qb {},qb) I k rb /\
     galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
       I k rb /\
     (!g. g IN group_carrier(galois_group(subfield_generated qb {},qb)
                              I)
          ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                    ring_matrix_trace k (rb g) = ring_add k x y /\
                    ring_matrix_det k (rb g) = ring_mul k x y) /\
     (!u. u subgroup_of
      galois_group(subfield_generated qb {},qb) I /\
          {left_coset (galois_group(subfield_generated qb {},qb) I)
            g u |
           g | g IN group_carrier(galois_group(subfield_generated qb
                                  {},qb) I)}
          HAS_SIZE 2
          ==> absolutely_irreducible_group_module k
                (subgroup_generated
                   (galois_group(subfield_generated qb {},qb) I) u)
                (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))
                  /\
     (!l. prime l /\ l divides N * p
          ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb l} IN Sg) /\
     ia_theta_frob qb rb k S thetabar /\
     (!l. prime l /\ l IN S
          ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                {ring_of_num qb l} IN Sg) /\
     tw_set qb k rb Sg p n Q
     ==> ?rr. prime rr /\ 4 <= rr /\
              ~(rr divides cohcarrier_tw_level N Q) /\ ~(rr IN S) /\
              (~(ring_mul k (ring_of_num k (rr - 1))
                   (ia_tw_theta thetabar Q al (INL rr)) = ring_0 k) \/
               ~(ring_of_num k ((rr - 1) * (rr + 1)) = ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
    `Sg:(A->bool)->bool`; `p:num`; `n:num`; `Q:num->bool`; `N:num`;
    `S:num->bool`] IA_TW_SET_PRIMES_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
    `Sg:(A->bool)->bool`; `p:num`;
    `p INSERT 2 INSERT 3 INSERT (Q:num->bool)`] IA_TW_AUX_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[FINITE_INSERT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num` MP_TAC) THEN
  REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN STRIP_TAC THEN
  EXISTS_TAC `rr:num` THEN
  SUBGOAL_THEN `~(rr IN (S:num->bool)) /\ ~(rr divides N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ideal_generated (ring_of_integers (subfield_generated (qb:A ring)
         {})) {ring_of_num qb rr} IN Sg)` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      MATCH_MP_TAC th THEN ASM_SIMP_TAC[DIVIDES_RMUL] THEN NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `4 <= rr /\ 1 <= rr` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `rr:num` PRIME_GE_2) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((p:num) divides rr - 1)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((rr == 1) (mod p))` THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `rr - 1` (NUMBER_RULE
      `!m:num. (p:num) divides m ==> (m + 1 == 1) (mod p)`)) THEN
    ASM_SIMP_TAC[SUB_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (k:K ring) (rr - 1) = ring_0 k)` ASSUME_TAC
  THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[cohcarrier_tw_level] THEN ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN
    SUBGOAL_THEN `coprime(rr,nproduct Q (I:num->num))` MP_TAC THENL
     [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ; I_THM] THEN
      ASM_SMT_TAC[DISTINCT_PRIME_COPRIME];
      ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`qb:A ring`; `rr:num`]
    QBAR_SETTING_FROBENIUS_AT_PRIME_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
    (X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "aux")] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`rr:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] o
    GEN_REWRITE_RULE I [ia_theta_frob]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  ASM_SIMP_TAC[IA_TW_THETA_INL; RING_OF_NUM_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
               RING_OF_NUM] THEN
  REWRITE_TAC[GSYM DE_MORGAN_THM] THEN STRIP_TAC THEN
  REMOVE_THEN "aux" MP_TAC THEN
  ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_MUL_LZERO; RING_OF_NUM; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The coinvariants: the localized transfer is onto with kernel the span of  *)
(* the diamond differences at V, and the first isomorphism theorem.          *)
(* ------------------------------------------------------------------------- *)

let IA_TW_COINV_HYP_DISCHARGE = prove
 (`!(qb:A ring) (rb:(A->A)->K^2^2) (Sg:(A->bool)->bool) (r:R ring) p N
      (Tp:num->bool) (S:num->bool) (k:K ring) (alg:R->K) (thetabar:num+int->K).
       prime p /\ ~(p = 2) /\ field k /\ FINITE(ring_carrier k) /\
       ring_char k = p /\ ring_homomorphism (r,k) alg /\
       IMAGE alg (ring_carrier r) = ring_carrier k /\
       ia2_ca_hyp r /\ DVR r /\ ring_char r = 0 /\
       ~ring_unit r (ring_of_num r p) /\
       (!g:num+int. thetabar g IN ring_carrier k) /\
       (!d:int. thetabar (INR d) = ring_1 k) /\
       qbar_setting qb /\ FINITE Sg /\ FINITE S /\
       residual_galois_rep (subfield_generated qb {},qb) I k rb /\
       galois_rep_absolutely_irreducible (subfield_generated qb {},qb)
         I k rb /\
       (!g. g IN group_carrier(galois_group(subfield_generated qb {},qb)
                                I)
            ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                      ring_matrix_trace k (rb g) = ring_add k x y /\
                      ring_matrix_det k (rb g) = ring_mul k x y) /\
       (!u. u subgroup_of
        galois_group(subfield_generated qb {},qb) I /\
            {left_coset (galois_group(subfield_generated qb {},qb) I)
              g u |
             g | g IN group_carrier(galois_group(subfield_generated qb
                                    {},qb) I)}
            HAS_SIZE 2
            ==> absolutely_irreducible_group_module k
                  (subgroup_generated
                     (galois_group(subfield_generated qb {},qb) I) u)
                  (free_module k {i | i < dimindex(:2)}) (matrix_action k rb))
                    /\
       ~(N = 0) /\
       (!v. v IN Tp ==> prime v /\ v divides N /\ ~((v * v) divides N)) /\
       (!l. prime l /\ l divides N * p
            ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb l} IN Sg) /\
       ia_theta_frob qb rb k S thetabar /\
       (!l. prime l /\ l IN S
            ==> ideal_generated (ring_of_integers (subfield_generated qb {}))
                  {ring_of_num qb l} IN Sg)
       ==> ia_tw_coinv_hyp qb rb Sg r p N Tp S k alg thetabar`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ia_tw_coinv_hyp] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `Q:num->bool`; `al:num->K`; `V:num->bool`]
    THEN
  STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`qb:A ring`; `rb:(A->A)->K^2^2`; `Sg:(A->bool)->bool`;
    `p:num`; `N:num`; `S:num->bool`; `k:K ring`; `thetabar:num+int->K`;
    `n:num`; `Q:num->bool`; `al:num->K`] IA_TW_TRANSFER_PRIME_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `rr:num`
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))] THEN
  MP_TAC(ISPECL [`qb:A ring`; `k:K ring`; `rb:(A->A)->K^2^2`;
    `Sg:(A->bool)->bool`; `p:num`; `n:num`; `Q:num->bool`; `N:num`;
    `S:num->bool`] IA_TW_SET_PRIMES_OUTSIDE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`N:num`; `Tp:num->bool`; `Q:num->bool`; `V:num->bool`]
    COHCARRIER_TW_LEVEL_NPRODUCT_DIVIDES) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `cohcarrier_tw_level N Q`; `1`;
    `Tp UNION Q:num->bool`; `V:num->bool`]
    COHCARRIER_TW_UNITS_DIAMONDS_AT_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_1]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM) o
    REWRITE_RULE[INT_CONG_MOD_1; SET_RULE `{u:int | T} = (:int)`;
                 INTER_UNIV]) THEN
  MP_TAC(ISPECL [`k:K ring`; `thetabar:num+int->K`; `Q:num->bool`;
    `al:num->K`] IA_TW_THETA_CARRIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `cohcarrier_tw_level N Q`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q)`;
    `cohcarrier_tw_units p (cohcarrier_tw_level N Q) ((Tp UNION Q) DIFF V)`;
    `cohcarrier_tw_diamonds_at (cohcarrier_tw_level N Q) V`;
    `rr:num`; `S:num->bool`; `k:K ring`; `alg:R->K`;
    `ia_tw_theta thetabar Q (al:num->K)`]
    COHCARRIER_ML_AT_J_DEG_ONE_KERNEL_SPAN_HECKE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN
        ASM_SIMP_TAC[IN_DIFF] THEN NO_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; cohcarrier_tw_units; IN_DIFF] THEN
    MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ker"))] THEN
  SUBGOAL_THEN
   `!H:int->bool.
      H subgroup_of unit_group(integer_mod_ring (cohcarrier_tw_level N Q))
      ==> module (cohcarrier_ml_at_ring (r:R ring) (cohcarrier_tw_level N Q) S
                   (k:K ring) (alg:R->K)
                   (ia_tw_theta thetabar Q (al:num->K)))
           (cohcarrier_ml_at r (cohcarrier_tw_level N Q) H S k alg
             (ia_tw_theta thetabar Q al))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[cohcarrier_ml_at_ring] THEN
    MATCH_MP_TAC MODULE_COHCARRIER_ML_AT_GENS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(cohcarrier_ml_at (r:R ring)
            (cohcarrier_tw_level N Q)
            (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q))
            S (k:K ring) (alg:R->K) (ia_tw_theta thetabar Q (al:num->K))))
        ==> SND(cohcarrier_ml_at r (cohcarrier_tw_level N Q)
               (cohcarrier_tw_units p (cohcarrier_tw_level N Q) (Tp UNION Q))
               S k alg (ia_tw_theta thetabar Q al))
              (cohcarrier_ml_at_frac r (cohcarrier_tw_level N Q) S k alg
                (ia_tw_theta thetabar Q al) (poly_const r (ring_1 r))) x = x`
  (LABEL_TAC "one") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC COHCARRIER_ML_AT_FRAC_CONST_1_SMUL THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_tw_char_quotient; cohcarrier_tw_char_span;
              cohcarrier_tw_ml] THEN
  MATCH_MP_TAC MODULE_EPIMORPHISM_KERNEL_SPAN_ISOMORPHIC_QUOTIENT THEN
  FIRST_ASSUM(fun th -> let h,a = strip_comb(concl th) in
    if is_const h && fst(dest_const h) = "module_epimorphism"
    then EXISTS_TAC (last a) else failwith "not epi") THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN ASM_SIMP_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC COHCARRIER_TW_UNITS_SUBGROUP THEN ASM_SIMP_TAC[IN_DIFF];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `z:(int^2^2->R)#((num+int->num)->R)->bool` THEN
    DISCH_THEN(fun th -> REMOVE_THEN "ker" (fun ker ->
      GEN_REWRITE_TAC LAND_CONV [MATCH_MP ker th])) THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
    REMOVE_THEN "one" MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; group_div] THEN BETA_TAC THEN SMT_TAC[]]);;

the_interface := iatwcoinvdirect_saved_interface;;
type_invention_error := iatwcoinvdirect_saved_tie;;
