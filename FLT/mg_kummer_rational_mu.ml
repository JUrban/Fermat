(* ========================================================================= *)
(* Kummer theory of the rational field in cocycle form at an odd prime q:    *)
(* the unit statement for a group of order q with the cyclotomic action.     *)
(*                                                                           *)
(* k is an algebraic closure of the rational field, G its Galois group, U a  *)
(* group of odd prime order q on which G acts through the cyclotomic         *)
(* character mod q, and p a prime different from q. A cocycle c of G in U    *)
(* whose extension module U x Z/q^m is a flat Galois module over Z_(q), that *)
(* is trivial on the inertia groups of all places over the primes outside    *)
(* {q,p}, and that agrees with a coboundary on the inertia group of one      *)
(* place over p, is a coboundary (KUMMER_RATIONAL_UNIT_MU). The cocycle is   *)
(* the Kummer cocycle of some b with b^q = u rational                        *)
(* (KUMMER_RATIONAL_COCYCLE); u is a unit of Z_(r) times a q-th power for    *)
(* the primes r outside {q,p} and for r = p (the valuation criterion         *)
(* KUMMER_RATIONAL_INERTIA_FIXED_CLASS), and for r = q                       *)
(* (KUMMER_RATIONAL_FLAT_UNIT_CLASS): by flatkummer.ml's                     *)
(* FLAT_GALOIS_MODULE_CYCLOTOMIC_UNIT_KUMMER there are units u_i of the      *)
(* place fixed by its inertia group I with q-th roots b_i such that every    *)
(* element of I that fixes the q-th roots of unity and all b_i fixes b; so   *)
(* on the subgroup of I fixing the q-th roots of unity the Kummer character  *)
(* of b is a product of powers of those of the b_i                           *)
(* (KUMMER_CHARACTERS_COMMON_KERNEL), b times a product of powers of the b_i *)
(* is fixed by that subgroup and becomes fixed by I after multiplication by  *)
(* a q-th root of unity (KUMMER_ROOT_ADJUST), and the valuation criterion    *)
(* applies. So u is plus or minus a q-th power                               *)
(* (PRIME_SUBFIELD_POWER_CLASS_GLOBAL), hence a q-th power, q being odd, and *)
(* c is a coboundary (KUMMER_RATIONAL_COCYCLE_COBOUNDARY).                   *)
(* ========================================================================= *)

needs "FLT/mg_kummer_rational_cocycle.ml";;

let mg_kummer_rational_mu_saved_interface = !the_interface;;
let mg_kummer_rational_mu_saved_tie = !type_invention_error;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* q-th roots of unity, q prime.                                             *)
(* ------------------------------------------------------------------------- *)

let PRIME_ROOT_OF_UNITY_POWERS = prove
 (`!(k:D ring) q z x.
        integral_domain k /\ prime q /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        x IN ring_carrier k /\ ring_pow k x q = ring_1 k
        ==> ?j. j < q /\ x = ring_pow k z j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `z:D`; `q:num`] ROOTS_OF_UNITY_RING_ORDER) THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN
  DISCH_THEN(MP_TAC o SPEC `x:D` o GEN_REWRITE_RULE I [EXTENSION] o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN MESON_TAC[]);;

let PRIME_ROOT_OF_UNITY_FIXED = prove
 (`!(k:D ring) q z s x.
        integral_domain k /\ prime q /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        ring_homomorphism(k,k) s /\ s z = z /\
        x IN ring_carrier k /\ ring_pow k x q = ring_1 k
        ==> s x = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `x:D`]
    PRIME_ROOT_OF_UNITY_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]));;

let ROOT_OF_UNITY_QUOTIENT = prove
 (`!(k:D ring) q a c.
        field k /\ a IN ring_carrier k /\ c IN ring_carrier k /\
        ~(c = ring_0 k) /\ ring_pow k a q = ring_pow k c q
        ==> ?x. x IN ring_carrier k /\ ring_pow k x q = ring_1 k /\
                a = ring_mul k x c`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ring_mul k a (ring_inv k c):D` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_POW] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_INV; FIELD_MUL_RINV; RING_POW_ONE];
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Kummer characters of exponent q on a group J of automorphisms fixing the  *)
(* q-th roots of unity: if every element of J that fixes b_0, .., b_(n-1)    *)
(* fixes b0, then b0 times a product of powers of the b_i is fixed by J. M   *)
(* is a multiplicative set of elements fixed by J that holds the b_i^q.      *)
(* ------------------------------------------------------------------------- *)

let KUMMER_CHARACTERS_COMMON_KERNEL = prove
 (`!(k:D ring) q z M (b:num->D).
        field k /\ prime q /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        M SUBSET ring_carrier k /\ ~(ring_0 k IN M) /\ ring_1 k IN M /\
        (!x y. x IN M /\ y IN M ==> ring_mul k x y IN M)
        ==> !n. (!i. i < n
                     ==> b i IN ring_carrier k /\ ring_pow k (b i) q IN M)
                ==> !J b0.
                      (!s. s IN J
                           ==> ring_homomorphism(k,k) s /\ s z = z /\
                               !x. x IN M ==> s x = x) /\
                      (!s t. s IN J /\ t IN J ==> s o t IN J) /\
                      (!s. s IN J
                           ==> ?s'. s' IN J /\ (!x. s'(s x) = x) /\
                                    (!x. s(s' x) = x)) /\
                      b0 IN ring_carrier k /\ ~(b0 = ring_0 k) /\
                      (!s. s IN J ==> ring_pow k (s b0) q = ring_pow k b0 q) /\
                      (!s. s IN J /\ (!i. i < n ==> s (b i) = b i)
                           ==> s b0 = b0)
                      ==> ?w W. w IN ring_carrier k /\ W IN M /\
                                ring_pow k w q =
                                ring_mul k (ring_pow k b0 q) W /\
                                !s. s IN J ==> s w = w`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld pr zk zq zne Msub M0 M1 Mmul" THEN
  SUBGOAL_THEN
   `integral_domain(k:D ring) /\ ~(q = 0) /\ ~(ring_1 k:D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0;
                  FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k (ring_0 k:D) q = ring_0 k` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_POW_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:D. x IN M ==> x IN ring_carrier k /\ ~(x = ring_0 k)`
  (LABEL_TAC "Mk") THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:D e. x IN M ==> ring_pow k x e IN M`
  (LABEL_TAC "Mpow") THENL
   [GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[ring_pow]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN INTRO_TAC "!J b0; Ja Jo Ji b0k b0ne b0q Jker" THEN
    MAP_EVERY EXISTS_TAC [`b0:D`; `ring_1 k:D`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_RID; RING_POW];
      X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
      USE_THEN "Jker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT]];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN DISCH_THEN(LABEL_TAC "bs") THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_MESON_TAC[LT]; DISCH_THEN(LABEL_TAC "ih")] THEN
  USE_THEN "bs" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LT] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((b:num->D) n = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  INTRO_TAC "!J b0; Ja Jo Ji b0k b0ne b0q Jker" THEN
  SUBGOAL_THEN
   `!s x:D. s IN J /\ x IN ring_carrier k ==> s x IN ring_carrier k`
  (LABEL_TAC "Jcar") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Ja" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ring_homomorphism] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x:D. s IN J /\ x IN ring_carrier k /\ ring_pow k x q = ring_1 k
            ==> s x = x`
  (LABEL_TAC "Jroot") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_ROOT_OF_UNITY_FIXED THEN
    MAP_EVERY EXISTS_TAC [`k:D ring`; `q:num`; `z:D`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x:D. s IN J /\ x IN ring_carrier k /\ ring_pow k x q IN M
            ==> ring_pow k (s x) q = ring_pow k x q`
  (LABEL_TAC "Jq") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Ja" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:D->D. s IN J
             ==> ?x. x IN ring_carrier k /\ ring_pow k x q = ring_1 k /\
                     s ((b:num->D) n) = ring_mul k x (b n)`
  (LABEL_TAC "Jbn") THENL
   [X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    MATCH_MP_TAC ROOT_OF_UNITY_QUOTIENT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPECL
   [`{s:D->D | s IN J /\ s ((b:num->D) n) = b n}`; `b0:D`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
      USE_THEN "Ji" (MP_TAC o SPEC `s:D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s':D->D` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[];
      X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
      USE_THEN "Jker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:D` (X_CHOOSE_THEN `W1:D`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "w1fix")))))) THEN
  SUBGOAL_THEN `(W1:D) IN ring_carrier k /\ ~(W1 = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul k (ring_pow k b0 q) W1:D = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW;
                 INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(w1:D = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `!s:D->D. s IN J ==> s ((b:num->D) n) = b n` THENL
   [MAP_EVERY EXISTS_TAC [`w1:D`; `W1:D`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "w1fix" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:D->D` STRIP_ASSUME_TAC) THEN
  USE_THEN "Ja" (MP_TAC o SPEC `s0:D->D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  USE_THEN "Jbn" (MP_TAC o SPEC `s0:D->D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xn:D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(xn:D = ring_1 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((s0:D->D) ((b:num->D) n) = b n)` THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k ((s0:D->D) w1) q = ring_pow k w1 q`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `(s0:D->D) w1`; `w1:D`]
    ROOT_OF_UNITY_QUOTIENT) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(x1:D = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?e. ring_mul k x1 (ring_pow k (xn:D) e) = ring_1 k`
  (X_CHOOSE_TAC `e:num`) THENL
   [MP_TAC(ISPECL [`k:D ring`; `q:num`; `xn:D`; `ring_inv k x1:D`]
      PRIME_ROOT_OF_UNITY_POWERS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; GSYM RING_INV_POW; RING_INV_1]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num`
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
    EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k b0 q IN ring_carrier k /\
    ring_pow k ((b:num->D) n) e IN ring_carrier k /\
    ring_pow k (ring_pow k ((b:num->D) n) q) e IN ring_carrier k /\
    ring_pow k (xn:D) e IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC RING_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:D->D. s IN J
             ==> s (ring_mul k w1 (ring_pow k ((b:num->D) n) e)) =
                 ring_mul k (s w1) (ring_pow k (s (b n)) e)`
  (LABEL_TAC "Jw") THENL
   [X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "Ja" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL
     [`w1:D`; `ring_pow k ((b:num->D) n) e:D`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL [`(b:num->D) n`; `e:num`]
     (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:D->D) (ring_mul k w1 (ring_pow k ((b:num->D) n) e)) =
    ring_mul k w1 (ring_pow k (b n) e)`
  (LABEL_TAC "s0w") THENL
   [USE_THEN "Jw" (MP_TAC o SPEC `s0:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBST1_TAC(ASSUME `(s0:D->D) w1 = ring_mul k x1 w1`) THEN
    SUBST1_TAC(ASSUME
     `(s0:D->D) ((b:num->D) n) = ring_mul k xn (b n)`) THEN
    SUBGOAL_THEN
     `ring_pow k (ring_mul k xn ((b:num->D) n)) e =
      ring_mul k (ring_pow k xn e) (ring_pow k (b n) e)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!k x1 xne w1 bne:D.
        x1 IN ring_carrier k /\ xne IN ring_carrier k /\
        w1 IN ring_carrier k /\ bne IN ring_carrier k /\
        ring_mul k x1 xne = ring_1 k
        ==> ring_mul k (ring_mul k x1 w1) (ring_mul k xne bne) =
            ring_mul k w1 bne`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j s:D->D.
        s IN J /\ s ((b:num->D) n) = ring_mul k (ring_pow k xn j) (b n)
        ==> s (ring_mul k w1 (ring_pow k (b n) e)) =
            ring_mul k w1 (ring_pow k (b n) e)`
  (LABEL_TAC "Q") THENL
   [INDUCT_TAC THENL
     [X_GEN_TAC `s:D->D` THEN REWRITE_TAC[ring_pow] THEN
      SUBGOAL_THEN `ring_mul k (ring_1 k) ((b:num->D) n) = b n`
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN USE_THEN "Jw" (MP_TAC o SPEC `s:D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `(s:D->D) w1 = w1` SUBST1_TAC THENL
       [USE_THEN "w1fix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    POP_ASSUM(LABEL_TAC "Qj") THEN X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
    USE_THEN "Ji" (MP_TAC o SPEC `s0:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0':D->D` STRIP_ASSUME_TAC) THEN
    USE_THEN "Ja" (MP_TAC o SPEC `s0':D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:D ring`; `q:num`; `xn:D`; `j:num`]
      KUMMER_ROOT_POWERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s0':D->D) xn = xn /\ s0' (ring_pow k xn j) = ring_pow k xn j`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "Jroot" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s0':D->D) ((b:num->D) n) IN ring_carrier k /\
      ring_mul k xn (ring_pow k xn j):D IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "Jcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k xn ((s0':D->D) ((b:num->D) n)) = b n`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `(s0':D->D) (ring_mul k xn ((b:num->D) n))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(fun th -> MP_TAC(SPECL [`xn:D`; `(b:num->D) n`]
         (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
        ASM_REWRITE_TAC[];
        SUBST1_TAC(SYM(ASSUME
         `(s0:D->D) ((b:num->D) n) = ring_mul k xn (b n)`)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:D->D) (ring_mul k w1 (ring_pow k ((b:num->D) n) e)) =
      s0 ((s0':D->D) (s (ring_mul k w1 (ring_pow k (b n) e))))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s0':D->D) ((s:D->D) (ring_mul k w1 (ring_pow k ((b:num->D) n) e))) =
      ring_mul k w1 (ring_pow k (b n) e)`
    SUBST1_TAC THENL
     [ALL_TAC; USE_THEN "s0w" ACCEPT_TAC] THEN
    USE_THEN "Qj" (MP_TAC o SPEC `(s0':D->D) o (s:D->D)`) THEN
    REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "Jo" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBST1_TAC(ASSUME
     `(s:D->D) ((b:num->D) n) =
      ring_mul k (ring_pow k xn (SUC j)) (b n)`) THEN
    REWRITE_TAC[ring_pow] THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL
     [`ring_mul k xn (ring_pow k xn j):D`; `(b:num->D) n`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    FIRST_ASSUM(fun th -> MP_TAC(SPECL [`xn:D`; `ring_pow k xn j:D`]
     (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th2; th1])) THEN
    MATCH_MP_TAC(RING_RULE
     `!k xn xnj t bn:D.
        xn IN ring_carrier k /\ xnj IN ring_carrier k /\
        t IN ring_carrier k /\ bn IN ring_carrier k /\
        ring_mul k xn t = bn
        ==> ring_mul k (ring_mul k xn xnj) t = ring_mul k xnj bn`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k w1 (ring_pow k ((b:num->D) n) e):D`;
    `ring_mul k W1 (ring_pow k (ring_pow k ((b:num->D) n) q) e):D`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    USE_THEN "Mmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "Mpow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `ring_pow k (ring_mul k w1 (ring_pow k ((b:num->D) n) e)) q =
      ring_mul k (ring_pow k w1 q) (ring_pow k (ring_pow k (b n) e) q)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBST1_TAC(ASSUME
     `ring_pow k (w1:D) q = ring_mul k (ring_pow k b0 q) W1`) THEN
    SUBGOAL_THEN
     `ring_pow k (ring_pow k ((b:num->D) n) e) q =
      ring_pow k (ring_pow k (b n) q) e`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:D ring`; `(b:num->D) n`; `e:num`; `q:num`]
        RING_POW_POW) THEN
      MP_TAC(ISPECL [`k:D ring`; `(b:num->D) n`; `q:num`; `e:num`]
        RING_POW_POW) THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
      AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM;
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "Jbn" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:D ring`; `q:num`; `xn:D`; `x:D`]
      PRIME_ROOT_OF_UNITY_POWERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    USE_THEN "Q" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Root adjustment: if w^q is fixed by a group J of automorphisms and w is   *)
(* fixed by the elements of J that fix the primitive q-th root of unity z,   *)
(* then w times some q-th root of unity is fixed by J (the quotient of J by  *)
(* the stabilizer of z is abelian and acts on the q-th roots of unity        *)
(* without fixed points other than 1).                                       *)
(* ------------------------------------------------------------------------- *)

let KUMMER_ROOT_ADJUST = prove
 (`!(k:D ring) q z J w.
        field k /\ prime q /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        (!s. s IN J ==> ring_homomorphism(k,k) s) /\
        (!s t. s IN J /\ t IN J ==> s o t IN J) /\
        (!s. s IN J
             ==> ?s'. s' IN J /\ (!x. s'(s x) = x) /\ (!x. s(s' x) = x)) /\
        w IN ring_carrier k /\ ~(w = ring_0 k) /\
        (!s. s IN J ==> ring_pow k (s w) q = ring_pow k w q) /\
        (!s. s IN J /\ s z = z ==> s w = w)
        ==> ?x. x IN ring_carrier k /\ ring_pow k x q = ring_1 k /\
                !s. s IN J ==> s (ring_mul k w x) = ring_mul k w x`,
  INTRO_TAC "!k q z J w; fld pr zk zq zne Jh Jo Ji wk wne wq wfix" THEN
  SUBGOAL_THEN
   `integral_domain(k:D ring) /\ ~(q = 0) /\ ~(ring_1 k:D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0;
                  FIELD_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10];
    ALL_TAC] THEN
  ASM_CASES_TAC `!s:D->D. s IN J ==> s z = z` THENL
   [EXISTS_TAC `ring_1 k:D` THEN REWRITE_TAC[RING_1; RING_POW_ONE] THEN
    SUBGOAL_THEN `ring_mul k w (ring_1 k):D = w` SUBST1_TAC THENL
     [MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN USE_THEN "wfix" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:D->D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s x:D. s IN J /\ x IN ring_carrier k ==> s x IN ring_carrier k`
  (LABEL_TAC "Jcar") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Jh" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x:D n. s IN J /\ x IN ring_carrier k
              ==> s (ring_pow k x n) = ring_pow k (s x) n`
  (LABEL_TAC "Jpow") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Jh" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_POW th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x y:D. s IN J /\ x IN ring_carrier k /\ y IN ring_carrier k
              ==> s (ring_mul k x y) = ring_mul k (s x) (s y)`
  (LABEL_TAC "Jmul") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Jh" (MP_TAC o SPEC `s:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s x:D. s IN J /\ x IN ring_carrier k /\ ring_pow k x q = ring_1 k
            ==> s x IN ring_carrier k /\ ring_pow k (s x) q = ring_1 k`
  (LABEL_TAC "Jrt") THENL
   [REPEAT STRIP_TAC THENL
     [USE_THEN "Jcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "Jpow" (MP_TAC o SPECL [`s:D->D`; `x:D`; `q:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBST1_TAC(ASSUME `ring_pow k (x:D) q = ring_1 k`) THEN
      USE_THEN "Jh" (MP_TAC o SPEC `s:D->D`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_1)];
    ALL_TAC] THEN
  USE_THEN "Jrt" (MP_TAC o SPECL [`s0:D->D`; `z:D`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `~((s0:D->D) z = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_pow k ((s0:D->D) z) q = ring_1 k` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k z (ring_inv k ((s0:D->D) z)) IN ring_carrier k /\
    ring_mul k (ring_mul k z (ring_inv k ((s0:D->D) z))) (s0 z) = z /\
    ring_pow k (ring_mul k z (ring_inv k ((s0:D->D) z))) q = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                   RING_MUL_RID];
      ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW; RING_INV_1;
                   RING_MUL_RID; RING_1]];
    ALL_TAC] THEN
  ABBREV_TAC `y:D = ring_mul k z (ring_inv k ((s0:D->D) z))` THEN
  SUBGOAL_THEN `~(y:D = ring_1 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul k (ring_1 k) ((s0:D->D) z) = z` THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `(s0:D->D) w`; `w:D`]
    ROOT_OF_UNITY_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "Jcar" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "wq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:D` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `y:D`; `x1:D`]
    PRIME_ROOT_OF_UNITY_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `m:num`] KUMMER_ROOT_POWERS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul k w (ring_pow k z m):D IN ring_carrier k /\
    ~(ring_mul k w (ring_pow k z m):D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s0:D->D) (ring_mul k w (ring_pow k z m)) =
    ring_mul k w (ring_pow k z m)`
  (LABEL_TAC "s0w") THENL
   [USE_THEN "Jmul" (MP_TAC o SPECL
     [`s0:D->D`; `w:D`; `ring_pow k z m:D`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "Jpow" (MP_TAC o SPECL [`s0:D->D`; `z:D`; `m:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBST1_TAC(ASSUME `(s0:D->D) w = ring_mul k (ring_pow k y m) w`) THEN
    MATCH_MP_TAC(RING_RULE
     `!k ym szm zm w:D.
        ym IN ring_carrier k /\ szm IN ring_carrier k /\
        zm IN ring_carrier k /\ w IN ring_carrier k /\
        ring_mul k ym szm = zm
        ==> ring_mul k (ring_mul k ym w) szm = ring_mul k w zm`) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:D ring`; `y:D`; `(s0:D->D) z`; `m:num`]
        RING_MUL_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `ring_pow k z m:D` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow k (ring_mul k w (ring_pow k z m)) q:D = ring_pow k w q`
  (LABEL_TAC "wpq") THENL
   [MP_TAC(ISPECL [`k:D ring`; `w:D`; `ring_pow k z m:D`; `q:num`]
      RING_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC RING_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k ((s:D->D) (ring_mul k w (ring_pow k z m))) q =
    ring_pow k (ring_mul k w (ring_pow k z m)) q`
  ASSUME_TAC THENL
   [USE_THEN "Jpow" (MP_TAC o SPECL
     [`s:D->D`; `ring_mul k w (ring_pow k z m):D`; `q:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "wpq" SUBST1_TAC THEN
    USE_THEN "Jpow" (MP_TAC o SPECL [`s:D->D`; `w:D`; `q:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "wq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:D ring`; `q:num`; `(s:D->D) (ring_mul k w (ring_pow k z m))`;
    `ring_mul k w (ring_pow k z m):D`] ROOT_OF_UNITY_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "Jcar" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:D` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(s0:D->D) xs = xs` ASSUME_TAC THENL
   [USE_THEN "Jo" (MP_TAC o SPECL [`s0:D->D`; `s:D->D`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "Ji" (MP_TAC o SPEC `(s0:D->D) o (s:D->D)`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[o_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:D->D` STRIP_ASSUME_TAC) THEN
    USE_THEN "Jo" (MP_TAC o SPECL [`s:D->D`; `s0:D->D`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "Jo" (MP_TAC o SPECL
     [`t:D->D`; `(s:D->D) o (s0:D->D)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(t:D->D) ((s:D->D) ((s0:D->D) z)) = z` ASSUME_TAC THENL
     [SUBGOAL_THEN `(s:D->D) ((s0:D->D) z) = s0 (s z)` SUBST1_TAC THENL
       [USE_THEN "Jrt" (MP_TAC o SPECL [`s:D->D`; `z:D`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `(s:D->D) z`]
          PRIME_ROOT_OF_UNITY_POWERS) THEN
        MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `(s0:D->D) z`]
          PRIME_ROOT_OF_UNITY_POWERS) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `c:num`
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
        DISCH_THEN(X_CHOOSE_THEN `l:num`
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
        ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN
        MATCH_ACCEPT_TAC MULT_SYM;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "wfix" (MP_TAC o SPEC
     `(t:D->D) o ((s:D->D) o (s0:D->D))`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[o_THM]; REWRITE_TAC[o_THM] THEN DISCH_TAC] THEN
    SUBGOAL_THEN
     `(t:D->D) ((s:D->D) ((s0:D->D) (ring_pow k z m))) = ring_pow k z m`
    ASSUME_TAC THENL
     [USE_THEN "Jpow" (MP_TAC o SPECL
       [`(t:D->D) o ((s:D->D) o (s0:D->D))`; `z:D`; `m:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:D->D) ((s:D->D) ((s0:D->D) (ring_mul k w (ring_pow k z m)))) =
      ring_mul k w (ring_pow k z m)`
    MP_TAC THENL
     [USE_THEN "Jmul" (MP_TAC o SPECL
       [`(t:D->D) o ((s:D->D) o (s0:D->D))`; `w:D`; `ring_pow k z m:D`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[o_THM] THEN
      SUBST1_TAC(ASSUME `(t:D->D) ((s:D->D) ((s0:D->D) w)) = w`) THEN
      SUBST1_TAC(ASSUME
       `(t:D->D) ((s:D->D) ((s0:D->D) (ring_pow k z m))) =
        ring_pow k z m`) THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "s0w" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    MP_TAC(SPEC `(s:D->D) (ring_mul k w (ring_pow k z m))`
     (ASSUME `!x:D. (s0:D->D) ((s:D->D) ((t:D->D) x)) = x`)) THEN
    SUBST1_TAC(ASSUME
     `(t:D->D) ((s:D->D) (ring_mul k w (ring_pow k z m))) =
      ring_mul k w (ring_pow k z m)`) THEN
    SUBST1_TAC(ASSUME
     `(s:D->D) (ring_mul k w (ring_pow k z m)) =
      ring_mul k xs (ring_mul k w (ring_pow k z m))`) THEN
    USE_THEN "Jmul" (MP_TAC o SPECL
     [`s0:D->D`; `xs:D`; `ring_mul k w (ring_pow k z m):D`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "s0w" SUBST1_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`k:D ring`; `ring_mul k w (ring_pow k z m):D`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "Jcar" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `xs:D = ring_1 k` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:D ring`; `q:num`; `xs:D`; `z:D`]
      PRIME_ROOT_OF_UNITY_POWERS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l:num`
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    UNDISCH_TAC `~((s0:D->D) z = z)` THEN REWRITE_TAC[] THEN
    SUBST1_TAC(ASSUME `z:D = ring_pow k xs l`) THEN
    USE_THEN "Jpow" (MP_TAC o SPECL [`s0:D->D`; `xs:D`; `l:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LID THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Kummer datum of a flat cocycle at q: flatkummer.ml's                  *)
(* FLAT_GALOIS_MODULE_CYCLOTOMIC_UNIT_KUMMER at the extension module         *)
(* U x Z/q, N the whole module and the point (1,1).                          *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_FLAT_KUMMER_DATUM = prove
 (`!(k:D ring) q v m (U:B group) act c.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ ~(q = 2) /\
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!n. ring_of_int k n IN m <=> &q divides n) /\
        abelian_group_action
          (galois_group(subfield_generated k {},k) I) U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a x. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        c IN group_action_cocycles
               (galois_group(subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act q
        ==> ?n (u:num->D) (b:num->D).
              (!i. i < n ==> ring_unit (subring_generated k v) (u i)) /\
              (!i s. i < n /\
                     s IN group_carrier
                           (inertia_group(subfield_generated k {},k) I
                              (subring_generated k v) m)
                     ==> s (u i) = u i) /\
              (!i. i < n
                   ==> b i IN ring_carrier k /\ ring_pow k (b i) q = u i) /\
              (!s. s IN group_carrier
                         (inertia_group(subfield_generated k {},k) I
                            (subring_generated k v) m) /\
                   (!x. x IN ring_carrier k /\ ring_pow k x q = ring_1 k
                        ==> s x = x) /\
                   (!i. i < n ==> s (b i) = b i)
                   ==> c s = group_id U)`,
  REWRITE_TAC[selmer_flat_cocycles; IN_ELIM_THM] THEN
  INTRO_TAC ("!k q v m U act c; acf ch gal pr q2 val mx mint act fin card " ^
             "cyc coc flat") THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ 0 < q /\ 1 < q` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `field(k:D ring) /\ integral_domain k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  USE_THEN "act" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[abelian_group_action]) THEN
  SUBGOAL_THEN
   `(!a x. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
           x IN group_carrier U
           ==> (act:(D->D)->B->B) a x IN group_carrier U) /\
    (!a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
         ==> (act:(D->D)->B->B) a (group_id U) = group_id U) /\
    (!a. a IN group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)
         ==> (c:(D->D)->B) a IN group_carrier U)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "cyc" (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC GROUP_ZPOW THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      USE_THEN "cyc" (fun th -> ASM_SIMP_TAC[th; GROUP_ID; GROUP_ZPOW_ID]);
      USE_THEN "coc" MP_TAC THEN
      REWRITE_TAC[group_action_cocycles; IN_ELIM_THM; PRODUCT_GROUP;
                  IN_CARTESIAN_PRODUCT] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `v:D->bool`; `m:D->bool`]
    QBAR_INERTIA_GROUP_SUBRING_EQ) THEN
  ASM_SIMP_TAC[GALOIS_IMP_ALGEBRAIC_EXTENSION] THEN
  DISCH_THEN(LABEL_TAC "Ieq") THEN
  MP_TAC(ISPECL
   [`k:D ring`; `v:D->bool`; `m:D->bool`; `q:num`;
    `prod_group (U:B group) (integer_mod_group q)`;
    `cocycle_extension_action (U:B group) (act:(D->D)->B->B) c`;
    `group_carrier(prod_group (U:B group) (integer_mod_group q))`;
    `(group_id U:B,&1:int)`]
   FLAT_GALOIS_MODULE_CYCLOTOMIC_UNIT_KUMMER) THEN
  USE_THEN "Ieq" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    REPEAT(MATCH_MP_TAC MONO_AND THEN
           CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(LABEL_TAC "D") THEN X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
    REMOVE_THEN "D" (MP_TAC o SPEC `s:D->D`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[cocycle_extension_action; PAIR_EQ] THEN
    SUBGOAL_THEN
     `(s:D->D) IN
      group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INERTIA_GROUP_IN_GALOIS_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_MUL_LID; GROUP_ZPOW_ID; GROUP_ID]] THEN
  ASM_REWRITE_TAC[ABELIAN_PROD_GROUP; ABELIAN_INTEGER_MOD_GROUP;
                  FINITE_PROD_GROUP; FINITE_INTEGER_MOD_GROUP;
                  CARRIER_SUBGROUP_OF] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`x1:B`; `j:int`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_PROD_GROUP; PAIR_EQ] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`U:B group`; `x1:B`] GROUP_POW_GROUP_ORDER) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`integer_mod_group q`; `j:int`]
        GROUP_POW_GROUP_ORDER) THEN
      ASM_SIMP_TAC[FINITE_INTEGER_MOD_GROUP; ORDER_INTEGER_MOD_GROUP]];
    REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS;
                cocycle_extension_action] THEN
    MAP_EVERY X_GEN_TAC [`s:D->D`; `x1:B`; `j:int`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:D->D) IN
      group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INERTIA_GROUP_IN_GALOIS_GROUP]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GROUP_ZPOW THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC;
    REWRITE_TAC[PROD_GROUP; IN_CROSS; GROUP_ID] THEN
    ASM_SIMP_TAC[INTEGER_MOD_GROUP; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]] THEN
  MAP_EVERY X_GEN_TAC [`s:D->D`; `c0:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; PROD_GROUP; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`t:D->D`; `x1:B`; `j:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(s:D->D) IN
    group_carrier(galois_group(subfield_generated (k:D ring) {},k) I) /\
    (t:D->D) IN
    group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INERTIA_GROUP_IN_GALOIS_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[cocycle_extension_action; group_div; PROD_GROUP] THEN
  SUBGOAL_THEN
   `group_mul (integer_mod_group q) j (group_inv (integer_mod_group q) j) =
    group_id (integer_mod_group q)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `d:B = group_mul U
            (group_mul U ((act:(D->D)->B->B) t x1) (group_zpow U (c t) j))
            (group_inv U x1)` THEN
  SUBGOAL_THEN `(d:B) IN group_carrier U` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    REPEAT(MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_ZPOW];
    ALL_TAC] THEN
  REWRITE_TAC[cocycle_extension_action] THEN
  ASM_SIMP_TAC[GROUP_POW_PROD_GROUP; GROUP_ID; GROUP_POW_ID; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_GROUP; GROUP_ZPOW_0] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:D` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:D ring`; `z0:D`; `q:num`] RING_ORDER_UNIQUE_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z0:D`; `s:D->D`]
    CYCLOTOMIC_CHARACTER_NUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[IN_GALOIS_GROUP]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GROUP_NPOW] THEN
  SUBGOAL_THEN
   `group_mul U (group_pow U (d:B) N) (group_id U) = group_pow U d N`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_MUL_RID THEN MATCH_MP_TAC GROUP_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_POW_CONG_EXPONENT THEN EXISTS_TAC `q:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`U:B group`; `d:B`] GROUP_POW_GROUP_ORDER) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:D ring`; `z0:D`; `N:num`; `c0:num`]
      RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The unit class at q of a flat Kummer cocycle: b^q is a unit of Z_(q)      *)
(* times the q-th power of a rational.                                       *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_FLAT_UNIT_CLASS = prove
 (`!(k:D ring) q (U:B group) act c y z b.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        prime q /\ ~(q = 2) /\
        abelian_group_action
          (galois_group(subfield_generated k {},k) I) U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a x. a IN group_carrier(galois_group(subfield_generated k {},k) I) /\
               x IN group_carrier U
               ==> act a x = group_zpow U x (cyclotomic_character k q a)) /\
        c IN group_action_cocycles
               (galois_group(subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act q /\
        y IN group_carrier U /\ ~(y = group_id U) /\
        z IN ring_carrier k /\ ring_pow k z q = ring_1 k /\ ~(z = ring_1 k) /\
        b IN ring_carrier k /\ ~(b = ring_0 k) /\
        ring_pow k b q IN ring_carrier(subfield_generated k {}) /\
        (!a. a IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ?j. j < q /\ c a = group_pow U y j /\
                     a b = ring_mul k (ring_pow k z j) b)
        ==> ?w c0. ring_unit
                     (subring_generated k (rat_localized_at k q)) w /\
                   c0 IN ring_carrier(subfield_generated k {}) /\
                   ring_pow k b q = ring_mul k w (ring_pow k c0 q)`,
  INTRO_TAC ("!k q U act c y z b; acf ch gal pr q2 act fin card cyc coc " ^
             "flat yU yne zk zq zne bk bne bq kum") THEN
  SUBGOAL_THEN `field(k:D ring) /\ integral_domain k /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`] VALUATION_SUBRING_OVER_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:D->bool` (X_CHOOSE_THEN `m:D->bool`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(!s t:D->D.
        s IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m) /\
        t IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> s o t IN group_carrier
                      (inertia_group(subfield_generated k {},k) I
                         (subring_generated k v) m)) /\
    (!s:D->D.
        s IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> inverse s IN group_carrier
                          (inertia_group(subfield_generated k {},k) I
                             (subring_generated k v) m)) /\
    (!s:D->D.
        s IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (subring_generated k v) m)
        ==> s IN group_carrier(galois_group(subfield_generated k {},k) I))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `inertia_group(subfield_generated (k:D ring) {},k) I
        (subring_generated k v) m` GROUP_MUL) THEN
    MP_TAC(ISPEC
     `inertia_group(subfield_generated (k:D ring) {},k) I
        (subring_generated k v) m` GROUP_INV) THEN
    REWRITE_TAC[CONJUNCT2 INERTIA_GROUP] THEN
    SIMP_TAC[INERTIA_GROUP_IN_GALOIS_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `Iv = group_carrier
          (inertia_group(subfield_generated (k:D ring) {},k) I
             (subring_generated k v) m)` THEN
  SUBGOAL_THEN
   `(!s:D->D. s IN Iv ==> ring_homomorphism(k,k) s) /\
    (!s x:D. s IN Iv ==> inverse s (s x) = x /\ s (inverse s x) = x) /\
    (!s x:D. s IN Iv /\ x IN ring_carrier(subfield_generated k {})
             ==> s x = x) /\
    (!s x:D. s IN Iv /\ x IN ring_carrier k ==> s x IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    (SUBGOAL_THEN
      `(s:D->D) IN
       group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
     MP_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism; I_THM] THEN
    ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM; PERMUTES_INVERSES;
                  PERMUTES_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `v:D->bool`; `m:D->bool`;
                 `U:B group`; `act:(D->D)->B->B`; `c:(D->D)->B`]
    KUMMER_RATIONAL_FLAT_KUMMER_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `u:num->D`
   (X_CHOOSE_THEN `bb:num->D` (CONJUNCTS_THEN2 (LABEL_TAC "uu")
     (CONJUNCTS_THEN2 (LABEL_TAC "ufix") (CONJUNCTS_THEN2 (LABEL_TAC "bbq")
       (LABEL_TAC "dat"))))))) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `c:(D->D)->B`; `y:B`;
                 `z:D`; `b:D`] KUMMER_RATIONAL_COCYCLE_TRIVIAL_FIXES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tf") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `(!x:D. ring_unit (subring_generated k v) x
           ==> x IN ring_carrier k /\ ~(x = ring_0 k)) /\
    ring_unit (subring_generated k v) (ring_1 k:D) /\
    (!x y:D. ring_unit (subring_generated k v) x /\
             ring_unit (subring_generated k v) y
             ==> ring_unit (subring_generated k v) (ring_mul k x y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED; FIELD_UNIT] THEN SIMP_TAC[];
      MESON_TAC[RING_UNIT_1; SUBRING_GENERATED];
      MESON_TAC[RING_UNIT_MUL; SUBRING_GENERATED]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:D ring`; `q:num`; `z:D`;
    `{x:D | ring_unit (subring_generated k v) x /\
            !s:D->D. s IN Iv ==> s x = x}`;
    `bb:num->D`] KUMMER_CHARACTERS_COMMON_KERNEL) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:D`; `y':D`] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(k,k) (s:D->D)`
       (fun th -> MP_TAC(SPECL [`x:D`; `y':D`]
         (MATCH_MP RING_HOMOMORPHISM_MUL th)))
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "bbq" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "uu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
      USE_THEN "ufix" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`{s:D->D | s IN Iv /\ s z = z}`; `b:D`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
      EXISTS_TAC `inverse (s:D->D)` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(k,k) (s:D->D)`
       (fun th -> MP_TAC(SPECL [`b:D`; `q:num`]
         (MATCH_MP RING_HOMOMORPHISM_POW th)))
      THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `s:D->D` THEN STRIP_TAC THEN
      USE_THEN "tf" (MP_TAC o SPEC `s:D->D`) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "dat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRIME_ROOT_OF_UNITY_FIXED THEN
      MAP_EVERY EXISTS_TAC [`k:D ring`; `q:num`; `z:D`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:D` (X_CHOOSE_THEN `W:D`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "wfix")))))) THEN
  SUBGOAL_THEN `(W:D) IN ring_carrier k /\ ~(W = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_pow k (b:D) q = ring_0 k) /\ ring_pow k (b:D) q IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow k (ring_0 k:D) q = ring_0 k /\
    ~(ring_mul k (ring_pow k b q) W:D = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_ZERO; INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(w:D = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `Iv:(D->D)->bool`; `w:D`]
    KUMMER_ROOT_ADJUST) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `s:D->D` THEN DISCH_TAC THENL
     [EXISTS_TAC `inverse (s:D->D)` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_homomorphism(k,k) (s:D->D)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL [`w:D`; `q:num`]
       (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL [`ring_pow k b q:D`; `W:D`]
       (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:D` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC QBAR_INERTIA_FIXED_ROOT_UNIT_CLASS THEN
  MAP_EVERY EXISTS_TAC
   [`v:D->bool`; `m:D->bool`; `ring_mul k w x0:D`; `W:D`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `w:D`; `x0:D`; `q:num`] RING_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_RID THEN MATCH_MP_TAC RING_MUL THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The unit statement at an odd prime q: the cocycle is a coboundary.        *)
(* ------------------------------------------------------------------------- *)

let KUMMER_RATIONAL_UNIT_MU = prove
 (`!(k:D ring) q p vp mp (U:B group) act m c x.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension (subfield_generated k {},k) I /\
        prime q /\ ~(q = 2) /\ prime p /\ ~(p = q) /\
        valuation_lies_over k (vp,mp) p /\
        abelian_group_action (galois_group (subfield_generated k {},k) I)
                             U act /\
        FINITE(group_carrier U) /\ CARD(group_carrier U) = q /\
        (!a y. a IN group_carrier
                     (galois_group (subfield_generated k {},k) I) /\
               y IN group_carrier U
               ==> act a y = group_zpow U y (cyclotomic_character k q a)) /\
        ~(m = 0) /\
        c IN group_action_cocycles
               (galois_group (subfield_generated k {},k) I) U act /\
        c IN selmer_flat_cocycles
               (subring_generated k (rat_localized_at k q),k) (\y. y)
               U act (q EXP m) /\
        (!r v mm a.
             prime r /\ ~(r = q) /\ ~(r = p) /\
             valuation_lies_over k (v,mm) r /\
             a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k v) mm)
             ==> c a = group_id U) /\
        x IN group_carrier U /\
        (!a. a IN group_carrier
                   (inertia_group (subfield_generated k {},k) I
                      (subring_generated k vp) mp)
             ==> c a = group_action_coboundary
                         (galois_group (subfield_generated k {},k) I)
                         U act x a)
        ==> ?s. s IN group_carrier U /\
                c = group_action_coboundary
                      (galois_group (subfield_generated k {},k) I) U act s`,
  INTRO_TAC ("!k q p vp mp U act m c x; acf ch gal pr q2 pp pq vlp act fin " ^
             "card cyc m0 coc flat out xU atp") THEN
  SUBGOAL_THEN `field(k:D ring) /\ integral_domain k /\ ~(q = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  FIELD_IMP_INTEGRAL_DOMAIN; PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(group_carrier (U:B group) = {group_id U})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `CARD(group_carrier(U:B group)) = q` THEN
    ASM_REWRITE_TAC[CARD_SING] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y:B. y IN group_carrier U /\ ~(y = group_id U)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `U:B group` GROUP_ID) THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:D` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_ORDER_UNIQUE_PRIME] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `act:(D->D)->B->B`;
                 `q EXP m`; `c:(D->D)->B`]
    KUMMER_RATIONAL_FLAT_COCYCLE_FINITE_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(x = 0) /\ ~(x = 1) ==> 2 <= x`) THEN
    ASM_REWRITE_TAC[EXP_EQ_0; EXP_EQ_1] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:D->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `act:(D->D)->B->B`;
                 `c:(D->D)->B`; `s:D->bool`; `y:B`; `z:D`]
    KUMMER_RATIONAL_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:D` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "kum"))))) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `c:(D->D)->B`; `y:B`;
                 `z:D`; `b:D`] KUMMER_RATIONAL_COCYCLE_TRIVIAL_FIXES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tf") THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `act:(D->D)->B->B`;
                 `m:num`; `c:(D->D)->B`]
    KUMMER_RATIONAL_FLAT_COCYCLES_MODULUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`U:B group`; `q:num`; `y:B`; `x:B`]
    PRIME_ORDER_GROUP_ELEMENT_POWERS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `U:B group`; `act:(D->D)->B->B`;
                 `c:(D->D)->B`; `y:B`; `z:D`; `b:D`; `i:num`]
    KUMMER_RATIONAL_COCYCLE_COBOUNDARY_FIXES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cf") THEN
  SUBGOAL_THEN `~(ring_pow k (b:D) q = ring_0 k)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:D ring`; `q:num`; `ring_pow k b q:D`]
    PRIME_SUBFIELD_POWER_CLASS_GLOBAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `r:num = q` THENL
     [UNDISCH_THEN `r:num = q` SUBST_ALL_TAC THEN
      MATCH_MP_TAC KUMMER_RATIONAL_FLAT_UNIT_CLASS THEN
      MAP_EVERY EXISTS_TAC
       [`U:B group`; `act:(D->D)->B->B`; `c:(D->D)->B`; `y:B`; `z:D`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `r:num = p` THENL
     [UNDISCH_THEN `r:num = p` SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`k:D ring`; `q:num`; `z:D`; `i:num`]
        KUMMER_ROOT_POWERS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC KUMMER_RATIONAL_INERTIA_FIXED_CLASS THEN
      MAP_EVERY EXISTS_TAC
       [`vp:D->bool`; `mp:D->bool`; `ring_div k b (ring_pow k z i):D`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_DIV THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[ring_div] THEN
        MP_TAC(ISPECL [`k:D ring`; `b:D`; `ring_inv k (ring_pow k z i):D`;
                       `q:num`] RING_MUL_POW) THEN
        ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN(K ALL_TAC) THEN
        ASM_SIMP_TAC[GSYM RING_INV_POW; RING_INV_1; RING_MUL_RID; RING_POW];
        X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(a:D->D) IN
          group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[INERTIA_GROUP_IN_GALOIS_GROUP]; ALL_TAC] THEN
        USE_THEN "cf" (MP_TAC o SPEC `a:D->D`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "atp" (MP_TAC o SPEC `a:D->D`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[group_action_coboundary; RESTRICTION]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:D ring`; `r:num`] VALUATION_SUBRING_OVER_PRIME) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:D->bool` (X_CHOOSE_THEN `mm:D->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `valuation_lies_over (k:D ring) (v,mm) r` ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_LIES_OVER_PRIME]; ALL_TAC] THEN
    MATCH_MP_TAC KUMMER_RATIONAL_INERTIA_FIXED_CLASS THEN
    MAP_EVERY EXISTS_TAC [`v:D->bool`; `mm:D->bool`; `b:D`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:D->D` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(a:D->D) IN
      group_carrier(galois_group(subfield_generated (k:D ring) {},k) I)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[INERTIA_GROUP_IN_GALOIS_GROUP]; ALL_TAC] THEN
    USE_THEN "tf" (MP_TAC o SPEC `a:D->D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "out" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`r:num`; `v:D->bool`; `mm:D->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:D` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (k:D ring) {}) subfield_of k /\
    (t:D) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED]; ALL_TAC] THEN
    ASM_SMT_TAC[SUBFIELD_SUBFIELD_GENERATED; SUBFIELD_IMP_SUBRING_OF;
                  subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(EVEN q)` ASSUME_TAC THENL
   [REWRITE_TAC[NOT_EVEN] THEN ASM_SMT_TAC[PRIME_ODD]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?t':D. t' IN ring_carrier(subfield_generated k {}) /\
           ring_pow k b q = ring_pow k t' q`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM DISJ_CASES_TAC THENL
     [EXISTS_TAC `t:D` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `ring_neg k t:D` THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBFIELD_NEG THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_POW_NEG]]];
    ALL_TAC] THEN
  MATCH_MP_TAC KUMMER_RATIONAL_COCYCLE_COBOUNDARY THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `y:B`; `z:D`; `b:D`; `t':D`] THEN
  ASM_REWRITE_TAC[]);;

the_interface := mg_kummer_rational_mu_saved_interface;;
type_invention_error := mg_kummer_rational_mu_saved_tie;;
