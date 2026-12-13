(* ========================================================================= *)
(* Local base change at a finite place of a number field.                    *)
(*                                                                           *)
(* K_v = fraction_ring(adic_completion_ring (ring_of_integers k) v); K ->    *)
(* K_v is finite_adele_map (ring_of_integers k,k) I x v; K_v -> L_w is       *)
(* adic_completion_field_hom; the primes of O_L above v are prime_fibre      *)
(* (k,l) h v and the global tensor L (x)_K K_v is completion_fibre (k,l) h   *)
(* v, the product of the L_w over the fibre.                                 *)
(*                                                                           *)
(* 1. Every nonzero d of K_v is a global element times a square of K_v.      *)
(* 2. If the tensor is a field, the fibre is one prime and [L_w:K_v] = [L:K]. *)
(* 3. For K' = K(r), r^2 = d, d not a square in K_v: one prime above v and   *)
(*    the local degree is 2.                                                 *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Library/matrix_groups.ml";;
needs "FLT/semilocal_ideles.ml";;
needs "FLT/automorphic.ml";;

(* ------------------------------------------------------------------------- *)
(* The completion K_v of a number field is a field (used by all three        *)
(* statements below).                                                        *)
(* ------------------------------------------------------------------------- *)
let FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS = prove
 (`!l:B ring P.
        number_field l /\ prime_ideal (ring_of_integers l) P /\
        ~(P = {ring_0 l})
        ==> field(fraction_ring(adic_completion_ring (ring_of_integers l) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  SIMP_TAC[field_of_fractions]);;

(* ------------------------------------------------------------------------- *)
(* K is dense in K_v up to squares. Local lets: Hensel for Y^2 + Y - t (no   *)
(* hypothesis on 2) and the DVR sizing.                                      *)
(* ------------------------------------------------------------------------- *)
let NUMBER_FIELD_ADIC_COMPLETION_SQUARE_CLASS_REP =
  let LOCAL_SQUARE_ONE_PLUS_FOUR = prove
   (`!(r:A ring) m t.
          maximal_ideal r m /\ adically_complete r m /\ t IN m
          ==> ?y. y IN ring_carrier r /\
                  ring_mul r y y =
                  ring_add r (ring_1 r) (ring_mul r (ring_of_num r 4) t)`,
    REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(t:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
       [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
      ABBREV_TAC `xpoly = poly_var r (one:1):(1->num)->A` THEN
      ABBREV_TAC `cpoly = poly_const r (ring_1 r):(1->num)->A` THEN
      ABBREV_TAC
       `S0 = poly_const r (ring_neg r t):(1->num)->A` THEN
      ABBREV_TAC
       `f = poly_add (r:A ring)
              (poly_add r (poly_mul r (xpoly:(1->num)->A) xpoly) xpoly) S0` THEN
      SUBGOAL_THEN
       `ring_polynomial (r:A ring) (xpoly:(1->num)->A) /\
        ring_polynomial r (cpoly:(1->num)->A) /\
        ring_polynomial r (S0:(1->num)->A) /\
        ring_polynomial r (poly_mul r xpoly xpoly) /\
        ring_polynomial r (poly_add r (poly_mul r xpoly xpoly) xpoly) /\
        ring_polynomial r (f:(1->num)->A) /\
        ring_polynomial r (poly_mul r cpoly xpoly) /\
        ring_polynomial r (poly_mul r xpoly cpoly) /\
        ring_polynomial r
         (poly_add r (poly_mul r cpoly xpoly) (poly_mul r xpoly cpoly)) /\
        ring_polynomial r
         (poly_add r
           (poly_add r (poly_mul r cpoly xpoly) (poly_mul r xpoly cpoly))
           cpoly) /\
        ring_polynomial r (poly_0 r:(1->num)->A) /\
        ring_powerseries r xpoly /\ ring_powerseries r S0 /\
        ring_powerseries r (poly_mul r xpoly xpoly) /\
        ring_powerseries r (poly_add r (poly_mul r xpoly xpoly) xpoly)`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY EXPAND_TAC ["f"; "xpoly"; "cpoly"; "S0"] THEN
        ASM_SIMP_TAC[RING_POLYNOMIAL_ADD; RING_POLYNOMIAL_MUL;
                     RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                       RING_POLYNOMIAL_0;
                     RING_POWERSERIES_ADD; RING_POWERSERIES_MUL;
                     RING_POWERSERIES_VAR; RING_POWERSERIES_CONST; RING_1;
                     RING_NEG; RING_ADD];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `poly_deriv (r:A ring) (f:(1->num)->A) =
        poly_add r
         (poly_add r
           (poly_add r (poly_mul r (cpoly:(1->num)->A) (xpoly:(1->num)->A))
                       (poly_mul r xpoly cpoly))
           cpoly)
         (poly_0 r)`
      ASSUME_TAC THENL
       [EXPAND_TAC "f" THEN
        ASM_SIMP_TAC[POLY_DERIV_ADD; POLY_DERIV_MUL] THEN
        MAP_EVERY EXPAND_TAC ["xpoly"; "cpoly"; "S0"] THEN
        REWRITE_TAC[POLY_DERIV_VAR; POLY_DERIV_CONST];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!b:A. b IN ring_carrier r
              ==> poly_evaluate r (f:(1->num)->A) (\v:1. b) =
                  ring_sub r (ring_add r (ring_mul r b b) b) t /\
                  poly_evaluate r (poly_deriv r f) (\v:1. b) =
                  ring_add r (ring_add r b b) (ring_1 r)`
      ASSUME_TAC THENL
       [X_GEN_TAC `b:A` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "f" THEN
        ASM_SIMP_TAC[POLY_EVALUATE_ADD; POLY_EVALUATE_MUL; POLY_EVALUATE_0] THEN
        MAP_EVERY EXPAND_TAC ["xpoly"; "cpoly"; "S0"] THEN
        ASM_SIMP_TAC[POLY_EVALUATE_VAR; POLY_EVALUATE_CONST; RING_1; RING_NEG;
                     RING_ADD] THEN
        REPEAT CONJ_TAC THEN RING_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(f:(1->num)->A) IN ring_carrier(poly_ring (r:A ring) (:1))`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `f:(1->num)->A`; `ring_0 r:A`]
        HENSEL_LEMMA_COMPLETE) THEN
      ASM_SIMP_TAC[RING_0] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [SUBGOAL_THEN
           `ring_sub r
             (ring_add r (ring_mul r (ring_0 r) (ring_0 r)) (ring_0 r))
                      t =
            ring_neg r (t:A)`
          SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
          MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN
           `ring_add r (ring_add r (ring_0 r) (ring_0 r)) (ring_1 r) =
            ring_1 (r:A ring)`
          SUBST1_TAC THENL [SIMP_TAC[RING_ADD_LZERO; RING_0; RING_1]; ALL_TAC]
            THEN
          FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
          SIMP_TAC[PROPER_IDEAL]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add r (ring_add r b b) (ring_1 r):A` THEN
      ASM_SIMP_TAC[RING_ADD; RING_1] THEN
      UNDISCH_TAC `poly_evaluate r (f:(1->num)->A) (\v:1. b) = ring_0 r` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_ADD] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN RING_TAC) in
  let LOCAL_APPROX_TIMES_SQUARE = prove
   (`!(r:A ring) m q x.
          DVR r /\ maximal_ideal r m /\ adically_complete r m /\
          ~(ring_of_num r 4 = ring_0 r) /\ q IN m /\ ~(q = ring_0 r) /\
          x IN ring_carrier r /\ ~(x = ring_0 r)
          ==> ?N. !z. z IN ring_carrier r /\ ring_sub r x z IN ideal_pow r m N
                      ==> ?y. y IN ring_carrier r /\ ~(y = ring_0 r) /\
                              z = ring_mul r x (ring_mul r y y)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (r:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    ABBREV_TAC `w = ring_mul r (ring_of_num r 4) (ring_mul r x q):A` THEN
    SUBGOAL_THEN `(w:A) IN ring_carrier r /\ ~(w = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; INTEGRAL_DOMAIN_MUL_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ideal_generated r {w:A}`]
      DVR_IDEAL_MAXIMAL_POW) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `z:A` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_divides r (w:A) (ring_sub r x z)` MP_TAC THENL
     [ASM_MESON_TAC[IN_IDEAL_GENERATED_SING_EQ]; ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC o
      CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_neg r (ring_mul r q u):A`]
      LOCAL_SQUARE_ONE_PLUS_FOUR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
      REWRITE_TAC[PROPER_IDEAL] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_1 r:A = ring_mul r (ring_of_num r 4) (ring_mul r q u)`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_mul r (ring_0 r) (ring_0 r):A =
          ring_add r (ring_1 r)
           (ring_mul r (ring_of_num r 4) (ring_neg r (ring_mul r q u)))` THEN
        RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[RING_OF_NUM] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
      UNDISCH_TAC `ring_sub r x z:A = ring_mul r w u` THEN
      EXPAND_TAC "w" THEN RING_TAC]) in
  prove
   (`!(k:A ring) (v:A->bool) kv d.
        number_field k /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
        d IN ring_carrier kv /\ ~(d = ring_0 kv)
        ==> ?d' c. d' IN ring_carrier k /\
                   c IN ring_carrier kv /\ ~(c = ring_0 kv) /\
                   finite_adele_map (ring_of_integers k,k) I d' v =
                   ring_mul kv d (ring_pow kv c 2)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
    SUBGOAL_THEN `dedekind_domain(ring_of_integers k:A ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal (ring_of_integers k) (v:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    SUBGOAL_THEN `?p0:A. p0 IN v /\ ~(p0 = ring_0 k)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `v:A->bool`]
        IN_RING_IDEAL_0) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p0:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `v:A->bool`]
      DEDEKIND_ADIC_COMPLETION_APPROX) THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      FINITE_ADELE_MAP_INTEGRAL_COMPONENT) THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `v:A->bool`]
      DEDEKIND_ADIC_COMPLETION) THEN
    MP_TAC(ISPECL [`adic_completion_ring (ring_of_integers k) (v:A->bool)`;
                   `d:(num->A->bool)#(num->A->bool)->bool`]
      INTEGRAL_FRACTION_RING_DENOMINATOR) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ABBREV_TAC `R = adic_completion_ring (ring_of_integers k) (v:A->bool)` THEN
    ABBREV_TAC `f = adic_completion_ring_map (ring_of_integers k) (v:A->bool)`
      THEN
    ABBREV_TAC `m = ideal_generated R (IMAGE (f:A->num->A->bool) v)` THEN
    ABBREV_TAC `j = ring_fractionate R {a:num->A->bool | ring_regular R a}` THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A->bool` (X_CHOOSE_THEN
      `b:num->A->bool` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN STRIP_ASSUME_TAC THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `integral_domain (R:(num->A->bool) ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR_IMP_DEDEKIND; DEDEKIND_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_monomorphism(R,fraction_ring R) (j:(num->A->bool)->
        (num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL
     [EXPAND_TAC "j" THEN REWRITE_TAC[fraction_ring] THEN
      SIMP_TAC[RING_MONOMORPHISM_FRACTIONATE_GEN; RING_MULTSYS_REGULAR;
               SUBSET_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num R 4 = ring_0 (R:(num->A->bool) ring))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `4` o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
        MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
        check (fun th -> rand(concl th) = `f:A->num->A->bool`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `R:(num->A->bool) ring`;
                     `f:A->num->A->bool`;
                     `ring_of_num (ring_of_integers k) 4:A`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS; NUMBER_FIELD_RING_OF_NUM_EQ_0] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->num->A->bool) p0 IN m /\ ~(f p0 = ring_0 R)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "m" THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
        CONJ_TAC THENL [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
          RING_HOMOMORPHISM_IN_CARRIER]; ASM SET_TAC[]];
        MP_TAC(ISPECL [`ring_of_integers k:A ring`; `R:(num->A->bool) ring`;
                       `f:A->num->A->bool`; `p0:A`] RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(b:num->A->bool) IN ring_carrier R /\ ~(b = ring_0 R)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) b IN
      ring_carrier(fraction_ring(R:(num->A->bool) ring)) /\
      ~(j b = ring_0(fraction_ring R))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
          RING_HOMOMORPHISM_IN_CARRIER];
        MP_TAC(ISPECL
         [`R:(num->A->bool) ring`; `fraction_ring(R:(num->A->bool) ring)`;
          `j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `b:num->A->bool`] RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(a:num->A->bool = ring_0 R)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `integral_domain(fraction_ring(R:(num->A->bool) ring))`
      ASSUME_TAC THENL
       [EXPAND_TAC "R" THEN MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN
        MATCH_MP_TAC FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) (ring_0 R) =
        ring_0(fraction_ring R)`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`R:(num->A->bool) ring`; `fraction_ring(R:(num->A->bool) ring)`;
          `j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `ring_0 R:num->A->bool`] RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[RING_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`fraction_ring(R:(num->A->bool) ring)`;
        `d:(num->A->bool)#(num->A->bool)->bool`;
        `(j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) b`]
       INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:(num->A->bool) ring`; `m:(num->A->bool)->bool`;
                   `(f:A->num->A->bool) p0`; `ring_mul R a b:num->A->bool`]
      LOCAL_APPROX_TIMES_SQUARE) THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ring_mul R a b:num->A->bool`; `N:num`]) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(f:A->num->A->bool) a0`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
        RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:num->A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a0:A` THEN
    EXISTS_TAC `(j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool)
                  (ring_mul R b y)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
      ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
        RING_HOMOMORPHISM_IN_CARRIER; RING_MUL];
      MP_TAC(ISPECL [`R:(num->A->bool) ring`; `fraction_ring R:
        ((num->A->bool)#(num->A->bool)->bool) ring`;
        `j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `ring_mul R b y:num->A->bool`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> rand(concl th) = `j:(num->A->bool)->
        (num->A->bool)#(num->A->bool)->bool`)) THEN
    DISCH_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `(j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) a IN
      ring_carrier(fraction_ring R) /\
      j b IN ring_carrier(fraction_ring R) /\
      j y IN ring_carrier(fraction_ring R)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
        RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> rand(concl th) =
      `(j:(num->A->bool)->(num->A->bool)#(num->A->bool)->bool) a`)) THEN
    MATCH_MP_TAC(RING_RULE
     `!r x y z:B.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r (ring_mul r (ring_mul r x y) y) (ring_mul r z z) =
            ring_mul r x (ring_pow r (ring_mul r y z) 2)`) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Galois form (it is applied to K'/K quadratic and to M = K'L over K', both *)
(* Galois; the proof does not use the Galois hypothesis).                    *)
(* ------------------------------------------------------------------------- *)
let COMPLETION_FIBRE_FIELD_UNIQUE_PRIME =
  let FIELD_PRODUCT_RING_SING = prove
   (`!k (r:K->A ring).
          field(product_ring k r) /\ (!i. i IN k ==> field(r i))
          ==> ?j. k = {j}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `?j:K. j IN k` STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_IMP_NONTRIVIAL_RING) THEN
      REWRITE_TAC[TRIVIAL_PRODUCT_RING] THEN MESON_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `j:K` THEN
    REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `i:K` THEN
    EQ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    DISCH_TAC THEN ASM_CASES_TAC `i:K = j` THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `x = RESTRICTION k
            (\t:K. if t = j then ring_1(r t:A ring) else ring_0(r t))` THEN
    SUBGOAL_THEN `ring_unit (product_ring k (r:K->A ring)) x` MP_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN EXPAND_TAC "x" THEN
      REWRITE_TAC[PRODUCT_RING; cartesian_product; IN_ELIM_THM;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      CONJ_TAC THENL
       [SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1];
        DISCH_THEN(MP_TAC o C AP_THM `j:K`) THEN
        ASM_SIMP_TAC[RESTRICTION] THEN MATCH_MP_TAC FIELD_NONTRIVIAL THEN
        ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_UNIT_PRODUCT_RING; cartesian_product; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `i:K` o CONJUNCT2) THEN
      EXPAND_TAC "x" THEN ASM_SIMP_TAC[RESTRICTION; RING_UNIT_0] THEN
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN ASM_SIMP_TAC[]]) in
  prove
   (`!(k:A ring) (l:B ring) (h:A->B) (v:A->bool) kv.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
        field(completion_fibre (k,l) h v)
        ==> ?w. prime_fibre (k,l) h v = {w} /\
                ring_isomorphism
                  (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool),
                   fraction_ring(adic_completion_ring (ring_of_integers l) w))
                  (\x. x w) /\
                (!x. x IN ring_carrier l
                     ==> completion_fibre_map (k,l) h v x w =
                         finite_adele_map (ring_of_integers l,l) I x w) /\
                extension_degree
                  (kv,fraction_ring(adic_completion_ring
                                      (ring_of_integers l) w))
                  (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h v w) =
                extension_degree(k,l) h`,

    REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    SUBGOAL_THEN
     `!P:B->bool. P IN prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                  ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
                      field(fraction_ring(adic_completion_ring
                                           (ring_of_integers l) P))`
    ASSUME_TAC THENL
     [REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `P:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?w:B->bool. prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool) = {w}`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)`;
        `\P:B->bool. fraction_ring(adic_completion_ring
                                    (ring_of_integers (l:B ring)) P)`]
       FIELD_PRODUCT_RING_SING) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GSYM COMPLETION_FIBRE_PRIME_FIBRE]; REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:B->bool` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASSUME_TAC(REWRITE_RULE[prime_fibre] (ASSUME
     `(w:B->bool) IN
      prime_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool)`)) THEN
    SUBGOAL_THEN
     `ring_isomorphism
       (completion_fibre (k:A ring,l:B ring) (h:A->B) (v:A->bool),
        fraction_ring(adic_completion_ring (ring_of_integers l) w))
       (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w)`
    ASSUME_TAC THENL
     [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\P:B->bool. fraction_ring(adic_completion_ring
                                                 (ring_of_integers l) P)`;
                     `w:B->bool`] RING_ISOMORPHISM_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `w:B->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[completion_fibre_map; RESTRICTION]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`]
      FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`]
      EXTENSION_DEGREE_COMPLETION_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`completion_fibre_hom (k,l) (h:A->B) v`;
      `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (v:A->bool))`;
      `completion_fibre (k,l) (h:A->B) v`;
      `fraction_ring(adic_completion_ring (ring_of_integers l) (w:B->bool))`]
     EXTENSION_DEGREE_TOWER_LAW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    ASM_SIMP_TAC[EXTENSION_DEGREE_ISOMORPHISM; MULT_CLAUSES] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EXTENSION_DEGREE_EQ_IMAGE THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[completion_fibre_hom; RESTRICTION] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness and the K_v-iso to K_v[X]/(X^2 - d). The iso is stated by its  *)
(* content: the fibre is one prime and [K'_v:K_v] = 2 (the image of r is     *)
(* then a root of X^2 - d generating K'_v).                                  *)
(* ------------------------------------------------------------------------- *)
let QUADRATIC_UNIQUE_PRIME_NONSQUARE =
  let QUADRATIC_LOCAL_DEGREE_ONE_SQUARE = prove
   (`!(k:A ring) (k':C ring) (h:A->C) (v:A->bool) d r P.
     number_field k /\ number_field k' /\ ring_homomorphism(k,k') h /\
     d IN ring_carrier k /\ r IN ring_carrier k' /\ ring_pow k' r 2 = h d /\
     prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
     prime_ideal (ring_of_integers k') P /\ IMAGE h v SUBSET P /\
     extension_degree
      (fraction_ring(adic_completion_ring (ring_of_integers k) v),
       fraction_ring(adic_completion_ring (ring_of_integers k') P))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers k')
                                 h v P) = 1
     ==> ?c. c IN ring_carrier
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) v)) /\
             ring_pow (fraction_ring(adic_completion_ring
                                       (ring_of_integers k) v)) c 2 =
             finite_adele_map (ring_of_integers k,k) I d v`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `h:A->C`; `v:A->bool`;
                   `P:C->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `k':C ring`; `I:C->C`; `P:C->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `I:A->A`; `v:A->bool`]
      COMPLETION_FIBRE_HOMOMORPHISMS) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I] THEN STRIP_TAC THEN
    ABBREV_TAC `f = adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers k') (h:A->C) v P` THEN
    MP_TAC(ISPECL
     [`f:((num->A->bool)#(num->A->bool)->bool)->
         ((num->C->bool)#(num->C->bool)->bool)`;
      `fraction_ring(adic_completion_ring (ring_of_integers k) (v:A->bool))`;
      `fraction_ring(adic_completion_ring (ring_of_integers k') (P:C->bool))`]
     EXTENSION_DEGREE_EQ_1) THEN
    ASM_SIMP_TAC[field_extension;
                 FIELD_ADIC_COMPLETION_FRACTION_RING_INTEGERS] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers k',k') I (r:C) P IN
      IMAGE f (ring_carrier (fraction_ring(adic_completion_ring
                                (ring_of_integers k) (v:A->bool))))`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k':C ring`;
        `fraction_ring(adic_completion_ring (ring_of_integers k') (P:C->bool))`;
        `\a:C. finite_adele_map (ring_of_integers k',k') I a P`; `r:C`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "ring_monomorphism" with Failure _ -> false)) THEN
    ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`;
        `fraction_ring(adic_completion_ring (ring_of_integers k) (v:A->bool))`;
        `\a:A. finite_adele_map (ring_of_integers k,k) I a v`; `d:A`]
       RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism
       (fraction_ring(adic_completion_ring (ring_of_integers k) (v:A->bool)),
        fraction_ring(adic_completion_ring (ring_of_integers k') (P:C->bool)))
       f`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POW] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o
      check (fun th -> concl th = `ring_pow k' (r:C) 2 = h(d:A)`)) THEN
    MP_TAC(ISPECL [`k':C ring`;
        `fraction_ring(adic_completion_ring (ring_of_integers k') (P:C->bool))`;
        `\a:C. finite_adele_map (ring_of_integers k',k') I a P`]
       RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers k) (v:A->bool))`;
      `fraction_ring(adic_completion_ring (ring_of_integers k') (P:C->bool))`;
      `f:((num->A->bool)#(num->A->bool)->bool)->
         ((num->C->bool)#(num->C->bool)->bool)`]
     RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[]) in
  prove
   (`!(k:A ring) (k':C ring) (h:A->C) (v:A->bool) kv d r.
        number_field k /\ number_field k' /\ ring_homomorphism(k,k') h /\
        extension_degree(k,k') h = 2 /\
        d IN ring_carrier k /\ r IN ring_carrier k' /\
        ring_pow k' r 2 = h d /\
        prime_ideal (ring_of_integers k) v /\
        ~(v = {ring_0(ring_of_integers k)}) /\
        kv = fraction_ring(adic_completion_ring (ring_of_integers k) v) /\
        ~(?c. c IN ring_carrier kv /\
              ring_pow kv c 2 = finite_adele_map (ring_of_integers k,k) I d v)
        ==> ?vv. prime_fibre (k,k') h v = {vv} /\
                 extension_degree
                   (kv,fraction_ring(adic_completion_ring
                                       (ring_of_integers k') vv))
                   (adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers k') h v vv) = 2`,
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `h:A->C`; `v:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!P. P IN {P | prime_ideal (ring_of_integers k') P /\
                    IMAGE (h:A->C) v SUBSET P}
          ==> 2 <= extension_degree
                    (fraction_ring(adic_completion_ring (ring_of_integers k) v),
                     fraction_ring
                      (adic_completion_ring (ring_of_integers k') P))
                    (adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers k') h v P)`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:C->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `h:A->C`; `v:A->bool`; `d:A`;
                     `r:C`; `P:C->bool`] QUADRATIC_LOCAL_DEGREE_ONE_SQUARE) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `h:A->C`; `v:A->bool`;
                     `P:C->bool`] NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
      MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `h:A->C`; `v:A->bool`;
                     `P:C->bool`] NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
      STRIP_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ARITH_RULE `2 <= n <=> ~(n = 0) /\ ~(n = 1)`; MULT_EQ_0] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `h:A->C`; `v:A->bool`]
      NUMBER_FIELD_RELATIVE_LOCAL_DEGREES) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY] o
      check (is_neg o concl)) THEN
    DISCH_THEN(X_CHOOSE_TAC `vv:C->bool`) THEN EXISTS_TAC `vv:C->bool` THEN
    SUBGOAL_THEN
     `{P | prime_ideal (ring_of_integers k') P /\ IMAGE (h:A->C) v SUBSET P} =
      {vv}`
    ASSUME_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_SING] THEN
      X_GEN_TAC `P:C->bool` THEN
      EQ_TAC THENL [ALL_TAC; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
      DISCH_TAC THEN ASM_CASES_TAC `P:C->bool = vv` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `~(vv:C->bool = P)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`{vv:C->bool,P}`;
         `{P | prime_ideal (ring_of_integers k') P /\
              IMAGE (h:A->C) v SUBSET P}`;
        `\P. extension_degree
               (fraction_ring(adic_completion_ring (ring_of_integers k) v),
                fraction_ring(adic_completion_ring (ring_of_integers k') P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers k') (h:A->C) v P)`]
       NSUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC[NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; INSERT_SUBSET; EMPTY_SUBSET] THEN
      ASM_SMT_TAC[ARITH_RULE `2 <= a /\ 2 <= b /\ a + b + 0 <= 2 ==> F`];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[prime_fibre] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "nsum"
       with Failure _ -> false))) THEN
    ASM_REWRITE_TAC[NSUM_SING]);;
