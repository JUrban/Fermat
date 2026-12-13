(* ========================================================================= *)
(* Commuting operators have commuting period matrices.                       *)
(*                                                                           *)
(* Let Xs be a basis of a vector space over a field of characteristic 0 and  *)
(* h, h' commuting endomorphisms that act on Xs by integer matrices n, n'.   *)
(* Then the integer matrices commute: MODULE_ENDOMORPHISMS_COMMUTE_INTEGER_  *)
(* MATRICES. If moreover lam is a family of complex row vectors indexed by   *)
(* Xs whose real span is everything, and s, s' are complex matrices with     *)
(* lam x * s = sum_y n x y * lam y and likewise for s', n', then s and s'    *)
(* commute: PERIOD_MATRICES_COMMUTE (the row lam x * (s * s') is computed in *)
(* PERIOD_MATRIX_PRODUCT_ROW). For the rational Tate module of an abelian    *)
(* group with a Tate basis Xs this removes the hypothesis "the matrices Sm   *)
(* commute" from RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIOD_DATA: the theorem   *)
(* RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIODS has the commutation of the       *)
(* operators on the group only.                                              *)
(* ========================================================================= *)

let mg_lat_commute_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_lat_indep.ml";;
type_invention_error := true;;

let mg_lat_commute_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two commuting endomorphisms of a module with a finite basis Xs, over a    *)
(* ring of characteristic 0, that act on Xs by integer matrices: the         *)
(* matrices commute.                                                         *)
(* ------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISMS_COMMUTE_INTEGER_MATRICES = prove
 (`!(l:L ring) (W:B group) (e:L->B->B) (Xs:B->bool) (h:B->B) (h':B->B)
    (n:B->B->int) (n':B->B->int).
        ring_char l = 0 /\ module l (W,e) /\ FINITE Xs /\
        module_basis l (W,e) Xs /\
        module_homomorphism l ((W,e),(W,e)) h /\
        module_homomorphism l ((W,e),(W,e)) h' /\
        (!x. x IN Xs
             ==> h x = group_sum W Xs (\y. e (ring_of_int l (n x y)) y)) /\
        (!x. x IN Xs
             ==> h' x = group_sum W Xs (\y. e (ring_of_int l (n' x y)) y)) /\
        (!x. x IN Xs ==> h (h' x) = h' (h x))
        ==> !x z. x IN Xs /\ z IN Xs
                  ==> isum Xs (\y. n' x y * n y z) =
                      isum Xs (\y. n x y * n' y z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hn") (CONJUNCTS_THEN2 (LABEL_TAC "hn'")
       (LABEL_TAC "comm"))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  X_GEN_TAC `x:B` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `(W:B group,e:L->B->B)`; `Xs:B->bool`;
    `\z:B. ring_of_int (l:L ring)
             (isum Xs (\y. (n':B->B->int) x y * (n:B->B->int) y z))`;
    `\z:B. ring_of_int (l:L ring)
             (isum Xs (\y. (n:B->B->int) x y * (n':B->B->int) y z))`]
   MODULE_BASIS_COORDINATES_UNIQUE) THEN
  ASM_REWRITE_TAC[FST; SND; RING_OF_INT] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_OF_INT_EQ_CHAR_0 th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`; `W:B group`; `e:L->B->B`; `Xs:B->bool`; `h:B->B`;
    `n:B->B->int`; `(n':B->B->int) x`]
   MODULE_HOMOMORPHISM_INTEGER_MATRIX_VECTOR) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `W:B group`; `e:L->B->B`; `Xs:B->bool`; `h':B->B`;
    `n':B->B->int`; `(n:B->B->int) x`]
   MODULE_HOMOMORPHISM_INTEGER_MATRIX_VECTOR) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REMOVE_THEN "hn" (MP_TAC o SPEC `x:B`) THEN
  REMOVE_THEN "hn'" (MP_TAC o SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Rows lam x indexed by Xs with coordinates in a finite set js, and two     *)
(* matrices s, s' on js with lam x * s = sum_y n x y * lam y and the same    *)
(* for s', n' (n, n' integer matrices on Xs): the row lam x * (s * s') has   *)
(* the integer matrix n * n'.                                                *)
(* ------------------------------------------------------------------------- *)

let PERIOD_MATRIX_PRODUCT_ROW = prove
 (`!(Xs:P->bool) (js:J->bool) (n:P->P->int) (n':P->P->int)
    (lam:P->J->complex) (s:J->J->complex) (s':J->J->complex) x c.
        FINITE Xs /\ FINITE js /\
        (!x j. x IN Xs /\ j IN js
               ==> vsum js (\a. lam x a * s a j) =
                   vsum Xs (\y. Cx(real_of_int(n x y)) * lam y j)) /\
        (!x j. x IN Xs /\ j IN js
               ==> vsum js (\a. lam x a * s' a j) =
                   vsum Xs (\y. Cx(real_of_int(n' x y)) * lam y j)) /\
        x IN Xs /\ c IN js
        ==> vsum js (\a. lam x a * vsum js (\b. s a b * s' b c)) =
            vsum Xs (\z. Cx(real_of_int(isum Xs (\y. n x y * n' y z))) *
                         lam z c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hs") (CONJUNCTS_THEN2 (LABEL_TAC "hs'")
     STRIP_ASSUME_TAC)))) THEN
  TRANS_TAC EQ_TRANS
   `vsum js (\b:J. vsum js (\a. (lam:P->J->complex) x a *
                                (s:J->J->complex) a b) *
                   (s':J->J->complex) b c)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum js (\b:J. vsum Xs (\y:P. Cx(real_of_int((n:P->P->int) x y)) *
                                 (lam:P->J->complex) y b) *
                   (s':J->J->complex) b c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:J` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "hs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs (\y:P. Cx(real_of_int((n:P->P->int) x y)) *
                   vsum js (\b:J. (lam:P->J->complex) y b *
                                  (s':J->J->complex) b c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs (\y:P. Cx(real_of_int((n:P->P->int) x y)) *
                   vsum Xs (\z:P. Cx(real_of_int((n':P->P->int) y z)) *
                                  (lam:P->J->complex) z c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "hs'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs (\z:P. vsum Xs (\y:P. Cx(real_of_int((n:P->P->int) x y)) *
                                  Cx(real_of_int((n':P->P->int) y z))) *
                   (lam:P->J->complex) z c)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:P` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; VSUM_CX; int_isum; int_mul_th]]);;

(* ------------------------------------------------------------------------- *)
(* If the rows lam x span over the reals and the integer matrices commute,   *)
(* the matrices s and s' commute.                                            *)
(* ------------------------------------------------------------------------- *)

let PERIOD_MATRICES_COMMUTE = prove
 (`!(Xs:P->bool) (js:J->bool) (n:P->P->int) (n':P->P->int)
    (lam:P->J->complex) (s:J->J->complex) (s':J->J->complex).
        FINITE Xs /\ FINITE js /\
        (!u:J->complex.
            ?r:P->real.
                !j. j IN js ==> u j = vsum Xs (\y. Cx(r y) * lam y j)) /\
        (!x j. x IN Xs /\ j IN js
               ==> vsum js (\a. lam x a * s a j) =
                   vsum Xs (\y. Cx(real_of_int(n x y)) * lam y j)) /\
        (!x j. x IN Xs /\ j IN js
               ==> vsum js (\a. lam x a * s' a j) =
                   vsum Xs (\y. Cx(real_of_int(n' x y)) * lam y j)) /\
        (!x z. x IN Xs /\ z IN Xs
               ==> isum Xs (\y. n' x y * n y z) =
                   isum Xs (\y. n x y * n' y z))
        ==> !a c. a IN js /\ c IN js
                  ==> vsum js (\b. s a b * s' b c) =
                      vsum js (\b. s' a b * s b c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (CONJUNCTS_THEN2 (LABEL_TAC "hs")
     (CONJUNCTS_THEN2 (LABEL_TAC "hs'") (LABEL_TAC "nn")))))) THEN
  SUBGOAL_THEN
   `!x c. x IN Xs /\ c IN js
          ==> vsum js (\a:J. (lam:P->J->complex) x a *
                             vsum js (\b. (s:J->J->complex) a b *
                                          (s':J->J->complex) b c)) =
              vsum js (\a. lam x a * vsum js (\b. s' a b * s b c))`
  (LABEL_TAC "rows") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`Xs:P->bool`; `js:J->bool`; `n:P->P->int`; `n':P->P->int`;
      `lam:P->J->complex`; `s:J->J->complex`; `s':J->J->complex`;
      `x:P`; `c:J`] PERIOD_MATRIX_PRODUCT_ROW) THEN
    MP_TAC(ISPECL
     [`Xs:P->bool`; `js:J->bool`; `n':P->P->int`; `n:P->P->int`;
      `lam:P->J->complex`; `s':J->J->complex`; `s:J->J->complex`;
      `x:P`; `c:J`] PERIOD_MATRIX_PRODUCT_ROW) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `z:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "nn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a0:J`; `c:J`] THEN STRIP_TAC THEN
  REMOVE_THEN "span" (MP_TAC o SPEC
   `\j:J. if j = a0 then Cx(&1) else Cx(&0)`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:P->real` (LABEL_TAC "r")) THEN
  SUBGOAL_THEN
   `!q:J->complex.
        q a0 =
        vsum Xs (\y:P. Cx(r y) *
                       vsum js (\a:J. (lam:P->J->complex) y a * q a))`
  (LABEL_TAC "col") THENL
   [X_GEN_TAC `q:J->complex` THEN
    TRANS_TAC EQ_TRANS
     `vsum js (\a:J. (if a = a0 then Cx(&1) else Cx(&0)) *
                     (q:J->complex) a)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_DELTA_COMPLEX_MUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum js (\a:J. vsum Xs (\y:P. Cx(r y) * (lam:P->J->complex) y a) *
                     (q:J->complex) a)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:J` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "r" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "col" (fun th ->
    GEN_REWRITE_TAC LAND_CONV
     [BETA_RULE(SPEC
       `\a:J. vsum js (\b:J. (s:J->J->complex) a b *
                             (s':J->J->complex) b c)` th)] THEN
    GEN_REWRITE_TAC RAND_CONV
     [BETA_RULE(SPEC
       `\a:J. vsum js (\b:J. (s':J->J->complex) a b *
                             (s:J->J->complex) b c)` th)]) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN
  USE_THEN "rows" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rational Tate module of an abelian group gr with a Tate basis Xs:     *)
(* two commuting endomorphisms of gr that act on Xs by integer matrices have *)
(* commuting integer matrices.                                               *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_INTEGER_MATRICES_COMMUTE = prove
 (`!(gr:A group) p (Xs:(num->A)->bool) (f:A->A) (f':A->A)
    (n:(num->A)->(num->A)->int) (n':(num->A)->(num->A)->int).
        prime p /\ abelian_group gr /\ FINITE Xs /\
        Xs SUBSET group_carrier (tate_module gr p) /\
        (!c. (!x. x IN Xs ==> c x < p) /\
             group_sum gr Xs (\x. group_pow gr (x 1) (c x)) = group_id gr
             ==> !x. x IN Xs ==> c x = 0) /\
        (!m. {z | z IN group_carrier gr /\
                  group_pow gr z (p EXP m) = group_id gr}
             HAS_SIZE p EXP (m * CARD Xs)) /\
        group_homomorphism (gr,gr) f /\ group_homomorphism (gr,gr) f' /\
        (!x. x IN group_carrier gr ==> f (f' x) = f' (f x)) /\
        (!x m. x IN Xs
               ==> f (x m) =
                   group_sum gr Xs (\y. group_zpow gr (y m) (n x y))) /\
        (!x m. x IN Xs
               ==> f' (x m) =
                   group_sum gr Xs (\y. group_zpow gr (y m) (n' x y)))
        ==> !x z. x IN Xs /\ z IN Xs
                  ==> isum Xs (\y. n' x y * n y z) =
                      isum Xs (\y. n x y * n' y z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "comm") (CONJUNCTS_THEN2
        (LABEL_TAC "fn") (LABEL_TAC "fn'"))))))))))) THEN
  SUBGOAL_THEN `ring_char (padic_number_field p) = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC PADIC_NUMBER_FIELD_CHAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module (padic_number_field p) (rational_tate_module (gr:A group) p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RATIONAL_TATE_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y m. y IN group_carrier (FST(rational_tate_module gr p))
          ==> (y:num->A) m IN group_carrier gr`
  (LABEL_TAC "c1") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `y:num->A`]
      IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN Xs
        ==> (x:num->A) IN group_carrier (FST(rational_tate_module gr p))`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`gr:A group`; `p:num`; `x:num->A`]
      TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `Xs SUBSET group_carrier (tate_module (gr:A group) p)` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:num->A`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_basis (padic_number_field p)
      (rational_tate_module (gr:A group) p) Xs`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
    REWRITE_TAC[module_basis; PAIR] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RATIONAL_TATE_MODULE_INDEPENDENT;
      MATCH_MP_TAC RATIONAL_TATE_MODULE_SPAN] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (padic_number_field p)
     (rational_tate_module gr p,rational_tate_module gr p)
     (\y m. (f:A->A) (y m)) /\
    module_homomorphism (padic_number_field p)
     (rational_tate_module gr p,rational_tate_module gr p)
     (\y m. (f':A->A) (y m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RATIONAL_TATE_MODULE_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`padic_number_field p`; `FST(rational_tate_module (gr:A group) p)`;
    `SND(rational_tate_module (gr:A group) p)`; `Xs:(num->A)->bool`;
    `\(y:num->A) (m:num). (f:A->A) (y m)`;
    `\(y:num->A) (m:num). (f':A->A) (y m)`;
    `n:(num->A)->(num->A)->int`; `n':(num->A)->(num->A)->int`]
   MODULE_ENDOMORPHISMS_COMMUTE_INTEGER_MATRICES) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`gr:A group`; `p:num`; `Xs:(num->A)->bool`; `f:A->A`; `x:num->A`;
      `(n:(num->A)->(num->A)->int) x`]
     RATIONAL_TATE_MODULE_INTEGER_MATRIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    USE_THEN "fn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`gr:A group`; `p:num`; `Xs:(num->A)->bool`; `f':A->A`; `x:num->A`;
      `(n':(num->A)->(num->A)->int) x`]
     RATIONAL_TATE_MODULE_INTEGER_MATRIX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    USE_THEN "fn'" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    USE_THEN "comm" MATCH_MP_TAC THEN
    USE_THEN "c1" MATCH_MP_TAC THEN
    USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem with period data, without the hypothesis that the matrices    *)
(* Sm i commute: it follows from the commutation of the operators op i.      *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIODS = prove
 (`!(gr:A group) p G (II:I->bool) (op:I->A->A) (Xs:(num->A)->bool)
    (N:I->(num->A)->(num->A)->int) (lam:(num->A)->num->complex)
    (Sm:I->num->num->real) (ph:num->complex).
        (prime p /\ abelian_group gr /\ 0 < G /\ Xs HAS_SIZE 2 * G /\
         Xs SUBSET group_carrier (tate_module gr p) /\
         (!c. (!x. x IN Xs ==> c x < p) /\
              group_sum gr Xs (\x. group_pow gr (x 1) (c x)) = group_id gr
              ==> !x. x IN Xs ==> c x = 0) /\
         (!n. {z | z IN group_carrier gr /\
                   group_pow gr z (p EXP n) = group_id gr}
              HAS_SIZE p EXP (n * (2 * G))) /\
         (!i. i IN II ==> group_homomorphism (gr,gr) (op i)) /\
         (!i i' x. i IN II /\ i' IN II /\ x IN group_carrier gr
                   ==> op i (op i' x) = op i' (op i x)) /\
         (?i. i IN II /\ !x. x IN group_carrier gr ==> op i x = x) /\
         (!i x n. i IN II /\ x IN Xs
                  ==> op i (x n) =
                      group_sum gr Xs
                       (\y. group_zpow gr (y n) (N i x y)))) /\
        (!i i'. i IN II /\ i' IN II
                ==> ?i''. i'' IN II /\
                          !x. x IN group_carrier gr
                              ==> op i'' x = op i (op i' x)) /\
        (!u:num->complex.
            ?r:(num->A)->real.
                !j. j < G ==> u j = vsum Xs (\y. Cx(r y) * lam y j)) /\
        (!r:(num->A)->real.
            (!j. j < G ==> vsum Xs (\y. Cx(r y) * lam y j) = Cx(&0))
            ==> !y. y IN Xs ==> r y = &0) /\
        (!i x j.
            i IN II /\ x IN Xs /\ j < G
            ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                vsum Xs (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
        (!c:num->complex.
            (!i. i IN II
                 ==> vsum {j | j < G}
                      (\j. vsum {a | a < G} (\a. ph a * Cx(Sm i a j)) * c j) =
                     Cx(&0))
            ==> !j. j < G ==> c j = Cx(&0))
        ==> ?b0 b1.
              ~(b0 = b1) /\
              module_basis
               (cohcarrier_heckedata_op_subalgebra (padic_number_field p)
                  (rational_tate_module gr p) II (\i y n. op i (y n)))
               (FST(rational_tate_module gr p),(\t y. t y)) {b0,b1}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`gr:A group`; `p:num`; `G:num`; `II:I->bool`; `op:I->A->A`;
    `Xs:(num->A)->bool`; `N:I->(num->A)->(num->A)->int`;
    `lam:(num->A)->num->complex`; `Sm:I->num->num->real`;
    `ph:num->complex`] RATIONAL_TATE_MODULE_RANK_TWO_OF_PERIOD_DATA) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  POP_ASSUM(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "span")
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "h")
       (K ALL_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `i':I`; `a:num`; `c:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Xs:(num->A)->bool`; `{j:num | j < G}`;
    `(N:I->(num->A)->(num->A)->int) i`;
    `(N:I->(num->A)->(num->A)->int) i'`;
    `lam:(num->A)->num->complex`;
    `\(a:num) (b:num). Cx((Sm:I->num->num->real) i a b)`;
    `\(a:num) (b:num). Cx((Sm:I->num->num->real) i' a b)`]
   PERIOD_MATRICES_COMMUTE) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[FINITE_NUMSEG_LT];
      USE_THEN "span" ACCEPT_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "h" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "h" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`gr:A group`; `p:num`; `Xs:(num->A)->bool`; `(op:I->A->A) i`;
        `(op:I->A->A) i'`; `(N:I->(num->A)->(num->A)->int) i`;
        `(N:I->(num->A)->(num->A)->int) i'`]
       RATIONAL_TATE_MODULE_INTEGER_MATRICES_COMMUTE) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_lat_commute_saved_interface;;
type_invention_error := mg_lat_commute_saved_tie;;
