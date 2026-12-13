(* ========================================================================= *)
(* Holomorphic maps with separated variables: a local inverse.               *)
(*                                                                           *)
(* For holomorphic functions Phi j i of one variable (j, i < n) on discs     *)
(* around points c j, the map G z = (sum over j of Phi j i (z j)) for i < n  *)
(* takes a product of n discs to n-tuples of complex numbers; its matrix of  *)
(* derivatives at the centre has the entries dPhi j i (c j). If that matrix  *)
(* is invertible, then G is one to one on a product of smaller discs and     *)
(* open at each of its points (COMPLEX_SEPARATED_INVERSE_FUNCTION): the      *)
(* inverse function theorem for such maps, for n-tuples that are functions   *)
(* on the numbers below n (only the entries below n matter), where n is a    *)
(* variable. This is the form in which sums of integrals of n differentials  *)
(* over n points of a curve are inverted.                                    *)
(*                                                                           *)
(*   COMPLEX_SEPARATED_MAP_SURJECTIVE: if the differences of the Phi j i     *)
(*     are within e |z - w| of a matrix M with an inverse N of entries at    *)
(*     most B, and n B n e <= 1/2, on closed discs of radius s, then the     *)
(*     image of the product of the discs covers a neighbourhood of the image *)
(*     of the centre (a contraction on the product of the discs).            *)
(*   COMPLEX_SEPARATED_MAP_INJECTIVE: under the same estimate G is one to    *)
(*     one on the product of the discs.                                      *)
(*   COMPLEX_SEPARATED_INVERSE_FUNCTION: the statement from derivatives.     *)
(*                                                                           *)
(* Library material. No new definitions.                                     *)
(* ========================================================================= *)

let complexseparated_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/cauchy.ml";;
type_invention_error := false;;
needs "Library/ring_det.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;

let complexseparated_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local surjectivity. The map x |-> x + N (w - (G (c + x) - G c)) is a      *)
(* contraction of the product of the closed discs of radius s around 0 in    *)
(* the supremum distance; its fixed point x gives G (c + x) - G c = w.       *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SEPARATED_MAP_SURJECTIVE =
  let fsp = prove
   (`!n s. mcomplete (funspace {j:num | j < n}
                        (submetric euclidean_metric (cball(Cx(&0),s)))) /\
           (!x. x IN mspace (funspace {j:num | j < n}
                        (submetric euclidean_metric (cball(Cx(&0),s)))) <=>
                (!j. j < n ==> x j IN cball(Cx(&0),s)) /\
                (!j. ~(j < n) ==> x j = ARB)) /\
           (!x y a. ~(n = 0) /\
                    x IN mspace (funspace {j:num | j < n}
                        (submetric euclidean_metric (cball(Cx(&0),s)))) /\
                    y IN mspace (funspace {j:num | j < n}
                        (submetric euclidean_metric (cball(Cx(&0),s))))
                    ==> (mdist (funspace {j:num | j < n}
                        (submetric euclidean_metric (cball(Cx(&0),s)))) (x,y)
                         <= a <=>
                         !j. j < n ==> dist(x j,y j) <= a))`,
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MCOMPLETE_FUNSPACE THEN
      MATCH_MP_TAC CLOSED_IN_MCOMPLETE_IMP_MCOMPLETE THEN
      REWRITE_TAC[MTOPOLOGY_EUCLIDEAN_METRIC; MCOMPLETE_EUCLIDEAN;
                  CLOSED_IN_EUCLIDEAN; CLOSED_CBALL];
      GEN_TAC THEN
      REWRITE_TAC[FUNSPACE; SUBMETRIC; EUCLIDEAN_METRIC; IN_ELIM_THM;
                  IN_EXTENSIONAL; INTER_UNIV; MBOUNDED_SUBMETRIC;
                  MBOUNDED_EUCLIDEAN] THEN
      EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(Cx(&0),s)` THEN
        REWRITE_TAC[BOUNDED_CBALL; INTER_SUBSET];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        ASM_MESON_TAC[]];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`{j:num | j < n}`;
                     `submetric euclidean_metric (cball(Cx(&0),s))`;
                     `x:num->complex`; `y:num->complex`; `a:real`]
             FUNSPACE_MDIST_LE) THEN
      ASM_REWRITE_TAC[SUBMETRIC; EUCLIDEAN_METRIC; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
        EXISTS_TAC `0` THEN ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]) in
  let tdiff = prove
   (`!n (c:num->complex) (Phi:num->num->complex->complex) (M:num->num->complex)
       (N:num->num->complex) B e D (w:num->complex) (x:num->complex) y j.
       (!i j. i < n /\ j < n ==> norm(N i j) <= B) /\
       (!i k. i < n /\ k < n
              ==> vsum {j | j < n} (\j. N i j * M j k) =
                  if i = k then Cx(&1) else Cx(&0)) /\
       (!i k. i < n /\ k < n
              ==> norm((Phi k i (c k + x k) - Phi k i (c k + y k)) -
                       M i k * (x k - y k)) <= e * D) /\
       j < n
       ==> norm((x j + vsum {i | i < n}
                   (\i. N j i * (w i - vsum {k | k < n}
                           (\k. Phi k i (c k + x k) - Phi k i (c k))))) -
                (y j + vsum {i | i < n}
                   (\i. N j i * (w i - vsum {k | k < n}
                           (\k. Phi k i (c k + y k) - Phi k i (c k))))))
           <= &n * B * (&n * (e * D))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z:num->complex. vsum {i | i < n}
         (\i. N j i * vsum {k | k < n} (\k. M i k * z k)) = z j`
    ASSUME_TAC THENL
     [GEN_TAC THEN SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
      TRANS_TAC EQ_TRANS
       `vsum {k | k < n}
             (\k. if k = j then (z:num->complex) j else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO] THEN
        TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);
        ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `((x:num->complex) j + vsum {i | i < (n:num)}
         (\i. (N:num->num->complex) j i *
              ((w:num->complex) i - vsum {k | k < n}
                 (\k. (Phi:num->num->complex->complex) k i
                        ((c:num->complex) k +
                   x k) - Phi k i (c k))))) -
      (y j + vsum {i | i < n}
         (\i. N j i * (w i - vsum {k | k < n}
                 (\k. Phi k i (c k + y k) - Phi k i (c k))))) =
      vsum {i | i < n} (\i. N j i * vsum {k | k < n}
         (\k. M i k * (x k - y k) -
              (Phi k i (c k + x k) - Phi k i (c k + y k))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; VSUM_SUB; VSUM_ADD;
                   COMPLEX_SUB_LDISTRIB; COMPLEX_ADD_LDISTRIB] THEN
      MATCH_ACCEPT_TAC(VECTOR_ARITH
       `!a b p q r s:real^2.
          (a + p - (q - r)) - (b + p - (s - r)) = a - b - (q - s)`);
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {i | i < n} (\i. B * (&n * (e * D)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]
       THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `sum {k | k < (n:num)} (\k. (e:real) * D)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_NORM_LE THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_SIMP_TAC[];
        SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_LE_REFL]];
      SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      REAL_ARITH_TAC]) in
  let inv0 = prove
   (`!n (M:num->num->complex) (N:num->num->complex) (u:num->complex).
       (!i k. i < n /\ k < n
              ==> vsum {j | j < n} (\j. M i j * N j k) =
                  if i = k then Cx(&1) else Cx(&0)) /\
       (!j. j < n ==> vsum {i | i < n} (\i. N j i * u i) = Cx(&0))
       ==> !k. k < n ==> u k = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n} (\j. (M:num->num->complex) k j *
          vsum {i | i < n} (\i. (N:num->num->complex) j i * (u:num->complex)
            i))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
      SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
      TRANS_TAC EQ_TRANS
       `vsum {i | i < n}
             (\i. if i = k then (u:num->complex) k else vec 0)` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM];
        MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO] THEN
        TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[])];
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      ASM_SIMP_TAC[IN_ELIM_THM; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]) in
  prove
   (`!n (c:num->complex) (Phi:num->num->complex->complex) (M:num->num->complex)
       (N:num->num->complex) B e s.
       &0 < s /\ &0 <= B /\ &0 <= e /\ &n * B * (&n * e) <= &1 / &2 /\
       (!i j. i < n /\ j < n ==> norm(N i j) <= B) /\
       (!i k. i < n /\ k < n
              ==> vsum {j | j < n} (\j. N i j * M j k) =
                  if i = k then Cx(&1) else Cx(&0)) /\
       (!i k. i < n /\ k < n
              ==> vsum {j | j < n} (\j. M i j * N j k) =
                  if i = k then Cx(&1) else Cx(&0)) /\
       (!j i z w. j < n /\ i < n /\ z IN cball(c j,s) /\ w IN cball(c j,s)
                  ==> norm((Phi j i z - Phi j i w) - M i j * (z - w))
                      <= e * norm(z - w))
       ==> ?d. &0 < d /\
               !w. (!i. i < n ==> norm(w i) < d)
                   ==> ?z. (!j. j < n ==> z j IN cball(c j,s)) /\
                           (!i. i < n
                                ==> vsum {j | j < n}
                                      (\j. Phi j i (z j) - Phi j i (c j)) = w
                                        i)`,
    INTRO_TAC "!n c Phi M N B e s; s B e nbe Nb NM MN lip" THEN
    ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[LT] THEN MESON_TAC[REAL_LT_01]; ALL_TAC] THEN
    EXISTS_TAC `s / (&2 * (&n * B + &1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 < &2 * (x + &1)`) THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
      ALL_TAC] THEN
    X_GEN_TAC `w:num->complex` THEN DISCH_THEN(LABEL_TAC "wd") THEN
    ABBREV_TAC `m = funspace {j:num | j < n}
                      (submetric euclidean_metric (cball(Cx(&0),s)))` THEN
    MP_TAC(SPECL [`n:num`; `s:real`] fsp) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cpl")
     (CONJUNCTS_THEN2 (LABEL_TAC "mem") (LABEL_TAC "md"))) THEN
    ABBREV_TAC `tf = \x:num->complex. \j. if j < n then x j + vsum {i | i < n}
         (\i. N j i * (w i - vsum {k | k < n}
                 (\k. Phi k i (c k + x k) - Phi k i (c k)))) else ARB` THEN
    SUBGOAL_THEN
     `!x y D j. (!k. k < n ==> norm((x:num->complex) k) <= s /\
                               norm((y:num->complex) k) <= s /\
                               norm(x k - y k) <= D) /\ j < n
                ==> norm((tf:(num->complex)->num->complex) x j - tf y j)
                    <= &n * B * (&n * (e * D))`
    (LABEL_TAC "td") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "tf" THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC tdiff THEN
      EXISTS_TAC `M:num->num->complex` THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `e * norm((x:num->complex) k - y k)` THEN CONJ_TAC THENL
       [USE_THEN "lip" (MP_TAC o SPECL
         [`k:num`; `i:num`; `(c:num->complex) k + (x:num->complex) k`;
          `(c:num->complex) k + (y:num->complex) k`]) THEN
        REWRITE_TAC[COMPLEX_RING `(c + x) - (c + y):complex = x - y`] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[IN_CBALL; dist; COMPLEX_RING `c - (c + x):complex = --x`;
                    NORM_NEG] THEN
        ASM_SMT_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN mspace m ==> (tf:(num->complex)->num->complex) x IN
      mspace m`
    (LABEL_TAC "self") THENL
     [X_GEN_TAC `x:num->complex` THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
      STRIP_TAC THEN CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THENL
       [MATCH_MP_TAC(NORM_ARITH
         `!a b:real^2 s. norm(a - b) <= s / &2 /\ norm(b) <= s / &2 ==> norm(a)
           <= s`) THEN
        EXISTS_TAC `(tf:(num->complex)->num->complex) (\k. Cx(&0)) j` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC `&n * (B:real) * (&n * (e * s))` THEN CONJ_TAC THENL
           [USE_THEN "td" MATCH_MP_TAC THEN
            ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_0; COMPLEX_SUB_RZERO;
                         REAL_LT_IMP_LE];
            MATCH_MP_TAC(REAL_ARITH
             `(&n * B * (&n * e)) * s <= &1 / &2 * s
              ==> &n * B * (&n * (e * s)) <= s / &2`) THEN
            MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
          EXPAND_TAC "tf" THEN ASM_REWRITE_TAC[] THEN
          REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_SUB_REFL] THEN
          REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0; VECTOR_SUB_RZERO;
                      VECTOR_ADD_LID] THEN
          MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC
           `sum {i | i < n} (\i. B * (s / (&2 * (&n * B + &1))))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC VSUM_NORM_LE THEN
            REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
            X_GEN_TAC `i:num` THEN DISCH_TAC THEN
            REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
            ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
            SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
            REWRITE_TAC[REAL_MUL_ASSOC] THEN
            SUBGOAL_THEN `!x. &0 <= x ==> x * (s / (&2 * (x + &1))) <= s / &2`
             (fun th -> MATCH_MP_TAC th THEN ASM_SIMP_TAC[REAL_LE_MUL;
               REAL_POS]) THEN
            REPEAT STRIP_TAC THEN
            REWRITE_TAC[prove(`!x:real s:real y:real. x * (s / y) = (x * s) /
              y`,
                            REWRITE_TAC[real_div; REAL_MUL_ASSOC])] THEN
            ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                         REAL_ARITH `&0 <= (x:real) ==> &0 < &2 * (x + &1)`]
                           THEN
            UNDISCH_TAC `&0 < (s:real)` THEN REAL_ARITH_TAC]];
        EXPAND_TAC "tf" THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(mspace m :(num->complex)->bool = {})`
    (LABEL_TAC "ne") THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `\j:num. if j < n then Cx(&0) else ARB` THEN
      USE_THEN "mem" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[CENTRE_IN_CBALL; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN mspace m /\ y IN mspace m
            ==> mdist m ((tf:(num->complex)->num->complex) x,tf y) <=
                &1 / &2 * mdist m (x,y)`
    (LABEL_TAC "con") THENL
     [MAP_EVERY X_GEN_TAC [`x:num->complex`; `y:num->complex`] THEN STRIP_TAC
       THEN
      USE_THEN "mem" (fun th ->
        STRIP_ASSUME_TAC(REWRITE_RULE[IN_CBALL; dist; COMPLEX_SUB_LZERO;
          NORM_NEG]
          (MATCH_MP (fst(EQ_IMP_RULE(SPEC `x:num->complex` th)))
                    (ASSUME `(x:num->complex) IN mspace m`))) THEN
        STRIP_ASSUME_TAC(REWRITE_RULE[IN_CBALL; dist; COMPLEX_SUB_LZERO;
          NORM_NEG]
          (MATCH_MP (fst(EQ_IMP_RULE(SPEC `y:num->complex` th)))
                    (ASSUME `(y:num->complex) IN mspace m`)))) THEN
      SUBGOAL_THEN
       `!j. j < n ==> dist((x:num->complex) j,y j) <= mdist m (x,y)`
      ASSUME_TAC THENL
       [USE_THEN "md" (MP_TAC o SPECL
         [`x:num->complex`; `y:num->complex`; `mdist m (x:num->complex,y)`])
           THEN
        ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_LE_REFL];
        ALL_TAC] THEN
      USE_THEN "md" (MP_TAC o SPECL
       [`(tf:(num->complex)->num->complex) x`;
         `(tf:(num->complex)->num->complex) y`;
        `&1 / &2 * mdist m (x:num->complex,y)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN USE_THEN "self" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[dist] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&n * B * (&n * (e * mdist m (x:num->complex,y)))` THEN
      CONJ_TAC THENL
       [USE_THEN "td" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[dist]) THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC(REAL_ARITH
         `(&n * B * (&n * e)) * D <= &1 / &2 * D
          ==> &n * B * (&n * (e * D)) <= &1 / &2 * D`) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[MDIST_POS_LE]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m:(num->complex)metric`; `tf:(num->complex)->num->complex`;
                   `&1 / &2`] BANACH_FIXPOINT_THM) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fix")) o CONJUNCT1) THEN
    USE_THEN "mem" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE
       [IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG]
        (MATCH_MP (fst(EQ_IMP_RULE(SPEC `x:num->complex` th)))
                  (ASSUME `(x:num->complex) IN mspace m`)))) THEN
    EXISTS_TAC `\j. (c:num->complex) j + x j` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_CBALL; dist; COMPLEX_RING `c - (c + x):complex = --x`;
                  NORM_NEG] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`n:num`; `M:num->num->complex`; `N:num->num->complex`;
      `\i. (w:num->complex) i - vsum {k | k < n}
             (\k. Phi k i (c k + (x:num->complex) k) - Phi k i (c k))`]
     inv0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "MN" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(COMPLEX_RING `!a v:complex. a + v = a ==> v = Cx(&0)`) THEN
      EXISTS_TAC `(x:num->complex) j` THEN
      USE_THEN "fix" (MP_TAC o C AP_THM `j:num`) THEN
      EXPAND_TAC "tf" THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(COMPLEX_RING `!a b:complex. a - b = Cx(&0) ==> b = a`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Injectivity under the same estimate, on any sets t j: the sum S of the    *)
(* distances of the entries of two points with the same image satisfies      *)
(* S <= (n B n e) S.                                                         *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SEPARATED_MAP_INJECTIVE = prove
 (`!n (Phi:num->num->complex->complex) (M:num->num->complex)
    (N:num->num->complex) B e (t:num->complex->bool).
        &0 <= B /\ &0 <= e /\ &n * B * (&n * e) <= &1 / &2 /\
        (!i j. i < n /\ j < n ==> norm(N i j) <= B) /\
        (!i k. i < n /\ k < n
               ==> vsum {j | j < n} (\j. N i j * M j k) =
                   if i = k then Cx(&1) else Cx(&0)) /\
        (!j i z w. j < n /\ i < n /\ z IN t j /\ w IN t j
                   ==> norm((Phi j i z - Phi j i w) - M i j * (z - w))
                       <= e * norm(z - w))
        ==> !z z'. (!j. j < n ==> z j IN t j /\ z' j IN t j) /\
                   (!i. i < n
                        ==> vsum {j | j < n} (\j. Phi j i (z j)) =
                            vsum {j | j < n} (\j. Phi j i (z' j)))
                   ==> !j. j < n ==> z j = z' j`,
  REPEAT GEN_TAC THEN INTRO_TAC "B e nbe Nb NM lip" THEN
  REPEAT GEN_TAC THEN INTRO_TAC "mem eq" THEN
  ABBREV_TAC
   `S = sum {k | k < n} (\k. norm((z:num->complex) k - z' k))` THEN
  SUBGOAL_THEN
   `!x:num->complex j.
        j < n
        ==> vsum {i | i < n}
              (\i. (N:num->num->complex) j i *
                   vsum {k | k < n} (\k. (M:num->num->complex) i k * x k)) =
            x j`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
    TRANS_TAC EQ_TRANS
     `vsum {k | k < n}
           (\k. if k = j then (x:num->complex) j else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "NM" (fun th -> ASM_SIMP_TAC[th]) THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n ==> norm((z:num->complex) j - z' j) <= &n * B * (e * S)`
  (LABEL_TAC "bd") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "inv" (fun th -> SUBST1_TAC(SYM(BETA_RULE(MP
     (SPECL [`\k:num. (z:num->complex) k - z' k`; `j:num`] th)
     (ASSUME `(j:num) < n`))))) THEN
    TRANS_TAC REAL_LE_TRANS `sum {i | i < n} (\i. B * (e * S))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      REAL_ARITH_TAC] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN
     `vsum {k | k < n}
        (\k. (M:num->num->complex) i k * ((z:num->complex) k - z' k)) =
      vsum {k | k < n}
        (\k. M i k * (z k - z' k) -
             ((Phi:num->num->complex->complex) k i (z k) -
              Phi k i (z' k)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `vsum {k | k < n}
          (\k. (Phi:num->num->complex->complex) k i ((z:num->complex) k) -
               Phi k i (z' k)) = Cx(&0)`
      ASSUME_TAC THENL
       [SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN
        REWRITE_TAC[COMPLEX_SUB_0] THEN
        USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SUB o rand o snd) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_RZERO];
      ALL_TAC] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [NORM_SUB] THEN
    USE_THEN "lip" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SUM_POS_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `S <= (&n * B * (&n * e)) * S` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `sum {k | k < n} (\k. &n * B * (e * S))` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "S" THEN MATCH_MP_TAC SUM_LE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "bd" (fun th ->
        MP_TAC(MATCH_MP th (ASSUME `(k:num) < n`))) THEN
      EXPAND_TAC "S" THEN REWRITE_TAC[];
      SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `S = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&n * B * (&n * e)`; `&1 / &2`; `S:real`]
      REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  USE_THEN "bd" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The inverse function theorem for holomorphic maps with separated          *)
(* variables: if the matrix of the derivatives dPhi j i (c j) is invertible, *)
(* the map z |-> (sum over j of Phi j i (z j)) is one to one on a product of *)
(* discs around the c j and open at each of its points. The estimate of the  *)
(* two theorems above holds on small discs since the derivatives are         *)
(* continuous at the centres; the inverse matrix is the adjugate over the    *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_SEPARATED_INVERSE_FUNCTION =
  let matinv = prove
   (`!n (A:num->num->complex).
       ~(ring_det complex_ring {i | i < n} A = ring_0 complex_ring)
       ==> ?N. (!i k. i < n /\ k < n
                      ==> vsum {j | j < n} (\j. N i j * A j k) =
                          if i = k then Cx(&1) else Cx(&0)) /\
               (!i k. i < n /\ k < n
                      ==> vsum {j | j < n} (\j. A i j * N j k) =
                          if i = k then Cx(&1) else Cx(&0))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_TAC THEN
    EXISTS_TAC
     `\i j. ring_cofactor complex_ring {i | i < n}
              (A:num->num->complex) j i *
            inv(ring_det complex_ring {i | i < n} A)` THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                     `A:num->num->complex`; `i:num`; `k:num`]
        RING_DET_ADJUGATE_COLUMNS) THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `(a * b) * c:complex = b * (a * c)`];
      MP_TAC(ISPECL [`complex_ring`; `{i:num | i < n}`;
                     `A:num->num->complex`; `i:num`; `k:num`]
        RING_DET_ADJUGATE_ROWS) THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `a * (b * c):complex = c * (a * b)`]] THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; COMPLEX_RING_CLAUSES; IN_UNIV;
                 COMPLEX_RING_SUM; VSUM_COMPLEX_LMUL] THEN
    DISCH_THEN(K ALL_TAC) THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LINV; COMPLEX_MUL_RZERO]) in
  let lip = prove
   (`!(f:complex->complex) f' c r e.
       &0 < r /\ &0 < e /\
       (!z. z IN ball(c,r) ==> (f has_complex_derivative f' z) (at z)) /\
       f' continuous at c
       ==> ?s. &0 < s /\ s <= r /\
               !z w. z IN ball(c,s) /\ w IN ball(c,s)
                     ==> norm((f z - f w) - f' c * (z - w))
                         <= e * norm(z - w)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [continuous_at]) THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s0:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min (s0:real) r` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    MP_TAC(ISPECL [`\z. (f:complex->complex) z - (f':complex->complex) c * z`;
                   `\z. (f':complex->complex) z - f' c`;
                   `ball(c:complex,min s0 r)`; `e:real`]
      COMPLEX_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[CONVEX_BALL] THEN ANTS_TAC THENL
     [X_GEN_TAC `x:complex` THEN REWRITE_TAC[IN_BALL; REAL_LT_MIN] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_SUB THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_LINEAR; ETA_AX] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL];
        REWRITE_TAC[GSYM dist] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[DIST_SYM]];
      DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`z:complex`; `w:complex`] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`z:complex`; `w:complex`]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING]) in
  let dcont = prove
   (`!(Phi:complex->complex) dPhi c r.
       &0 < r /\
       (!z. z IN ball(c,r) ==> (Phi has_complex_derivative dPhi z) (at z))
       ==> dPhi continuous at c`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(complex_derivative Phi) holomorphic_on ball(c:complex,r)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
      ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_OPEN] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`complex_derivative Phi`; `r:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
      ASM_MESON_TAC[DIST_SYM];
      MP_TAC(ISPECL [`complex_derivative Phi`; `ball(c:complex,r)`]
        CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
      ASM_SIMP_TAC[OPEN_BALL; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_BALL]]) in
  prove
   (`!n (c:num->complex) (r:num->real) (Phi:num->num->complex->complex)
      (dPhi:num->num->complex->complex).
        (!j. j < n ==> &0 < r j) /\
        (!j i z. j < n /\ i < n /\ z IN ball(c j,r j)
                 ==> (Phi j i has_complex_derivative dPhi j i z) (at z)) /\
        ~(ring_det complex_ring {i | i < n} (\i j. dPhi j i (c j)) =
          ring_0 complex_ring)
        ==> ?s. &0 < s /\ (!j. j < n ==> s <= r j) /\
                (!z z'. (!j. j < n
                             ==> z j IN ball(c j,s) /\ z' j IN ball(c j,s)) /\
                        (!i. i < n
                             ==> vsum {j | j < n} (\j. Phi j i (z j)) =
                                 vsum {j | j < n} (\j. Phi j i (z' j)))
                        ==> !j. j < n ==> z j = z' j) /\
                (!a e. (!j. j < n ==> a j IN ball(c j,s)) /\ &0 < e
                       ==> ?d. &0 < d /\
                               !w. (!i. i < n
                                        ==> norm(w i -
                                                 vsum {j | j < n}
                                                      (\j. Phi j i (a j)))
                                            < d)
                                   ==> ?z. (!j. j < n
                                                ==> z j IN ball(c j,s) /\
                                                    norm(z j - a j) < e) /\
                                           (!i. i < n
                                                ==> vsum {j | j < n}
                                                      (\j. Phi j i (z j)) =
                                                    w i))`,
    INTRO_TAC "!n c r Phi dPhi; r der det" THEN
    ASM_CASES_TAC `n = 0` THENL
     [EXISTS_TAC `&1:real` THEN ASM_REWRITE_TAC[LT; REAL_LT_01] THEN
      MESON_TAC[REAL_LT_01];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n:num`;
      `\(i:num) (j:num). (dPhi:num->num->complex->complex) j i (c j)`]
     matinv) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:num->num->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "NM") (LABEL_TAC "MN"))) THEN
    ABBREV_TAC
     `B = sum {i | i < n}
              (\i. sum {j | j < n} (\j. norm((N:num->num->complex) i j)))`
    THEN
    SUBGOAL_THEN
     `&0 <= B /\ !i j. i < n /\ j < n ==> norm((N:num->num->complex) i j) <= B`
    (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "Nb")) THENL
     [SUBGOAL_THEN
       `!i. i < n
            ==> &0 <= sum {j | j < n} (\j. norm((N:num->num->complex) i j))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; NORM_POS_LE];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [EXPAND_TAC "B" THEN MATCH_MP_TAC SUM_POS_LE THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `sum {j | j < n} (\j. norm((N:num->num->complex) i j))` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`\j. norm((N:num->num->complex) i j)`;
          `sum {j | j < n} (\j. norm((N:num->num->complex) i j))`;
          `{j:num | j < n}`] SUM_POS_BOUND) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; NORM_POS_LE; REAL_LE_REFL;
                    IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`\i. sum {j | j < n} (\j. norm((N:num->num->complex) i j))`;
          `B:real`; `{i:num | i < n}`] SUM_POS_BOUND) THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_LE_REFL] THEN
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?e0. &0 < e0 /\ &n * B * (&n * e0) <= &1 / &2`
    (X_CHOOSE_THEN `e0:real` (CONJUNCTS_THEN2 (LABEL_TAC "e0")
       (LABEL_TAC "nbe"))) THENL
     [EXISTS_TAC `&1 / (&2 * (&n * B * &n + &1))` THEN
      SUBGOAL_THEN `&0 < &2 * (&n * (B:real) * &n + &1)` ASSUME_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 < &2 * (x + &1)`) THEN
        ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_01] THEN
      SUBGOAL_THEN
       `&n * B * (&n * &1 / (&2 * (&n * B * &n + &1))) =
        (&n * B * &n) / (&2 * (&n * B * &n + &1))`
      SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_LID; REAL_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. p IN {j:num | j < n} CROSS {i:num | i < n}
          ==> ?s. &0 < s /\ s <= (r:num->real) (FST p) /\
                  !z w. z IN ball((c:num->complex) (FST p),s) /\
                        w IN ball(c (FST p),s)
                        ==> norm(((Phi:num->num->complex->complex)
                                    (FST p) (SND p) z -
                                  Phi (FST p) (SND p) w) -
                                 (dPhi:num->num->complex->complex)
                                   (FST p) (SND p) (c (FST p)) * (z - w))
                            <= e0 * norm(z - w)`
    MP_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `i:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC lip THEN ASM_SIMP_TAC[ETA_AX] THEN
      MATCH_MP_TAC dcont THEN
      MAP_EVERY EXISTS_TAC
       [`(Phi:num->num->complex->complex) j i`; `(r:num->real) j`] THEN
      ASM_SIMP_TAC[ETA_AX];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sr:num#num->real` (LABEL_TAC "sp") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    MP_TAC(ISPECL [`sr:num#num->real`;
                   `{j:num | j < n} CROSS {i:num | i < n}`]
      LOWER_BOUND_FINITE_SET_REAL_POS) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
      REPEAT STRIP_TAC THEN USE_THEN "sp" (MP_TAC o SPEC `x:num#num`) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `m:real` (CONJUNCTS_THEN2 (LABEL_TAC "m")
        (LABEL_TAC "ms")))] THEN
    SUBGOAL_THEN
     `!j i z w. j < n /\ i < n /\ z IN ball((c:num->complex) j,m) /\
                w IN ball(c j,m)
                ==> norm(((Phi:num->num->complex->complex) j i z -
                          Phi j i w) -
                         (dPhi:num->num->complex->complex) j i (c j) *
                         (z - w))
                    <= e0 * norm(z - w)`
    (LABEL_TAC "lip") THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "sp" (MP_TAC o SPEC `(j:num,i:num)`) THEN
      USE_THEN "ms" (MP_TAC o SPEC `(j:num,i:num)`) THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      UNDISCH_TAC `(z:complex) IN ball((c:num->complex) j,m)` THEN
      UNDISCH_TAC `(w:complex) IN ball((c:num->complex) j,m)` THEN
      UNDISCH_TAC `m <= (sr:num#num->real) (j,i)` THEN
      REWRITE_TAC[IN_BALL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "sp" (MP_TAC o SPEC `(j:num,j:num)`) THEN
      USE_THEN "ms" (MP_TAC o SPEC `(j:num,j:num)`) THEN
      REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC COMPLEX_SEPARATED_MAP_INJECTIVE THEN
      MAP_EVERY EXISTS_TAC
       [`\(i:num) (j:num). (dPhi:num->num->complex->complex) j i (c j)`;
        `N:num->num->complex`; `B:real`; `e0:real`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:num->complex`; `e:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\j:num. m - dist((c:num->complex) j,(a:num->complex) j)`;
      `{j:num | j < n}`] LOWER_BOUND_FINITE_SET_REAL_POS) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(j:num) < n`))) THEN
      REWRITE_TAC[IN_BALL] THEN REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `a0:real` STRIP_ASSUME_TAC)] THEN
    ABBREV_TAC `s1 = min (a0 / &2) (e / &2)` THEN
    SUBGOAL_THEN
     `&0 < s1 /\
      !j z. j < n /\ z IN cball((a:num->complex) j,s1)
            ==> z IN ball((c:num->complex) j,m) /\ norm(z - a j) < e`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "s1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`j:num`; `z:complex`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) && free_in `a0:real` (concl th))) THEN
      UNDISCH_TAC `(z:complex) IN cball((a:num->complex) j,s1)` THEN
      ASM_REWRITE_TAC[IN_BALL; IN_CBALL] THEN EXPAND_TAC "s1" THEN
      MP_TAC(ISPECL [`(c:num->complex) j`; `(a:num->complex) j`;
                     `z:complex`] DIST_TRIANGLE) THEN
      REWRITE_TAC[dist; NORM_SUB] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n:num`; `a:num->complex`; `Phi:num->num->complex->complex`;
      `\(i:num) (j:num). (dPhi:num->num->complex->complex) j i (c j)`;
      `N:num->num->complex`; `B:real`; `e0:real`; `s1:real`]
     COMPLEX_SEPARATED_MAP_SURJECTIVE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
      USE_THEN "lip" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d:real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sur")))] THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:num->complex` THEN DISCH_TAC THEN
    REMOVE_THEN "sur" (MP_TAC o SPEC
     `\i:num. (w:num->complex) i -
              vsum {j | j < n}
                   (\j. (Phi:num->num->complex->complex) j i (a j))`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:num->complex` THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN CONV_TAC COMPLEX_RING]);;

the_interface := complexseparated_saved_interface;;
type_invention_error := complexseparated_saved_tie;;
