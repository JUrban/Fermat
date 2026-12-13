(* ========================================================================= *)
(* Linear algebra of a period lattice with a real structure.                 *)
(*                                                                           *)
(* Let lam be a real basis of C^G indexed by a finite set Xs, let commuting  *)
(* REAL matrices Sm i (i in II) act on the row vectors of C^G so that on the *)
(* basis they are given by INTEGER matrices N i,                             *)
(* lam x * Sm i = sum over y in Xs of N i x y * lam y,                       *)
(* and let ph be a row vector that no nonzero column is orthogonal to all    *)
(* ph * Sm i. Then (PERIOD_DATA_INTEGER_STRUCTURE) there are G indices w k   *)
(* and two integer vectors v 0, v 1 on Xs such that the 2 G integer vectors  *)
(* v j * N (w k) are independent over the integers, and every N i is a       *)
(* rational combination of the N (w k). In words: the rational span of the   *)
(* lattice is free of rank two over the rational span of the matrices, which *)
(* has dimension G. The matrices being real is what makes the rational span  *)
(* of the N i as small as G; without it the statement fails (a lattice with  *)
(* complex multiplication).                                                  *)
(*                                                                           *)
(* General lemmas:                                                           *)
(* INT_INDEPENDENT_IMP_FIELD_INDEPENDENT   integer vectors independent       *)
(* over the integers are independent over every field of                     *)
(* characteristic zero                                                       *)
(* COMPLEX_ROWS_DUAL_BASIS   a set of complex row vectors with no nonzero    *)
(* common orthogonal column contains a basis                                 *)
(* ========================================================================= *)

let mg_lat_linear_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Multivariate/complex_algebra.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/isum.ml";;
type_invention_error := true;;

let mg_lat_linear_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* Simplification with the given theorems and those assumptions that are     *)
(* neither quantified nor implications: a quantified hypothesis with a       *)
(* variable-headed equation in its conclusion makes ASM_SIMP_TAC search      *)
(* without end.                                                              *)

let MGL_SIMP_TAC ths : tactic =
  fun (asl,w) ->
    let ok th = not(is_forall(concl th)) && not(is_imp(concl th)) in
    SIMP_TAC (ths @ filter ok (map snd asl)) (asl,w);;

(* The decision procedures take alpha-equivalent sums for different atoms:   *)
(* this tactic replaces every sum that occurs free in the goal by a          *)
(* variable (the outermost sums first).                                      *)

let rec MGL_SUMS_TAC : tactic =
  let is_sum t =
    is_comb t &&
    (let h,args = strip_comb t in
     is_const h && mem (fst(dest_const h)) ["vsum"; "sum"; "isum"] &&
     length args = 2) in
  fun (asl,w) ->
    let cands = filter (fun t -> free_in t w) (find_terms is_sum w) in
    let tops =
      filter (fun t -> not(exists (fun t' -> not(aconv t' t) && free_in t t')
                                  cands)) cands in
    if tops = [] then ALL_TAC (asl,w) else
    let t = hd tops in
    (SPEC_TAC(t,genvar(type_of t)) THEN GEN_TAC THEN MGL_SUMS_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Independence over the integers gives independence over a field of         *)
(* characteristic zero. The vectors u k are functions into the integers on   *)
(* a coordinate set t, indexed by a finite set s.                            *)
(* ------------------------------------------------------------------------- *)

let INT_INDEPENDENT_IMP_FIELD_INDEPENDENT = prove
 (`!(l:L ring) (t:D->bool).
        field l /\ ring_char l = 0
        ==> !s:K->bool.
              FINITE s
              ==> !u:K->D->int.
                    (!c:K->int.
                        (!d. d IN t ==> isum s (\k. c k * u k d) = &0)
                        ==> !k. k IN s ==> c k = &0)
                    ==> !a:K->L.
                          (!k. k IN s ==> a k IN ring_carrier l) /\
                          (!d. d IN t
                               ==> ring_sum l s
                                    (\k. ring_mul l (a k)
                                           (ring_of_int l (u k d))) =
                                   ring_0 l)
                          ==> !k. k IN s ==> a k = ring_0 l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `u:K->D->int` THEN DISCH_THEN(LABEL_TAC "zi") THEN
  SUBGOAL_THEN
   `!c:K->int.
        (!d. d IN t
             ==> c e * (u:K->D->int) e d + isum s (\k. c k * u k d) = &0)
        ==> c e = &0 /\ !k. k IN s ==> c k = &0`
  (LABEL_TAC "zj") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "zi" (MP_TAC o SPEC `c:K->int`) THEN
    ASM_SIMP_TAC[ISUM_CLAUSES; IN_INSERT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?d0:D. d0 IN t /\ ~((u:K->D->int) e d0 = &0)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    SUBGOAL_THEN
     `!d:D. isum s (\k:K. (if k = e then &1 else &0) * (u:K->D->int) k d) =
            &0`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `k:K` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[INT_MUL_LZERO]];
      ALL_TAC] THEN
    REMOVE_THEN "zj" (MP_TAC o SPEC `\k:K. if k = e then &1 else &0:int`) THEN
    ASM_SIMP_TAC[INT_MUL_LID; INT_ADD_RID; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `u' = \(k:K) (d:D). (u:K->D->int) e d0 * u k d - u k d0 * u e d` THEN
  SUBGOAL_THEN
   `!c:K->int.
        (!d. d IN t ==> isum s (\k. c k * (u':K->D->int) k d) = &0)
        ==> !k. k IN s ==> c k = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:K->int` THEN DISCH_TAC THEN
    REMOVE_THEN "zj" (MP_TAC o SPEC
     `\k:K. if k = e then --(isum s (\k. c k * (u:K->D->int) k d0))
            else c k * u e d0`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `isum s (\k:K. (if k = e
                       then --(isum s (\k. c k * (u:K->D->int) k d0))
                       else c k * u e d0) * u k d) =
        isum s (\k. (c k * u e d0) * u k d)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "u'" THEN REWRITE_TAC[] THEN
      REWRITE_TAC[INT_ARITH
       `c * (a * x - y * b):int = (c * a) * x - b * (c * y)`] THEN
      ASM_SIMP_TAC[ISUM_SUB; ISUM_LMUL] THEN
      SPEC_TAC(`isum s (\k:K. c k * (u:K->D->int) k d0)`,`p:int`) THEN
      SPEC_TAC(`isum s (\k:K. (c k * (u:K->D->int) e d0) * u k d)`,
               `q:int`) THEN
      REPEAT GEN_TAC THEN CONV_TAC INT_RING;
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN MATCH_MP_TAC MONO_FORALL THEN
      X_GEN_TAC `k:K` THEN
      ASM_CASES_TAC `(k:K) IN s` THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_ENTIRE]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `u':K->D->int`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "li") THEN
  X_GEN_TAC `a:K->L` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d:D. d IN t
          ==> ring_add l
               (ring_mul l (a e) (ring_of_int l ((u:K->D->int) e d)))
               (ring_sum l s
                 (\k. ring_mul l ((a:K->L) k) (ring_of_int l (u k d)))) =
              ring_0 l`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `d:D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SIMP_TAC[RING_SUM_CLAUSES; RING_MUL; RING_OF_INT;
             ASSUME `FINITE(s:K->bool)`; ASSUME `~((e:K) IN s)`;
             ASSUME `(a:K->L) e IN ring_carrier l`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(k:K) (m:int).
        k IN s
        ==> ring_mul l ((a:K->L) k) (ring_of_int l m) IN ring_carrier l`
  (LABEL_TAC "ac") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
    REWRITE_TAC[RING_OF_INT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "li" (MP_TAC o SPEC `a:K->L`) THEN ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `d:D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPEC `d0:D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (l:L ring) s
       (\k:K. ring_mul l (a k) (ring_of_int l ((u':K->D->int) k d))) =
      ring_sub l
       (ring_mul l (ring_of_int l ((u:K->D->int) e d0))
         (ring_sum l s (\k. ring_mul l (a k) (ring_of_int l (u k d)))))
       (ring_mul l (ring_of_int l (u e d))
         (ring_sum l s (\k. ring_mul l (a k) (ring_of_int l (u k d0)))))`
    SUBST1_TAC THENL
     [USE_THEN "ac" (fun th ->
        SIMP_TAC[GSYM RING_SUM_LMUL; RING_OF_INT; th;
                 ASSUME `FINITE(s:K->bool)`]) THEN
      USE_THEN "ac" (fun th ->
        SIMP_TAC[GSYM RING_SUM_SUB; RING_MUL; RING_OF_INT; th;
                 ASSUME `FINITE(s:K->bool)`]) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      EXPAND_TAC "u'" THEN
      REWRITE_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!r (a:A) p q x y.
          a IN ring_carrier r /\ p IN ring_carrier r /\
          q IN ring_carrier r /\ x IN ring_carrier r /\
          y IN ring_carrier r
          ==> ring_mul r a
               (ring_sub r (ring_mul r p q) (ring_mul r x y)) =
              ring_sub r (ring_mul r p (ring_mul r a q))
                         (ring_mul r y (ring_mul r a x))`) THEN
      REWRITE_TAC[RING_OF_INT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r (a:A) p q s0 sd.
        a IN ring_carrier r /\ p IN ring_carrier r /\
        q IN ring_carrier r /\ s0 IN ring_carrier r /\
        sd IN ring_carrier r
        ==> ring_add r (ring_mul r a q) s0 = ring_0 r
            ==> ring_add r (ring_mul r a p) sd = ring_0 r
                ==> ring_sub r (ring_mul r q sd) (ring_mul r p s0) =
                    ring_0 r`) THEN
    REWRITE_TAC[RING_OF_INT; RING_SUM] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `d0:D`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (l:L ring) s
     (\k:K. ring_mul l (a k) (ring_of_int l ((u:K->D->int) k d0))) =
    ring_0 l`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:K` THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[RING_MUL_LZERO; RING_OF_INT];
    ALL_TAC] THEN
  SIMP_TAC[RING_ADD_RZERO; RING_MUL; RING_OF_INT; FIELD_MUL_EQ_0;
           RING_OF_INT_EQ_0_CHAR_0; ASSUME `field(l:L ring)`;
           ASSUME `ring_char(l:L ring) = 0`;
           ASSUME `(a:K->L) e IN ring_carrier l`;
           ASSUME `~((u:K->D->int) e d0 = &0)`]);;

(* ------------------------------------------------------------------------- *)
(* A set R of complex row vectors on a finite coordinate set J such that no  *)
(* nonzero column is orthogonal to all of R contains CARD J vectors that     *)
(* form a basis: every row is a unique combination of them. By induction on  *)
(* J, eliminating one coordinate with a row that does not vanish there.      *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_ROWS_DUAL_BASIS = prove
 (`!J:D->bool.
        FINITE J
        ==> !R:(D->complex)->bool.
              (!c. (!r. r IN R ==> vsum J (\j. r j * c j) = Cx(&0))
                   ==> !j. j IN J ==> c j = Cx(&0))
              ==> ?w:num->D->complex.
                    (!k. k < CARD J ==> w k IN R) /\
                    (!u. ?z. !j. j IN J
                                 ==> u j = vsum {k | k < CARD J}
                                                (\k. z k * w k j)) /\
                    (!z. (!j. j IN J
                              ==> vsum {k | k < CARD J} (\k. z k * w k j) =
                                  Cx(&0))
                         ==> !k. k < CARD J ==> z k = Cx(&0))`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[CARD_CLAUSES; NOT_IN_EMPTY; CONJUNCT1 LT]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j0:D`; `J:D->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `R:(D->complex)->bool` THEN
  SUBGOAL_THEN
   `CARD((j0:D) INSERT J) = SUC(CARD J) /\
    !f:D->complex. vsum (j0 INSERT J) f = f j0 + vsum J f`
  (fun th -> REWRITE_TAC[th; FORALL_IN_INSERT]) THENL
   [MGL_SIMP_TAC[CARD_CLAUSES; VSUM_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ker") THEN
  SUBGOAL_THEN `?r0:D->complex. r0 IN R /\ ~(r0 j0 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "nz" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC
      `\j:D. if j = j0 then Cx(&1) else Cx(&0)`) THEN
    REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    X_GEN_TAC `r:D->complex` THEN DISCH_TAC THEN
    USE_THEN "nz" (fun th ->
      MGL_SIMP_TAC[th; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `j:D` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    COND_CASES_TAC THENL [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `{(\j:D. r j - r j0 / r0 j0 * r0 j) | (r:D->complex) IN R}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `c':D->complex` THEN
    DISCH_TAC THEN
    REMOVE_THEN "ker" (MP_TAC o SPEC
     `\j:D. if j = j0
            then --(vsum J (\j. (r0:D->complex) j * c' j)) / r0 j0
            else c' j`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `r:D->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `vsum J (\j:D. r j *
                      (if j = j0
                       then --(vsum J (\j. (r0:D->complex) j * c' j)) /
                            r0 j0
                       else c' j)) =
        vsum J (\j. r j * c' j)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:D` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `r:D->complex`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
      MGL_SIMP_TAC[VSUM_SUB; VSUM_COMPLEX_LMUL] THEN
      UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
      MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD;
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN MATCH_MP_TAC MONO_FORALL THEN
      X_GEN_TAC `j:D` THEN ASM_CASES_TAC `(j:D) IN J` THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `n = CARD(J:D->bool)` THEN
  DISCH_THEN(X_CHOOSE_THEN `w':num->D->complex`
   (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE
       [IN_ELIM_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (CONJUNCTS_THEN2 (LABEL_TAC "sp") (LABEL_TAC "in")))) THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:num->D->complex` (LABEL_TAC "rr")) THEN
  SUBGOAL_THEN
   `!k (j:D). k < n ==> (w':num->D->complex) k j =
                        rr k j - rr k j0 / r0 j0 * r0 j`
  (LABEL_TAC "wr") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rr" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:num->complex) (j:D).
        vsum {k | k < SUC n}
             (\k. z k * (if k < n then (rr:num->D->complex) k else r0) j) =
        z n * r0 j + vsum {k | k < n} (\k. z k * rr k j)`
  (LABEL_TAC "wn") THENL
   [REPEAT GEN_TAC THEN
    SUBGOAL_THEN `{k | k < SUC n} = n INSERT {k | k < n}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `\k:num. if k < n then (rr:num->D->complex) k else r0` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [REMOVE_THEN "rr" (MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `u:D->complex` THEN
    USE_THEN "sp" (MP_TAC o SPEC
     `\j:D. (u:D->complex) j - u j0 / r0 j0 * r0 j`) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z':num->complex` (LABEL_TAC "zz")) THEN
    EXISTS_TAC
     `\k:num. if k < n then (z':num->complex) k
              else (u j0 - vsum {k | k < n} (\k. z' k * rr k (j0:D))) /
                   r0 j0` THEN
    REWRITE_TAC[LT_REFL] THEN
    SUBGOAL_THEN
     `!j:D. vsum {k | k < n}
             (\k. (if k < n then (z':num->complex) k
                   else (u j0 -
                         vsum {k | k < n} (\k. z' k * rr k (j0:D))) /
                        r0 j0) * rr k j) =
            vsum {k | k < n} (\k. z' k * rr k j)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
      MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    X_GEN_TAC `j:D` THEN DISCH_TAC THEN
    REMOVE_THEN "zz" (MP_TAC o SPEC `j:D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `vsum {k | k < n}
           (\k. (z':num->complex) k * (w':num->D->complex) k j) =
      vsum {k | k < n} (\k. z' k * rr k j) -
      vsum {k | k < n} (\k. z' k * rr k j0) / r0 j0 * r0 j`
    SUBST1_TAC THENL
     [SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_SUB;
               FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "wr" (fun th -> SIMP_TAC[th; ASSUME `k < n`]) THEN
      UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
      MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
    MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  X_GEN_TAC `z:num->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "e0") (LABEL_TAC "ej")) THEN
  REMOVE_THEN "in" (MP_TAC o SPEC `z:num->complex`) THEN ANTS_TAC THENL
   [X_GEN_TAC `j:D` THEN DISCH_TAC THEN
    REMOVE_THEN "ej" (MP_TAC o SPEC `j:D`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REMOVE_THEN "e0" MP_TAC THEN
    SUBGOAL_THEN
     `vsum {k | k < n}
           (\k. (z:num->complex) k * (w':num->D->complex) k j) =
      vsum {k | k < n} (\k. z k * rr k j) -
      vsum {k | k < n} (\k. z k * rr k j0) / r0 j0 * r0 j`
    SUBST1_TAC THENL
     [SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL; GSYM VSUM_SUB;
               FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "wr" (fun th -> SIMP_TAC[th; ASSUME `k < n`]) THEN
      UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
      MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD;
      ALL_TAC] THEN
    UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
    MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD;
    DISCH_TAC] THEN
  X_GEN_TAC `k:num` THEN REWRITE_TAC[LT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  REMOVE_THEN "e0" MP_TAC THEN
  SUBGOAL_THEN
   `vsum {k | k < n} (\k. (z:num->complex) k * rr k (j0:D)) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  UNDISCH_TAC `~((r0:D->complex) j0 = Cx(&0))` THEN
  MGL_SUMS_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Two forms of the exchange of finite complex sums.                         *)
(* ------------------------------------------------------------------------- *)

let VSUM_SWAP_SUMMANDS = prove
 (`!(sa:K->bool) (sb:L->bool) (f:K->L->complex) g.
        FINITE sa /\ FINITE sb /\
        (!a b. a IN sa /\ b IN sb ==> f a b = g a b)
        ==> vsum sa (\a. vsum sb (\b. f a b)) =
            vsum sb (\b. vsum sa (\a. g a b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:K->L->complex`; `sa:K->bool`; `sb:L->bool`]
    VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:K` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:L` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[]);;

let VSUM_DELTA_COMPLEX_MUL = prove
 (`!(s:K->bool) (f:K->complex) a.
        a IN s
        ==> vsum s (\x. (if x = a then Cx(&1) else Cx(&0)) * f x) = f a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `vsum s (\x:K. (if x = a then Cx(&1) else Cx(&0)) * f x) =
    vsum s (\x. if x = a then (f:K->complex) a else vec 0)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* The period data. Rows are functions on {j | j < G}; the row ph * Sm i is  *)
(* \j. vsum {a | a < G} (\a. ph a * Cx(Sm i a j)). First: a cyclic row ph    *)
(* gives G indices w k whose rows ph * Sm (w k) are a basis of the rows.     *)
(* ------------------------------------------------------------------------- *)

let PERIOD_ROWS_BASIS = prove
 (`!(II:I->bool) G (Sm:I->num->num->real) (ph:num->complex).
        (!c:num->complex.
            (!i. i IN II
                 ==> vsum {j | j < G}
                      (\j. vsum {a | a < G} (\a. ph a * Cx(Sm i a j)) * c j) =
                     Cx(&0))
            ==> !j. j < G ==> c j = Cx(&0))
        ==> ?w:num->I.
              (!k. k < G ==> w k IN II) /\
              (!u:num->complex.
                 ?z. !j. j < G
                         ==> u j =
                             vsum {k | k < G}
                              (\k. z k *
                                   vsum {a | a < G}
                                        (\a. ph a * Cx(Sm (w k) a j)))) /\
              (!z. (!j. j < G
                        ==> vsum {k | k < G}
                             (\k. z k *
                                  vsum {a | a < G}
                                       (\a. ph a * Cx(Sm (w k) a j))) =
                            Cx(&0))
                   ==> !k. k < G ==> z k = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `{j:num | j < G}` COMPLEX_ROWS_DUAL_BASIS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `{(\j:num. vsum {a | a < G} (\a. ph a * Cx(Sm (i:I) a j))) | i IN II}`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_GSPEC] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:num->num->complex`
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `w:num->I` (LABEL_TAC "w") o REWRITE_RULE
       [IN_ELIM_THM; RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     MP_TAC)) THEN
  SUBGOAL_THEN
   `!(z:num->complex) (j:num).
        vsum {k | k < G} (\k. z k * (w0:num->num->complex) k j) =
        vsum {k | k < G}
             (\k. z k *
                  vsum {a | a < G}
                       (\a. ph a * Cx(Sm ((w:num->I) k) a j)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "w" (MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN EXISTS_TAC `w:num->I` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "w" (fun th -> MESON_TAC[th]));;

let VSUM_ROW_MATRIX_ASSOC = prove
 (`!(sa:K->bool) (sb:L->bool) (p:K->complex) (m:K->L->complex)
    (q:L->complex).
        FINITE sa /\ FINITE sb
        ==> vsum sb (\b. vsum sa (\a. p a * m a b) * q b) =
            vsum sa (\a. p a * vsum sb (\b. m a b * q b))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Every matrix Sm i is a combination of the Sm (w k): the difference s      *)
(* kills ph, commutes with all the matrices, hence kills the rows ph * Sm i' *)
(* which span.                                                               *)
(* ------------------------------------------------------------------------- *)

let PERIOD_MATRICES_COMPLEX_SPAN = prove
 (`!(II:I->bool) G (Sm:I->num->num->real) (ph:num->complex) (w:num->I).
        (!i i' a c.
            i IN II /\ i' IN II /\ a < G /\ c < G
            ==> vsum {b | b < G} (\b. Cx(Sm i a b) * Cx(Sm i' b c)) =
                vsum {b | b < G} (\b. Cx(Sm i' a b) * Cx(Sm i b c))) /\
        (!k. k < G ==> w k IN II) /\
        (!u:num->complex.
           ?z. !j. j < G
                   ==> u j =
                       vsum {k | k < G}
                        (\k. z k *
                             vsum {a | a < G}
                                  (\a. ph a * Cx(Sm (w k) a j))))
        ==> !i. i IN II
                ==> ?z:num->complex.
                      !a c. a < G /\ c < G
                            ==> Cx(Sm i a c) =
                                vsum {k | k < G}
                                     (\k. z k * Cx(Sm (w k) a c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "comm")
    (CONJUNCTS_THEN2 (LABEL_TAC "wI") (LABEL_TAC "sp"))) THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  USE_THEN "sp" (MP_TAC o SPEC
   `\j:num. vsum {a | a < G}
                 (\a. ph a * Cx((Sm:I->num->num->real) i a j))`) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `z:num->complex` THEN DISCH_THEN(LABEL_TAC "zi") THEN
  ABBREV_TAC
   `s = \(a:num) (c:num).
          Cx((Sm:I->num->num->real) i a c) -
          vsum {k | k < G} (\k. z k * Cx(Sm ((w:num->I) k) a c))` THEN
  SUBGOAL_THEN
   `!a c. a < G /\ c < G ==> (s:num->num->complex) a c = Cx(&0)`
  MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "s" THEN REWRITE_TAC[COMPLEX_SUB_0]] THEN
  SUBGOAL_THEN
   `!j. j < G
        ==> vsum {a | a < G} (\a. ph a * (s:num->num->complex) a j) =
            Cx(&0)`
  (LABEL_TAC "p1") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
    SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_0] THEN
    USE_THEN "zi" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i' a j.
        i' IN II /\ a < G /\ j < G
        ==> vsum {b | b < G}
             (\b. Cx((Sm:I->num->num->real) i' a b) *
                  (s:num->num->complex) b j) =
            vsum {b | b < G} (\b. s a b * Cx(Sm i' b j))`
  (LABEL_TAC "p2") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB; COMPLEX_SUB_RDISTRIB] THEN
    SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN BINOP_TAC THENL
     [USE_THEN "comm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {k | k < G}
       (\k. z k *
            vsum {b | b < G}
             (\b. Cx((Sm:I->num->num->real) i' a b) *
                  Cx(Sm ((w:num->I) k) b j)))` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {k | k < G}
       (\k. z k *
            vsum {b | b < G}
             (\b. Cx((Sm:I->num->num->real) ((w:num->I) k) a b) *
                  Cx(Sm i' b j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "comm" MATCH_MP_TAC THEN
      USE_THEN "wI" (fun th -> MGL_SIMP_TAC[th]);
      SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
               FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT STRIP_TAC THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i' j.
        i' IN II /\ j < G
        ==> vsum {b | b < G}
             (\b. vsum {a | a < G}
                       (\a. ph a * Cx((Sm:I->num->num->real) i' a b)) *
                  (s:num->num->complex) b j) =
            Cx(&0)`
  (LABEL_TAC "p3") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {a | a < G}
       (\a. ph a *
            vsum {b | b < G}
             (\b. Cx((Sm:I->num->num->real) i' a b) *
                  (s:num->num->complex) b j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN REWRITE_TAC[FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {a | a < G}
       (\a. ph a *
            vsum {b | b < G}
             (\b. (s:num->num->complex) a b *
                  Cx((Sm:I->num->num->real) i' b j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `a:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      USE_THEN "p2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {b | b < G}
       (\b. vsum {a | a < G} (\a. ph a * (s:num->num->complex) a b) *
            Cx((Sm:I->num->num->real) i' b j))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `b:num` THEN
      DISCH_TAC THEN
      USE_THEN "p1" (fun th -> MGL_SIMP_TAC[th; COMPLEX_MUL_LZERO])];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `c:num`] THEN STRIP_TAC THEN
  USE_THEN "sp" (MP_TAC o SPEC
   `\b:num. if b = a then Cx(&1) else Cx(&0)`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->complex` (LABEL_TAC "y")) THEN
  MP_TAC(ISPECL
   [`{b:num | b < G}`; `\b:num. (s:num->num->complex) b c`; `a:num`]
   VSUM_DELTA_COMPLEX_MUL) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `vsum {b | b < G}
     (\b. vsum {k | k < G}
           (\k. y k *
                vsum {a | a < G}
                 (\a. ph a * Cx((Sm:I->num->num->real) ((w:num->I) k) a b))) *
          (s:num->num->complex) b c)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `b:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "y" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < G}
     (\k. y k *
          vsum {b | b < G}
           (\b. vsum {a | a < G}
                 (\a. ph a * Cx((Sm:I->num->num->real) ((w:num->I) k) a b)) *
                (s:num->num->complex) b c))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `k:num` THEN
  DISCH_TAC THEN
  USE_THEN "p3" (MP_TAC o SPECL [`(w:num->I) k`; `c:num`]) THEN
  ANTS_TAC THENL
   [USE_THEN "wI" (fun th -> MGL_SIMP_TAC[th]); ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]);;

let VSUM_COLUMN_MATRIX_ASSOC = prove
 (`!(sa:K->bool) (sb:L->bool) (p:K->complex) (m:K->L->complex)
    (q:L->complex).
        FINITE sa /\ FINITE sb
        ==> vsum sb (\b. q b * vsum sa (\a. p a * m a b)) =
            vsum sa (\a. p a * vsum sb (\b. q b * m a b))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING);;

(* The matrices are real, so the real parts of the coefficients serve.       *)

let PERIOD_MATRICES_REAL_SPAN = prove
 (`!(II:I->bool) G (Sm:I->num->num->real) (ph:num->complex) (w:num->I).
        (!i i' a c.
            i IN II /\ i' IN II /\ a < G /\ c < G
            ==> vsum {b | b < G} (\b. Cx(Sm i a b) * Cx(Sm i' b c)) =
                vsum {b | b < G} (\b. Cx(Sm i' a b) * Cx(Sm i b c))) /\
        (!k. k < G ==> w k IN II) /\
        (!u:num->complex.
           ?z. !j. j < G
                   ==> u j =
                       vsum {k | k < G}
                        (\k. z k *
                             vsum {a | a < G}
                                  (\a. ph a * Cx(Sm (w k) a j))))
        ==> !i. i IN II
                ==> ?zr:num->real.
                      !a c. a < G /\ c < G
                            ==> Sm i a c =
                                sum {k | k < G} (\k. zr k * Sm (w k) a c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP PERIOD_MATRICES_COMPLEX_SPAN) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:I` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `z:num->complex`) THEN
  EXISTS_TAC `\k:num. Re((z:num->complex) k)` THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `c:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `Re` o
    C MP (CONJ (ASSUME `a < G`) (ASSUME `c < G`)) o
    SPECL [`a:num`; `c:num`]) THEN
  SIMP_TAC[RE_CX; RE_VSUM; FINITE_NUMSEG_LT; RE_MUL_CX]);;

(* ------------------------------------------------------------------------- *)
(* From the matrices to the integer matrices N: a real relation among the    *)
(* Sm gives the same relation among the N, by the uniqueness of the real     *)
(* coordinates in the basis lam.                                             *)
(* ------------------------------------------------------------------------- *)

let PERIOD_DATA_REAL_RELATIONS = prove
 (`!(II:I->bool) (Xs:P->bool) G (N:I->P->P->int) (lam:P->num->complex)
    (Sm:I->num->num->real) (w:num->I) i (zr:num->real).
        FINITE Xs /\
        (!r:P->real.
           (!j. j < G ==> vsum Xs (\y. Cx(r y) * lam y j) = Cx(&0))
           ==> !y. y IN Xs ==> r y = &0) /\
        (!i x j. i IN II /\ x IN Xs /\ j < G
                 ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                     vsum Xs (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
        (!k. k < G ==> w k IN II) /\ i IN II /\
        (!a c. a < G /\ c < G
               ==> Sm i a c = sum {k | k < G} (\k. zr k * Sm (w k) a c))
        ==> !x y. x IN Xs /\ y IN Xs
                  ==> real_of_int(N i x y) =
                      sum {k | k < G}
                          (\k. zr k * real_of_int(N (w k) x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uq")
   (CONJUNCTS_THEN2 (LABEL_TAC "h") (CONJUNCTS_THEN2 (LABEL_TAC "wI")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zr")))))) THEN
  X_GEN_TAC `x:P` THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_0] THEN
  USE_THEN "uq" (MP_TAC o SPEC
   `\y:P. real_of_int((N:I->P->P->int) i x y) -
          sum {k | k < G}
              (\k. zr k * real_of_int(N ((w:num->I) k) x y))`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
  MGL_SIMP_TAC[VSUM_SUB; COMPLEX_SUB_0] THEN
  TRANS_TAC EQ_TRANS
   `vsum {a | a < G}
         (\a. (lam:P->num->complex) x a *
              Cx((Sm:I->num->num->real) i a j))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "h" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {a | a < G}
     (\a. (lam:P->num->complex) x a *
          vsum {k | k < G}
               (\k. Cx(zr k) *
                    Cx((Sm:I->num->num->real) ((w:num->I) k) a j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "zr" (fun th -> MGL_SIMP_TAC[th; GSYM CX_MUL; VSUM_CX]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < G}
     (\k. Cx(zr k) *
          vsum {a | a < G}
               (\a. (lam:P->num->complex) x a *
                    Cx((Sm:I->num->num->real) ((w:num->I) k) a j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_COLUMN_MATRIX_ASSOC THEN REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < G}
     (\k. Cx(zr k) *
          vsum Xs (\y:P. Cx(real_of_int((N:I->P->P->int) ((w:num->I) k) x y)) *
                        (lam:P->num->complex) y j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "h" MATCH_MP_TAC THEN
    USE_THEN "wI" (fun th -> MGL_SIMP_TAC[th]);
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\y:P. vsum {k | k < G}
             (\k. Cx(zr k) *
                  Cx(real_of_int((N:I->P->P->int) ((w:num->I) k) x y))) *
            (lam:P->num->complex) y j)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; VSUM_CX]]);;

(* The integer matrices N (w k), k < G, are independent over the reals: a    *)
(* real relation among them is one among the rows ph * Sm (w k).             *)

let PERIOD_DATA_REAL_INDEPENDENT = prove
 (`!(II:I->bool) (Xs:P->bool) G (N:I->P->P->int) (lam:P->num->complex)
    (Sm:I->num->num->real) (ph:num->complex) (w:num->I).
        FINITE Xs /\
        (!u:num->complex.
           ?r:P->real.
              !j. j < G ==> u j = vsum Xs (\y. Cx(r y) * lam y j)) /\
        (!i x j. i IN II /\ x IN Xs /\ j < G
                 ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                     vsum Xs (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
        (!k. k < G ==> w k IN II) /\
        (!z. (!j. j < G
                  ==> vsum {k | k < G}
                       (\k. z k *
                            vsum {a | a < G}
                                 (\a. ph a * Cx(Sm (w k) a j))) =
                      Cx(&0))
             ==> !k. k < G ==> z k = Cx(&0))
        ==> !c:num->real.
              (!x y. x IN Xs /\ y IN Xs
                     ==> sum {k | k < G}
                             (\k. c k * real_of_int(N (w k) x y)) = &0)
              ==> !k. k < G ==> c k = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "h") (CONJUNCTS_THEN2 (LABEL_TAC "wI")
     (LABEL_TAC "in"))))) THEN
  X_GEN_TAC `c:num->real` THEN DISCH_THEN(LABEL_TAC "c0") THEN
  REMOVE_THEN "in" (MP_TAC o SPEC `\k:num. Cx(c k)`) THEN
  REWRITE_TAC[CX_INJ] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  USE_THEN "ex" (MP_TAC o SPEC `ph:num->complex`) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:P->real` (LABEL_TAC "a")) THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < G}
     (\k. Cx(c k) *
          vsum Xs
           (\x:P. Cx(a x) *
                  vsum Xs
                   (\y:P. Cx(real_of_int
                              ((N:I->P->P->int) ((w:num->I) k) x y)) *
                          (lam:P->num->complex) y j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `vsum {b | b < G}
       (\b. vsum Xs (\x:P. Cx(a x) * (lam:P->num->complex) x b) *
            Cx((Sm:I->num->num->real) ((w:num->I) k) b j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `b:num` THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "a" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum Xs
       (\x:P. Cx(a x) *
              vsum {b | b < G}
               (\b. (lam:P->num->complex) x b *
                    Cx((Sm:I->num->num->real) ((w:num->I) k) b j)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "h" MATCH_MP_TAC THEN
      USE_THEN "wI" (fun th -> MGL_SIMP_TAC[th])];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\x:P. Cx(a x) *
            vsum {k | k < G}
             (\k. Cx(c k) *
                  vsum Xs
                   (\y:P. Cx(real_of_int
                              ((N:I->P->P->int) ((w:num->I) k) x y)) *
                          (lam:P->num->complex) y j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_COLUMN_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  MATCH_MP_TAC(COMPLEX_RING `v = Cx(&0) ==> u * v = Cx(&0)`) THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\y:P. vsum {k | k < G}
             (\k. Cx(c k) *
                  Cx(real_of_int((N:I->P->P->int) ((w:num->I) k) x y))) *
            (lam:P->num->complex) y j)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `y:P` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_VEC_0; GSYM CX_MUL; VSUM_CX] THEN
  USE_THEN "c0" (fun th -> MGL_SIMP_TAC[th; COMPLEX_MUL_LZERO]));;

(* ------------------------------------------------------------------------- *)
(* A real relation among finitely many integer vectors with a nonzero        *)
(* coefficient gives an integer relation with a nonzero coefficient.         *)
(* Then: an integer vector m that is a real combination of integer           *)
(* vectors n k, k < G, independent over the reals, is a rational             *)
(* combination of them.                                                      *)
(* ------------------------------------------------------------------------- *)

let REAL_DEPENDENT_IMP_INT_DEPENDENT = prove
 (`!(t:D->bool) (s:K->bool) (u:K->D->int) (a:K->real).
        FINITE s /\
        (!d. d IN t ==> sum s (\k. a k * real_of_int(u k d)) = &0) /\
        (?k. k IN s /\ ~(a k = &0))
        ==> ?c:K->int.
              (!d. d IN t ==> isum s (\k. c k * u k d) = &0) /\
              (?k. k IN s /\ ~(c k = &0))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
  MP_TAC(ISPECL [`real_ring`; `t:D->bool`]
    INT_INDEPENDENT_IMP_FIELD_INDEPENDENT) THEN
  REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR] THEN
  DISCH_THEN(MP_TAC o SPEC `s:K->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:K->D->int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:K->real`) THEN
  ASM_REWRITE_TAC[REAL_RING_CLAUSES; REAL_RING_OF_INT; REAL_RING_SUM;
                  IN_UNIV] THEN
  ASM_MESON_TAC[]);;

let PERIOD_DATA_RATIONAL_RELATIONS = prove
 (`!(Xs:P->bool) G (n:num->P->P->int) (m:P->P->int) (zr:num->real).
        (!c:num->real.
           (!x y. x IN Xs /\ y IN Xs
                  ==> sum {k | k < G} (\k. c k * real_of_int(n k x y)) = &0)
           ==> !k. k < G ==> c k = &0) /\
        (!x y. x IN Xs /\ y IN Xs
               ==> real_of_int(m x y) =
                   sum {k | k < G} (\k. zr k * real_of_int(n k x y)))
        ==> ?D d. ~(D = &0) /\
                  !x y. x IN Xs /\ y IN Xs
                        ==> D * m x y =
                            isum {k | k < G} (\k. d k * n k x y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ri") (LABEL_TAC "rel")) THEN
  MP_TAC(ISPECL
   [`(Xs:P->bool) CROSS Xs`; `G INSERT {k:num | k < G}`;
    `\(k:num) (p:P#P). if k < G then (n:num->P->P->int) k (FST p) (SND p)
                       else m (FST p) (SND p)`;
    `\k:num. if k < G then (zr:num->real) k else -- &1`]
   REAL_DEPENDENT_IMP_INT_DEPENDENT) THEN
  SIMP_TAC[FINITE_INSERT; FINITE_NUMSEG_LT; FORALL_IN_CROSS; FST; SND;
           SUM_CLAUSES; ISUM_CLAUSES; IN_ELIM_THM; LT_REFL] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "rel" (MP_TAC o SPECL [`x:P`; `y:P`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; MGL_SUMS_TAC THEN REAL_ARITH_TAC];
      EXISTS_TAC `G:num` THEN REWRITE_TAC[IN_INSERT; LT_REFL] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int`
   (CONJUNCTS_THEN2 (LABEL_TAC "cr") MP_TAC)) THEN
  REWRITE_TAC[IN_INSERT; IN_ELIM_THM] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`--((c:num->int) G)`; `c:num->int`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_NEG_EQ_0] THEN DISCH_TAC THEN
    REMOVE_THEN "ri" (MP_TAC o REWRITE_RULE
     [GSYM int_mul_th; GSYM int_isum; GSYM int_of_num_th; GSYM int_eq] o
     SPEC `\k:num. real_of_int((c:num->int) k)`) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "cr" (MP_TAC o SPECL [`x:P`; `y:P`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[INT_MUL_LZERO; INT_ADD_LID];
      ASM_SMT_TAC[]];
    REPEAT STRIP_TAC THEN
    USE_THEN "cr" (MP_TAC o SPECL [`x:P`; `y:P`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MGL_SUMS_TAC THEN CONV_TAC INT_RING]);;

(* ------------------------------------------------------------------------- *)
(* Perturbation. Rows Lm y k (y in Xs, k < G) and a basis rho l of the rows: *)
(* a real combination of the Lm y k with coefficients a' differs from the    *)
(* one with coefficients a by a combination of the rho l whose coefficients  *)
(* are linear in a' - a.                                                     *)
(* ------------------------------------------------------------------------- *)

let PERIOD_DATA_PERTURBATION_COORDS = prove
 (`!(Xs:P->bool) G (Lm:P->num->num->complex) (rho:num->num->complex).
        FINITE Xs /\
        (!u:num->complex.
           ?z. !j. j < G ==> u j = vsum {k | k < G} (\k. z k * rho k j))
        ==> ?ze:P->num->num->complex.
              !(a:P->real) a' k j.
                 j < G
                 ==> vsum Xs (\y. Cx(a' y) * Lm y k j) =
                     vsum Xs (\y. Cx(a y) * Lm y k j) +
                     vsum {l | l < G}
                      (\l. vsum Xs (\y. Cx(a' y - a y) * ze y k l) *
                           rho l j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sp")) THEN
  USE_THEN "sp" (fun th -> MP_TAC(GEN `y:P` (GEN `k:num`
    (SPEC `\j:num. (Lm:P->num->num->complex) y k j` th)))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `ze:P->num->num->complex` THEN DISCH_THEN(LABEL_TAC "ze") THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs (\y:P. Cx(a y) * (Lm:P->num->num->complex) y k j) +
    vsum Xs (\y. Cx(a' y - a y) * Lm y k j)` THEN
  CONJ_TAC THENL
   [MGL_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[CX_SUB] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\y:P. Cx(a' y - a y) *
            vsum {l | l < G}
                 (\l. (ze:P->num->num->complex) y k l *
                      (rho:num->num->complex) l j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "ze" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT]]);;

let PERIOD_DATA_PERTURBATION_REGROUP = prove
 (`!G (rho:num->num->complex) (ma:num->num->complex)
    (mb:num->num->complex) (al:num->real) (be:num->real) (j:num).
        vsum {k | k < G}
         (\k. Cx(al k) *
              (rho k j + vsum {l | l < G} (\l. ma k l * rho l j)) +
              Cx(be k) *
              (ii * rho k j + vsum {l | l < G} (\l. mb k l * rho l j))) =
        vsum {l | l < G}
         (\l. ((Cx(al l) + ii * Cx(be l)) +
               vsum {k | k < G}
                    (\k. Cx(al k) * ma k l + Cx(be k) * mb k l)) *
              rho l j)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_ADD_RDISTRIB; VSUM_ADD;
           GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
           FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(s2:complex) = s2' /\ d1 = d1' /\ d2 = d2'
    ==> ((s1:complex) + d1) + s2 + d2 = (s1 + s2') + d1' + d2'`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The rows rho k and ii * rho k (k < G) written through the rows Lm y k     *)
(* with real coefficients a, b: nearby real coefficients a', b' still give   *)
(* rows that are independent over the reals.                                 *)
(* ------------------------------------------------------------------------- *)

let PERIOD_DATA_PERTURBATION = prove
 (`!(Xs:P->bool) G (Lm:P->num->num->complex) (rho:num->num->complex)
    (a:P->real) (b:P->real).
        FINITE Xs /\
        (!k j. k < G /\ j < G
               ==> rho k j = vsum Xs (\y. Cx(a y) * Lm y k j)) /\
        (!k j. k < G /\ j < G
               ==> ii * rho k j = vsum Xs (\y. Cx(b y) * Lm y k j)) /\
        (!u:num->complex.
           ?z. !j. j < G ==> u j = vsum {k | k < G} (\k. z k * rho k j)) /\
        (!z. (!j. j < G
                  ==> vsum {k | k < G} (\k. z k * rho k j) = Cx(&0))
             ==> !k. k < G ==> z k = Cx(&0))
        ==> ?e. &0 < e /\
                !a' b'.
                   (!y. y IN Xs
                        ==> abs(a' y - a y) <= e /\ abs(b' y - b y) <= e)
                   ==> !(al:num->real) (be:num->real).
                         (!j. j < G
                              ==> vsum {k | k < G}
                                   (\k. Cx(al k) *
                                        vsum Xs (\y. Cx(a' y) * Lm y k j) +
                                        Cx(be k) *
                                        vsum Xs (\y. Cx(b' y) * Lm y k j)) =
                                  Cx(&0))
                         ==> !k. k < G ==> al k = &0 /\ be k = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "r1")
   (CONJUNCTS_THEN2 (LABEL_TAC "r2") (CONJUNCTS_THEN2 (LABEL_TAC "sp")
     (LABEL_TAC "in"))))) THEN
  MP_TAC(ISPECL [`Xs:P->bool`; `G:num`; `Lm:P->num->num->complex`;
                 `rho:num->num->complex`] PERIOD_DATA_PERTURBATION_COORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ze:P->num->num->complex` (LABEL_TAC "ze")) THEN
  ABBREV_TAC
   `cz = sum {k | k < G}
          (\k. sum {l | l < G}
                (\l. sum Xs
                      (\y:P. norm((ze:P->num->num->complex) y k l))))` THEN
  SUBGOAL_THEN `&0 <= cz` ASSUME_TAC THENL
   [EXPAND_TAC "cz" THEN
    REPEAT(MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN
           REWRITE_TAC[]) THEN
    REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k l. k < G /\ l < G
          ==> sum Xs (\y:P. norm((ze:P->num->num->complex) y k l)) <= cz`
  (LABEL_TAC "zb") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {l | l < G}
          (\l. sum Xs (\y:P. norm((ze:P->num->num->complex) y k l)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\l:num. sum Xs (\y:P. norm((ze:P->num->num->complex) y k l))`;
        `sum {l | l < G}
             (\l. sum Xs (\y:P. norm((ze:P->num->num->complex) y k l)))`;
        `{l:num | l < G}`] SUM_POS_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; REAL_LE_REFL; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE THEN
        REWRITE_TAC[NORM_POS_LE];
        DISCH_THEN(MP_TAC o SPEC `l:num`) THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "cz" THEN
      MP_TAC(ISPECL
       [`\k:num. sum {l | l < G}
                  (\l. sum Xs
                        (\y:P. norm((ze:P->num->num->complex) y k l)))`;
        `sum {k | k < G}
          (\k. sum {l | l < G}
                (\l. sum Xs
                      (\y:P. norm((ze:P->num->num->complex) y k l))))`;
        `{k:num | k < G}`] SUM_POS_BOUND) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; REAL_LE_REFL; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN
        REPEAT(MATCH_MP_TAC SUM_POS_LE THEN REPEAT STRIP_TAC THEN
               REWRITE_TAC[]) THEN
        REWRITE_TAC[NORM_POS_LE];
        DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 * (&G + &1) * (&1 + cz)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MP_TAC(SPEC `G:num` REAL_POS) THEN REAL_ARITH_TAC;
      UNDISCH_TAC `&0 <= cz` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&G * (&2 * (inv(&4 * (&G + &1) * (&1 + cz)) * cz)) <= &1 / &2`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH
     `g * (&2 * (i * c)) = (g * &2 * c) * i`] THEN
    REWRITE_TAC[GSYM real_div] THEN
    MGL_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    MP_TAC(SPEC `G:num` REAL_POS) THEN UNDISCH_TAC `&0 <= cz` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `inv(&4 * (&G + &1) * (&1 + cz))` THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ABBREV_TAC `e = inv(&4 * (&G + &1) * (&1 + cz))` THEN
  SUBGOAL_THEN `&0 <= e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN MATCH_MP_TAC REAL_LE_INV THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a':P->real`; `b':P->real`] THEN
  DISCH_THEN(LABEL_TAC "cl") THEN
  MAP_EVERY X_GEN_TAC [`al:num->real`; `be:num->real`] THEN
  DISCH_THEN(LABEL_TAC "rl") THEN
  ABBREV_TAC
   `ma = \(k:num) (l:num).
           vsum Xs (\y:P. Cx(a' y - a y) *
                          (ze:P->num->num->complex) y k l)` THEN
  ABBREV_TAC
   `mb = \(k:num) (l:num).
           vsum Xs (\y:P. Cx(b' y - b y) *
                          (ze:P->num->num->complex) y k l)` THEN
  SUBGOAL_THEN
   `!k j. k < G /\ j < G
          ==> vsum Xs (\y:P. Cx(a' y) * (Lm:P->num->num->complex) y k j) =
              rho k j +
              vsum {l | l < G} (\l. (ma:num->num->complex) k l * rho l j) /\
              vsum Xs (\y:P. Cx(b' y) * Lm y k j) =
              ii * rho k j +
              vsum {l | l < G} (\l. (mb:num->num->complex) k l * rho l j)`
  (LABEL_TAC "xab") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "r1" (MP_TAC o SPECL [`k:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "r2" (MP_TAC o SPECL [`k:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "ma" THEN EXPAND_TAC "mb" THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN USE_THEN "ze" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "in" (MP_TAC o SPEC
   `\l:num. (Cx(al l) + ii * Cx(be l)) +
            vsum {k | k < G}
                 (\k. Cx(al k) * (ma:num->num->complex) k l +
                      Cx(be k) * (mb:num->num->complex) k l)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM PERIOD_DATA_PERTURBATION_REGROUP] THEN
    USE_THEN "rl" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "xab" (MP_TAC o SPECL [`k:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "key")] THEN
  SUBGOAL_THEN
   `!(d:P->real) k l.
        (!y. y IN Xs ==> abs(d y) <= e) /\ k < G /\ l < G
        ==> norm(vsum Xs (\y:P. Cx(d y) * (ze:P->num->num->complex) y k l))
            <= e * cz`
  (LABEL_TAC "nb") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum Xs (\y:P. e * norm((ze:P->num->num->complex) y k l))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "zb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = sum {k | k < G}
             (\k. abs((al:num->real) k) + abs((be:num->real) k))` THEN
  SUBGOAL_THEN
   `!l. l < G ==> abs((al:num->real) l) + abs((be:num->real) l) <=
                  &2 * ((e * cz) * tt)`
  (LABEL_TAC "eb") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "key" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_RING
     `(x:complex) + y = Cx(&0) ==> x = --y`)) THEN
    DISCH_THEN(fun th ->
      MP_TAC(AP_TERM `Re` th) THEN MP_TAC(AP_TERM `Im` th) THEN
      MP_TAC(AP_TERM `norm:complex->real` th)) THEN
    REWRITE_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
                RE_NEG; IM_NEG; NORM_NEG; REAL_NEG_0; REAL_ADD_LID;
                REAL_ADD_RID] THEN
    DISCH_THEN(K ALL_TAC) THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_ABS_NEG] THEN
    MP_TAC(SPEC
     `vsum {k | k < G}
           (\k'. Cx(al k') * (ma:num->num->complex) k' l +
                 Cx(be k') * (mb:num->num->complex) k' l)`
     COMPLEX_NORM_GE_RE_IM) THEN
    MATCH_MP_TAC(REAL_ARITH
     `n <= c ==> abs r <= n /\ abs i <= n ==> abs r + abs i <= &2 * c`) THEN
    EXPAND_TAC "tt" THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH lhand NORM_TRIANGLE o lhand o snd) THEN
    MATCH_MP_TAC(REAL_ARITH `(p:real) <= q ==> n <= p ==> n <= q`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ADD_LDISTRIB] THEN
    EXPAND_TAC "ma" THEN EXPAND_TAC "mb" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    USE_THEN "nb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cl" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `tt = &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= tt` ASSUME_TAC THENL
     [EXPAND_TAC "tt" THEN MATCH_MP_TAC SUM_POS_LE THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`{k:num | k < G}`;
      `\k:num. abs((al:num->real) k) + abs((be:num->real) k)`;
      `&2 * (e * cz) * tt`] SUM_BOUND) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`&G * &2 * e * cz`; `&1 / &2`; `tt:real`]
      REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 <= tt` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k:num. abs((al:num->real) k) + abs((be:num->real) k)`;
    `{k:num | k < G}`] SUM_POS_EQ_0) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finitely many rational numbers have a common denominator.                 *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_COMMON_DENOMINATOR_FINITE = prove
 (`!s:K->bool.
        FINITE s
        ==> !f:K->real.
              (!y. y IN s ==> rational(f y))
              ==> ?n. ~(n = 0) /\ !y. y IN s ==> integer(&n * f y)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `1` THEN
    REWRITE_TAC[NOT_IN_EMPTY; ARITH_EQ];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `s:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `f:K->real` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[RATIONAL_ALT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `q:num`] THEN STRIP_TAC THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `f:K->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `n * q:num` THEN ASM_REWRITE_TAC[MULT_EQ_0] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `integer(&q * (f:K->real) x)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&q * (f:K->real) x = &p \/ &q * f x = -- &p` MP_TAC THENL
     [UNDISCH_TAC `abs((f:K->real) x) = &p / &q` THEN
      UNDISCH_TAC `~(q = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
      SPEC_TAC(`(f:K->real) x`,`t:real`) THEN GEN_TAC THEN
      REWRITE_TAC[real_abs] THEN COND_CASES_TAC THEN CONV_TAC REAL_FIELD;
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `(n * q) * x:real = n * (q * x)`];
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(n * q) * x:real = q * (n * x)`]] THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS INTEGER_CLOSED)) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED]);;

(* An integer combination of the basis rows, multiplied by a matrix, written *)
(* through the integer matrix N i.                                           *)

let PERIOD_DATA_INTEGER_ROWS = prove
 (`!(II:I->bool) (Xs:P->bool) G (N:I->P->P->int) (lam:P->num->complex)
    (Sm:I->num->num->real) (v:P->int) i j.
        FINITE Xs /\
        (!i x j. i IN II /\ x IN Xs /\ j < G
                 ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                     vsum Xs (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
        i IN II /\ j < G
        ==> vsum Xs (\x. Cx(real_of_int(v x)) *
                         vsum {a | a < G} (\a. lam x a * Cx(Sm i a j))) =
            vsum Xs (\y. Cx(real_of_int(isum Xs (\x. v x * N i x y))) *
                         lam y j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "h") STRIP_ASSUME_TAC)) THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\x:P. Cx(real_of_int(v x)) *
            vsum Xs (\y:P. Cx(real_of_int((N:I->P->P->int) i x y)) *
                           (lam:P->num->complex) y j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    USE_THEN "h" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\y:P. vsum Xs (\x:P. Cx(real_of_int(v x)) *
                           Cx(real_of_int((N:I->P->P->int) i x y))) *
            (lam:P->num->complex) y j)` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM CX_MUL; VSUM_CX; int_isum; int_mul_th]]);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the integer structure of period data with a real structure.  *)
(* ------------------------------------------------------------------------- *)

let PERIOD_DATA_INTEGER_STRUCTURE = prove
 (`!(II:I->bool) (Xs:P->bool) G (N:I->P->P->int) (lam:P->num->complex)
    (Sm:I->num->num->real) (ph:num->complex).
        FINITE Xs /\
        (!u:num->complex.
           ?r:P->real.
              !j. j < G ==> u j = vsum Xs (\y. Cx(r y) * lam y j)) /\
        (!r:P->real.
           (!j. j < G ==> vsum Xs (\y. Cx(r y) * lam y j) = Cx(&0))
           ==> !y. y IN Xs ==> r y = &0) /\
        (!i i' a c.
            i IN II /\ i' IN II /\ a < G /\ c < G
            ==> vsum {b | b < G} (\b. Cx(Sm i a b) * Cx(Sm i' b c)) =
                vsum {b | b < G} (\b. Cx(Sm i' a b) * Cx(Sm i b c))) /\
        (!i x j. i IN II /\ x IN Xs /\ j < G
                 ==> vsum {a | a < G} (\a. lam x a * Cx(Sm i a j)) =
                     vsum Xs (\y. Cx(real_of_int(N i x y)) * lam y j)) /\
        (!c:num->complex.
            (!i. i IN II
                 ==> vsum {j | j < G}
                      (\j. vsum {a | a < G} (\a. ph a * Cx(Sm i a j)) * c j) =
                     Cx(&0))
            ==> !j. j < G ==> c j = Cx(&0))
        ==> ?(w:num->I) (v0:P->int) (v1:P->int).
              (!k. k < G ==> w k IN II) /\
              (!c0 c1:num->int.
                  (!y. y IN Xs
                       ==> isum {k | k < G}
                            (\k. c0 k * isum Xs (\x. v0 x * N (w k) x y) +
                                 c1 k * isum Xs (\x. v1 x * N (w k) x y)) =
                           &0)
                  ==> !k. k < G ==> c0 k = &0 /\ c1 k = &0) /\
              (!i. i IN II
                   ==> ?D d. ~(D = &0) /\
                             !x y. x IN Xs /\ y IN Xs
                                   ==> D * N i x y =
                                       isum {k | k < G}
                                            (\k. d k * N (w k) x y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ex")
   (CONJUNCTS_THEN2 (LABEL_TAC "uq") (CONJUNCTS_THEN2 (LABEL_TAC "comm")
     (CONJUNCTS_THEN2 (LABEL_TAC "h") (LABEL_TAC "cyc")))))) THEN
  USE_THEN "cyc" (MP_TAC o MATCH_MP PERIOD_ROWS_BASIS) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->I`
   (CONJUNCTS_THEN2 (LABEL_TAC "wI")
     (CONJUNCTS_THEN2 (LABEL_TAC "sp") (LABEL_TAC "in")))) THEN
  SUBGOAL_THEN
   `!i. i IN II
        ==> ?D d. ~(D = &0) /\
                  !x y:P. x IN Xs /\ y IN Xs
                          ==> D * (N:I->P->P->int) i x y =
                              isum {k | k < G}
                                   (\k. d k * N ((w:num->I) k) x y)`
  (LABEL_TAC "o2") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`II:I->bool`; `G:num`; `Sm:I->num->num->real`; `ph:num->complex`;
      `w:num->I`] PERIOD_MATRICES_REAL_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `zr:num->real`) THEN
    MATCH_MP_TAC PERIOD_DATA_RATIONAL_RELATIONS THEN
    EXISTS_TAC `zr:num->real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC PERIOD_DATA_REAL_INDEPENDENT THEN
      MAP_EVERY EXISTS_TAC
       [`II:I->bool`; `lam:P->num->complex`; `Sm:I->num->num->real`;
        `ph:num->complex`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC PERIOD_DATA_REAL_RELATIONS THEN
      MAP_EVERY EXISTS_TAC
       [`II:I->bool`; `lam:P->num->complex`; `Sm:I->num->num->real`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ex" (MP_TAC o SPEC `ph:num->complex`) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:P->real` (LABEL_TAC "a")) THEN
  USE_THEN "ex" (MP_TAC o SPEC `\j:num. ii * (ph:num->complex) j`) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:P->real` (LABEL_TAC "b")) THEN
  MP_TAC(ISPECL
   [`Xs:P->bool`; `G:num`;
    `\(y:P) (k:num) (j:num).
        vsum {c | c < G}
             (\c. (lam:P->num->complex) y c *
                  Cx((Sm:I->num->num->real) ((w:num->I) k) c j))`;
    `\(k:num) (j:num).
        vsum {c | c < G}
             (\c. (ph:num->complex) c *
                  Cx((Sm:I->num->num->real) ((w:num->I) k) c j))`;
    `a:P->real`; `b:P->real`] PERIOD_DATA_PERTURBATION) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum {c | c < G}
         (\c. vsum Xs (\y:P. Cx(a y) * (lam:P->num->complex) y c) *
              Cx((Sm:I->num->num->real) ((w:num->I) k) c j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `c:num` THEN DISCH_TAC THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN USE_THEN "a" MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT]];
      TRANS_TAC EQ_TRANS
       `vsum {c | c < G}
         (\c. vsum Xs (\y:P. Cx(b y) * (lam:P->num->complex) y c) *
              Cx((Sm:I->num->num->real) ((w:num->I) k) c j))` THEN
      CONJ_TAC THENL
       [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
        MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `c:num` THEN DISCH_TAC THEN
        USE_THEN "b" (MP_TAC o SPEC `c:num`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC VSUM_ROW_MATRIX_ASSOC THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pert"))) THEN
  MP_TAC(GEN `x:real` (SPECL [`x:real`; `e:real`] RATIONAL_APPROXIMATION)) THEN
  ASM_REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:real->real` (LABEL_TAC "ra")) THEN
  MP_TAC(ISPEC `Xs:P->bool` RATIONAL_COMMON_DENOMINATOR_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `\y:P. (ra:real->real) (a y)` th) THEN
    MP_TAC(SPEC `\y:P. (ra:real->real) (b y)` th)) THEN
  USE_THEN "ra" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `n2:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `v0 = \y:P. int_of_real(&(n1 * n2) * ra((a:P->real) y))` THEN
  ABBREV_TAC `v1 = \y:P. int_of_real(&(n1 * n2) * ra((b:P->real) y))` THEN
  SUBGOAL_THEN
   `!y:P. y IN Xs
          ==> real_of_int((v0:P->int) y) = &(n1 * n2) * ra((a:P->real) y) /\
              real_of_int((v1:P->int) y) = &(n1 * n2) * ra((b:P->real) y)`
  (LABEL_TAC "vv") THENL
   [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    EXPAND_TAC "v0" THEN EXPAND_TAC "v1" THEN REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_OF_INT_OF_REAL THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THENL
     [ONCE_REWRITE_TAC[REAL_ARITH `(n1 * n2) * x:real = n2 * (n1 * x)`];
      ONCE_REWRITE_TAC[REAL_ARITH `(n1 * n2) * x:real = n1 * (n2 * x)`]] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS INTEGER_CLOSED)) THEN
    ASM_SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:num->I`; `v0:P->int`; `v1:P->int`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`c0:num->int`; `c1:num->int`] THEN
  DISCH_THEN(LABEL_TAC "ci") THEN
  REWRITE_TAC[int_eq; int_of_num_th] THEN
  USE_THEN "pert" (MP_TAC o SPECL
   [`\y:P. (ra:real->real) (a y)`; `\y:P. (ra:real->real) (b y)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [USE_THEN "ra" (fun th -> MESON_TAC[th; REAL_LT_IMP_LE]); ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\k:num. real_of_int((c0:num->int) k)`;
    `\k:num. real_of_int((c1:num->int) k)`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!d x. ~(d = Cx(&0)) /\ d * x = Cx(&0) ==> x = Cx(&0)`) THEN
  EXISTS_TAC `Cx(&(n1 * n2))` THEN
  ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; MULT_EQ_0] THEN
  SUBGOAL_THEN
   `!(v:P->int) (f:P->real) k.
        (!y. y IN Xs ==> real_of_int(v y) = &(n1 * n2) * ra(f y)) /\ k < G
        ==> Cx(&(n1 * n2)) *
            vsum Xs
             (\y. Cx(ra(f y)) *
                  vsum {c | c < G}
                       (\c. (lam:P->num->complex) y c *
                            Cx((Sm:I->num->num->real) ((w:num->I) k) c j))) =
            vsum Xs
             (\y. Cx(real_of_int
                      (isum Xs (\x. v x * (N:I->P->P->int) (w k) x y))) *
                  lam y j)`
  (LABEL_TAC "uu") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`II:I->bool`; `Xs:P->bool`; `G:num`; `N:I->P->P->int`;
      `lam:P->num->complex`; `Sm:I->num->num->real`; `v:P->int`;
      `(w:num->I) k`; `j:num`] PERIOD_DATA_INTEGER_ROWS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "wI" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MGL_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `(y:P) IN Xs`))) THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {k | k < G}
     (\k. vsum Xs
           (\y:P. (Cx(real_of_int((c0:num->int) k)) *
                   Cx(real_of_int
                       (isum Xs (\x. (v0:P->int) x *
                                     (N:I->P->P->int) ((w:num->I) k) x y))) +
                   Cx(real_of_int((c1:num->int) k)) *
                   Cx(real_of_int
                       (isum Xs (\x. (v1:P->int) x * N (w k) x y)))) *
                  (lam:P->num->complex) y j))` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV
     [GSYM(MATCH_MP VSUM_COMPLEX_LMUL (SPEC `G:num` FINITE_NUMSEG_LT))] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
    MGL_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL] THEN
    USE_THEN "uu" (MP_TAC o SPECL [`v0:P->int`; `a:P->real`; `k:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "vv" (fun th -> MESON_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "uu" (MP_TAC o SPECL [`v1:P->int`; `b:P->real`; `k:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "vv" (fun th -> MESON_TAC[th]);
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MGL_SUMS_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum Xs
     (\y:P. vsum {k | k < G}
             (\k. (Cx(real_of_int((c0:num->int) k)) *
                   Cx(real_of_int
                       (isum Xs (\x. (v0:P->int) x *
                                     (N:I->P->P->int) ((w:num->I) k) x y))) +
                   Cx(real_of_int((c1:num->int) k)) *
                   Cx(real_of_int
                       (isum Xs (\x. (v1:P->int) x * N (w k) x y)))) *
                  (lam:P->num->complex) y j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_SWAP_SUMMANDS THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `y:P` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_ADD; VSUM_CX; GSYM int_mul_th;
              GSYM int_add_th; GSYM int_isum] THEN
  USE_THEN "ci" (MP_TAC o SPEC `y:P`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO]);;

the_interface := mg_lat_linear_saved_interface;;
type_invention_error := mg_lat_linear_saved_tie;;
