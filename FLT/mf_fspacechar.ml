(* ========================================================================= *)
(* Characters of a commuting family of operators on a finite-dimensional     *)
(* space of functions on the upper half-plane are eigenvalue systems.        *)
(*                                                                           *)
(* The setting is that of mf_spectral.ml: fspace S (a space of functions,    *)
(* compared on the upper half-plane), fdimle d S (a dimension bound), opfam  *)
(* S R (\x. x) (the members of R map S to S, are linear, respect equality on *)
(* the upper half-plane and commute on S).                                   *)
(*                                                                           *)
(*   fspace_dimbound m V: every family of more than m members of V is        *)
(*   linearly dependent on the upper half-plane (FSPACE_DIMBOUND_FDIMLE: it  *)
(*   follows from fdimle; FSPACE_DIMBOUND_PROPER: a proper subspace has a    *)
(*   smaller bound;                                                          *)
(*   FSPACE_DIMBOUND_IMAGE: so has the image of an operator with a nonzero   *)
(*   kernel).                                                                *)
(*                                                                           *)
(*   opfam_admissible R chi V: the function chi on R respects the complex    *)
(*   linear relations that hold among members of R as operators on V         *)
(*   (OPFAM_ADMISSIBLE_IMAGE: it passes to the image of x - chi(x)).         *)
(*                                                                           *)
(*   FSPACE_CHARACTER_EIGENVECTOR: let R be closed under composition, chi    *)
(*   multiplicative on R with chi(e) = 1 for a member e that acts as the     *)
(*   identity on S, and chi admissible on S. Then S has a member g, not zero *)
(*   on the upper half-plane, with x g = chi(x) g there for every x in R.    *)
(*                                                                           *)
(* The proof is an induction on the dimension bound                          *)
(* (FSPACE_CHARACTER_EIGENVECTOR_BOUND): if every x - chi(x) vanishes on V,  *)
(* any nonzero member of V is an eigenvector (FSPACE_CHARACTER_EIGENVECTOR_  *)
(* SCALAR; V is not zero since chi(e) = 1 and chi is admissible); if not,    *)
(* the image of V under one x0 - chi(x0) that does not vanish is a subspace  *)
(* that the family maps to itself (FSPACE_OP_IMAGE_EIGENK), with a smaller   *)
(* bound, on which chi is still admissible.                                  *)
(*                                                                           *)
(* The numeral priority num is pinned after the needs line and the           *)
(* interface is restored at the end of the file.                             *)
(* ========================================================================= *)

needs "FLT/mf_newform_transport.ml";;

let mf_fspacechar_saved_interface = !the_interface;;
prioritize_num();;

let fspace_dimbound = new_definition
 `fspace_dimbound m (V:(complex->complex)->bool) <=>
    !J (u:num->complex->complex).
        FINITE J /\ m < CARD J /\ (!j. j IN J ==> u j IN V)
        ==> ?c. (?j. j IN J /\ ~(c j = Cx(&0))) /\
                !z. z IN upper_halfplane
                    ==> vsum J (\j. c j * u j z) = Cx(&0)`;;

let FSPACE_DIMBOUND_FDIMLE = prove
 (`!d S. fspace S /\ fdimle d S ==> fspace_dimbound d S`,
  REWRITE_TAC[fspace_dimbound] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FDIMLE_LIN_DEP THEN
  MAP_EVERY EXISTS_TAC [`d:num`; `S:(complex->complex)->bool`] THEN
  ASM_REWRITE_TAC[]);;

let FSPACE_DIMBOUND_0 = prove
 (`!V g. fspace_dimbound 0 V /\ g IN V ==> !z. z IN upper_halfplane
  ==> g z = Cx(&0)`,
  REWRITE_TAC[fspace_dimbound] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (MP_TAC o SPECL [`{0}`; `\j:num. (g:complex->complex)`]) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[FINITE_SING; CARD_SING; ARITH; IN_SING;
                  FORALL_UNWIND_THM2; UNWIND_THM2; VSUM_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE]);;

let FSPACE_DIMBOUND_PROPER = prove
 (`!m V K g1.
        fspace K /\ fspace_dimbound (SUC m) V /\ K SUBSET V /\
        g1 IN V /\ ~(g1 IN K)
        ==> fspace_dimbound m K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[fspace_dimbound] THEN
  MAP_EVERY X_GEN_TAC [`J:num->bool`; `u:num->complex->complex`] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `J:num->bool` num_FINITE_AVOID) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  UNDISCH_TAC `fspace_dimbound (SUC m) V` THEN
    REWRITE_TAC[fspace_dimbound] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(n0:num) INSERT J`;
    `\j:num. if j = n0 then (g1:complex->complex)
             else (u:num->complex->complex) j`]) THEN
  SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; LT_SUC; ASSUME `FINITE(J:num->bool)`;
           ASSUME `~((n0:num) IN J)`; ASSUME `m < CARD(J:num->bool)`] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rel"))) THEN
  REWRITE_TAC[IN_INSERT] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> c (n0:num) * (g1:complex->complex) z +
            vsum J (\j. c j * (u:num->complex->complex) j z) = Cx(&0)`
  (LABEL_TAC "rel2") THENL
   [REPEAT STRIP_TAC THEN REMOVE_THEN "rel" (MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    MATCH_MP_TAC(MESON[] `a:complex = b ==> (a = c ==> b = c)`) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN SUBGOAL_THEN `~(j:num = n0)`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `c (n0:num) = Cx(&0)` THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
     ASSUME_TAC)) THEN
    EXISTS_TAC `c:num->complex` THEN CONJ_TAC THENL
     [EXISTS_TAC `j:num` THEN ASM_SMT_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "rel2" (MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]];
    DISCH_THEN(K ALL_TAC) THEN
    SUBGOAL_THEN `(g1:complex->complex) IN K` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC FSPACE_UHP THEN
    EXISTS_TAC `\z. vsum J (\j. (--inv(c (n0:num)) * c j) *
                                (u:num->complex->complex) j z)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FSPACE_VSUM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "rel2" (MP_TAC o SPEC `z:complex`) THEN
        ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
      UNDISCH_TAC `~(c (n0:num) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD]]);;

let VSUM_INSERT_AVOID_EIGENK = prove
 (`!J n0 (c:num->complex) a b.
        FINITE J /\ ~(n0 IN J)
        ==> vsum (n0 INSERT J) (\j. c j * (if j = n0 then a else b j)) =
            c n0 * a + vsum J (\j. c j * b j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(j:num = n0)` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

let VSUM_INSERT_AVOID_OP_EIGENK = prove
 (`!J n0 (c:num->complex) (t:(complex->complex)->complex->complex) a b z.
        FINITE J /\ ~(n0 IN J)
        ==> vsum (n0 INSERT J) (\j. c j * t (if j = n0 then a else b j) z) =
            c n0 * t a z + vsum J (\j. c j * t (b j) z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(j:num = n0)` (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

let FSPACE_DIMBOUND_IMAGE = prove
 (`!S R (x0:(complex->complex)->complex->complex) lam m V g0.
        fspace S /\ opfam S R (\x. x) /\ x0 IN R /\ V SUBSET S /\
        fspace_dimbound (SUC m) V /\ g0 IN V /\
        ~(!z. z IN upper_halfplane ==> g0 z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> x0 g0 z = lam * g0 z)
        ==> fspace_dimbound m
              {h | ?g. g IN V /\ !z. z IN upper_halfplane
               ==> h z = x0 g z - lam * g z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[fspace_dimbound; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`J:num->bool`; `u:num->complex->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:num->complex->complex` (LABEL_TAC "gg")) THEN
  MP_TAC(SPEC `J:num->bool` num_FINITE_AVOID) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN
  SUBGOAL_THEN `!j. j IN J ==> (gg:num->complex->complex) j IN S`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:complex->complex) IN S` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `fspace_dimbound (SUC m) V` THEN
    REWRITE_TAC[fspace_dimbound] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`(n0:num) INSERT J`;
    `\j:num. if j = n0 then (g0:complex->complex)
             else (gg:num->complex->complex) j`]) THEN
  SIMP_TAC[FINITE_INSERT; CARD_CLAUSES; LT_SUC; ASSUME `FINITE(J:num->bool)`;
           ASSUME `~((n0:num) IN J)`; ASSUME `m < CARD(J:num->bool)`] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->complex`
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rel"))) THEN
  REWRITE_TAC[IN_INSERT] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> vsum J (\j. c j * (u:num->complex->complex) j z) = Cx(&0)`
  (LABEL_TAC "rel2") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "rel"
    (fun th -> MP_TAC(MATCH_MP th (ASSUME `z IN upper_halfplane`))) THEN
    REWRITE_TAC[COND_RATOR] THEN
    SIMP_TAC[VSUM_INSERT_AVOID_EIGENK; ASSUME `FINITE(J:num->bool)`;
             ASSUME `~((n0:num) IN J)`] THEN
    DISCH_THEN(LABEL_TAC "r0") THEN
    SUBGOAL_THEN
     `vsum ((n0:num) INSERT J)
        (\j. c j * (x0:(complex->complex)->complex->complex)
                     (if j = n0 then (g0:complex->complex)
                      else (gg:num->complex->complex) j) z) = Cx(&0)`
    MP_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`S:(complex->complex)->bool`;
        `R:((complex->complex)->complex->complex)->bool`;
        `\x:(complex->complex)->complex->complex. x`;
        `x0:(complex->complex)->complex->complex`;
        `\j:num. if j = n0 then (g0:complex->complex)
                 else (gg:num->complex->complex) j`;
        `c:num->complex`; `(n0:num) INSERT J`; `z:complex`] OPFAM_VSUM)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[FINITE_INSERT; FORALL_IN_INSERT] THEN
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SMT_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      TRANS_TAC EQ_TRANS
       `(x0:(complex->complex)->complex->complex) (\w. Cx(&0)) z` THEN
      CONJ_TAC THENL
       [MP_TAC(BETA_RULE(ISPECL
         [`S:(complex->complex)->bool`;
          `R:((complex->complex)->complex->complex)->bool`;
          `\x:(complex->complex)->complex->complex. x`;
          `x0:(complex->complex)->complex->complex`;
          `\w:complex. Cx(&0)`;
          `\w. vsum ((n0:num) INSERT J)
                 (\j. c j * (if j = n0 then (g0:complex->complex)
                             else (gg:num->complex->complex) j) w)`;
          `z:complex`] OPFAM_UHP)) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FSPACE_0];
        MP_TAC(BETA_RULE(ISPECL
         [`S:(complex->complex)->bool`;
          `R:((complex->complex)->complex->complex)->bool`;
          `\x:(complex->complex)->complex->complex. x`;
          `x0:(complex->complex)->complex->complex`; `z:complex`]
         OPFAM_ZERO)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SIMP_TAC[VSUM_INSERT_AVOID_OP_EIGENK; ASSUME `FINITE(J:num->bool)`;
             ASSUME `~((n0:num) IN J)`] THEN
    DISCH_THEN(LABEL_TAC "r1") THEN
    TRANS_TAC EQ_TRANS
     `vsum J (\j. c j * (x0:(complex->complex)->complex->complex)
                           ((gg:num->complex->complex) j) z) -
      lam * vsum J (\j. c j * gg j z)` THEN
    CONJ_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB;
               ASSUME `FINITE(J:num->bool)`] THEN
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "gg" (fun th -> REWRITE_TAC[MATCH_MP (CONJUNCT2 (MATCH_MP th
        (ASSUME `(j:num) IN J`))) (ASSUME `z IN upper_halfplane`)]) THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    REMOVE_THEN "r0" MP_TAC THEN REMOVE_THEN "r1" MP_TAC THEN
    MP_TAC(MATCH_MP (SPEC `z:complex` (ASSUME
     `!z. z IN upper_halfplane
          ==> (x0:(complex->complex)->complex->complex) g0 z = lam * g0 z`))
     (ASSUME `z IN upper_halfplane`)) THEN
    SPEC_TAC(`vsum J (\j. c j * (gg:num->complex->complex) j z)`,
             `B:complex`) THEN
    GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `?j:num. j IN J /\ ~((c:num->complex) j = Cx(&0))` THENL
   [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `c:num->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(c (n0:num) = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane ==> (g0:complex->complex) z = Cx(&0)`
    (fun th -> ASM_SMT_TAC[th]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "rel"
  (fun th -> MP_TAC(MATCH_MP th (ASSUME `z IN upper_halfplane`))) THEN
  REWRITE_TAC[COND_RATOR] THEN
  SIMP_TAC[VSUM_INSERT_AVOID_EIGENK; ASSUME `FINITE(J:num->bool)`;
           ASSUME `~((n0:num) IN J)`] THEN
  SUBGOAL_THEN
   `vsum J (\j. c j * (gg:num->complex->complex) j z) = Cx(&0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `c (i:num) = Cx(&0)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    ASM_REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_ENTIRE]]);;

let OPFAM_ID_LINEAR = prove
 (`!S R (x:(complex->complex)->complex->complex) f g a b z.
        opfam S R (\x. x) /\ x IN R /\ f IN S /\ g IN S /\ z IN upper_halfplane
        ==> x (\w. a * f w + b * g w) z = a * x f z + b * x g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `\x:(complex->complex)->complex->complex. x`;
    `x:(complex->complex)->complex->complex`; `f:complex->complex`;
    `g:complex->complex`; `a:complex`; `b:complex`; `z:complex`]
    OPFAM_LINEAR)) THEN ASM_REWRITE_TAC[]);;

let OPFAM_ID_SUB = prove
 (`!S R (x:(complex->complex)->complex->complex) f g lam z.
        opfam S R (\x. x) /\ x IN R /\ f IN S /\ g IN S /\ z IN upper_halfplane
        ==> x (\w. f w - lam * g w) z = x f z - lam * x g z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (f:complex->complex) w - lam * g w) =
                (\w. Cx(&1) * f w + --lam * g w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `x:(complex->complex)->complex->complex`; `f:complex->complex`;
    `g:complex->complex`; `Cx(&1)`; `--lam:complex`; `z:complex`]
    OPFAM_ID_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

let OPFAM_ID_UHP = prove
 (`!S R (x:(complex->complex)->complex->complex) f g z.
        opfam S R (\x. x) /\ x IN R /\ f IN S /\
        (!w. w IN upper_halfplane ==> g w = f w) /\ z IN upper_halfplane
        ==> x g z = x f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `\x:(complex->complex)->complex->complex. x`;
    `x:(complex->complex)->complex->complex`; `f:complex->complex`;
    `g:complex->complex`; `z:complex`]
    OPFAM_UHP)) THEN ASM_REWRITE_TAC[]);;

let OPFAM_ID_COMMUTE = prove
 (`!S R (x:(complex->complex)->complex->complex) y f z.
        opfam S R (\x. x) /\ x IN R /\ y IN R /\ f IN S /\ z IN upper_halfplane
        ==> x (y f) z = y (x f) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `\x:(complex->complex)->complex->complex. x`;
    `x:(complex->complex)->complex->complex`;
    `y:(complex->complex)->complex->complex`; `f:complex->complex`;
    `z:complex`]
    OPFAM_COMMUTE)) THEN ASM_REWRITE_TAC[]);;

let FSPACE_OP_IMAGE_EIGENK =
  let opfam_id_zero = prove
   (`!S R (x:(complex->complex)->complex->complex) z.
          fspace S /\ opfam S R (\x. x) /\ x IN R /\ z IN upper_halfplane
          ==> x (\w. Cx(&0)) z = Cx(&0)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`S:(complex->complex)->bool`;
      `R:((complex->complex)->complex->complex)->bool`;
      `\x:(complex->complex)->complex->complex. x`;
      `x:(complex->complex)->complex->complex`; `z:complex`]
      OPFAM_ZERO)) THEN ASM_REWRITE_TAC[]) in
  prove
 (`!S R (x0:(complex->complex)->complex->complex) lam V.
        fspace S /\ opfam S R (\x. x) /\ x0 IN R /\ fspace V /\ V SUBSET S /\
        (!x g. x IN R /\ g IN V ==> x g IN V)
        ==> fspace
            {h | ?g. g IN V /\ !z. z IN upper_halfplane ==> h z = x0 g z -
          lam * g z} /\
            {h | ?g. g IN V /\ !z. z IN upper_halfplane
             ==> h z = x0 g z - lam * g z}
            SUBSET V /\
            (!x h. x IN R /\
                   h IN {h | ?g. g IN V /\
                                 !z. z IN upper_halfplane
                                     ==> h z = x0 g z - lam * g z}
                   ==> x h IN
                       {h | ?g. g IN V /\
                                !z. z IN upper_halfplane
                                    ==> h z = x0 g z - lam * g z})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!g:complex->complex. g IN V ==> g IN S` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN V
        ==> (\z. (x0:(complex->complex)->complex->complex) g z -
                 (lam:complex) * g z) IN V`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FSPACE_UHP THEN
    EXISTS_TAC `\z. Cx(&1) * (x0:(complex->complex)->complex->complex) g z +
                    --(lam:complex) * (g:complex->complex) z` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`V:(complex->complex)->bool`;
        `(x0:(complex->complex)->complex->complex) g`; `g:complex->complex`;
        `Cx(&1)`; `--(lam:complex)`] FSPACE_LINEAR) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{h | ?g. g IN V /\
             !z. z IN upper_halfplane
                 ==> h z = (x0:(complex->complex)->complex->complex) g z -
                           (lam:complex) * g z} SUBSET V`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `h:complex->complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FSPACE_UHP THEN
    EXISTS_TAC `\z. (x0:(complex->complex)->complex->complex) g z -
                    (lam:complex) * (g:complex->complex) z` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[fspace; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `\w:complex. Cx(&0)` THEN ASM_SIMP_TAC[FSPACE_0] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`S:(complex->complex)->bool`;
        `R:((complex->complex)->complex->complex)->bool`;
        `x0:(complex->complex)->complex->complex`; `z:complex`]
        opfam_id_zero) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`h1:complex->complex`; `h2:complex->complex`;
                           `a:complex`; `b:complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g1:complex->complex` STRIP_ASSUME_TAC)
       (X_CHOOSE_THEN `g2:complex->complex` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `\w. a * (g1:complex->complex) w +
                      b * (g2:complex->complex) w` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`V:(complex->complex)->bool`; `g1:complex->complex`;
          `g2:complex->complex`; `a:complex`; `b:complex`] FSPACE_LINEAR) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`S:(complex->complex)->bool`;
        `R:((complex->complex)->complex->complex)->bool`;
        `x0:(complex->complex)->complex->complex`; `g1:complex->complex`;
        `g2:complex->complex`; `a:complex`; `b:complex`; `z:complex`]
        OPFAM_ID_LINEAR) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`h1:complex->complex`; `h2:complex->complex`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
      EXISTS_TAC `g:complex->complex` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
                       `h:complex->complex`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(x:(complex->complex)->complex->complex) g` THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x0:(complex->complex)->complex->complex) g IN S`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(x:(complex->complex)->complex->complex)
      (\w. (x0:(complex->complex)->complex->complex) g w -
           lam * (g:complex->complex) w) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPFAM_ID_UHP THEN
    MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`;
      `R:((complex->complex)->complex->complex)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `x:(complex->complex)->complex->complex`;
    `(x0:(complex->complex)->complex->complex) g`; `g:complex->complex`;
    `lam:complex`; `z:complex`] OPFAM_ID_SUB) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `x:(complex->complex)->complex->complex`;
    `x0:(complex->complex)->complex->complex`;
    `g:complex->complex`; `z:complex`] OPFAM_ID_COMMUTE) THEN
  ASM_SIMP_TAC[]);;

let opfam_admissible = new_definition
 `opfam_admissible (R:((complex->complex)->complex->complex)->bool)
                   (chi:((complex->complex)->complex->complex)->complex) V <=>
    !J (x:num->(complex->complex)->complex->complex) c.
        FINITE J /\ (!j. j IN J ==> x j IN R) /\
        (!g z. g IN V /\ z IN upper_halfplane
         ==> vsum J (\j. c j * x j g z) = Cx(&0))
        ==> vsum J (\j. c j * chi(x j)) = Cx(&0)`;;

let VSUM_DOUBLE_EIGENK = prove
 (`!J (h:num->complex).
        FINITE J
        ==> vsum (IMAGE (\j. 2 * j) J UNION IMAGE (\j. 2 * j + 1) J) h =
            vsum J (\j. h(2 * j)) + vsum J (\j. h(2 * j + 1))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_UNION o lhs o snd) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `x = 2 * i' + 1` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `EVEN`) THEN
    REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_IMAGE o lhs o snd) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC);;

let OPFAM_ADMISSIBLE_IMAGE = prove
 (`!S R (chi:((complex->complex)->complex->complex)->complex) x0 lam V.
        fspace S /\ opfam S R (\x. x) /\ x0 IN R /\ V SUBSET S /\
        (!x g. x IN R /\ g IN V ==> x g IN V) /\
        (!x y. x IN R /\ y IN R
               ==> (\f. x (y f)) IN R /\ chi(\f. x (y f)) = chi x * chi y) /\
        opfam_admissible R chi V /\ ~(chi x0 = lam)
        ==> opfam_admissible R chi
              {h | ?g. g IN V /\ !z. z IN upper_halfplane
               ==> h z = x0 g z - lam * g z}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (CONJUNCTS_THEN2 (LABEL_TAC "adm") ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `!g:complex->complex. g IN V ==> g IN S` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[opfam_admissible; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`J:num->bool`;
    `x:num->(complex->complex)->complex->complex`; `c:num->complex`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "rel"))) THEN
  REMOVE_THEN "adm" (MP_TAC o SPECL
   [`IMAGE (\j. 2 * j) J UNION IMAGE (\j. 2 * j + 1) (J:num->bool)`;
    `\n. if EVEN n
         then (\f. (x:num->(complex->complex)->complex->complex) (n DIV 2)
                     ((x0:(complex->complex)->complex->complex) f))
         else x (n DIV 2)`;
    `\n. if EVEN n then (c:num->complex) (n DIV 2)
         else --(lam:complex) * c (n DIV 2)`] o
   REWRITE_RULE[opfam_admissible]) THEN
  ASM_SIMP_TAC[VSUM_DOUBLE_EIGENK; FINITE_UNION; FINITE_IMAGE] THEN
  REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH;
              ARITH_RULE `(2 * j + 1) DIV 2 = j /\ (2 * j) DIV 2 = j`] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IN_UNION; IN_IMAGE] THEN X_GEN_TAC `n:num` THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH;
        ARITH_RULE `(2 * j + 1) DIV 2 = j /\ (2 * j) DIV 2 = j`] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(g:complex->complex) IN S /\
                  (x0:(complex->complex)->complex->complex) g IN S`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "rel" (MP_TAC o SPECL
     [`\w. (x0:(complex->complex)->complex->complex) g w -
           lam * (g:complex->complex) w`; `z:complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `g:complex->complex` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[] `a:complex = b ==> a = Cx(&0) ==> b = Cx(&0)`) THEN
    ASM_SIMP_TAC[GSYM VSUM_ADD] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`;
      `R:((complex->complex)->complex->complex)->bool`;
      `(x:num->(complex->complex)->complex->complex) j`;
      `(x0:(complex->complex)->complex->complex) g`; `g:complex->complex`;
      `lam:complex`; `z:complex`] OPFAM_ID_SUB) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `((chi:((complex->complex)->complex->complex)->complex) x0 - lam) *
    vsum J (\j. (c:num->complex) j *
                chi((x:num->(complex->complex)->complex->complex) j)) =
    Cx(&0)`
  MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:num->(complex->complex)->complex->complex) j IN R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "mul" (fun th -> REWRITE_TAC[CONJUNCT2(MATCH_MP th (CONJ
      (ASSUME `(x:num->(complex->complex)->complex->complex) j IN R`)
      (ASSUME `(x0:(complex->complex)->complex->complex) IN R`)))]) THEN
    CONV_TAC COMPLEX_RING;
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0]]);;

let FSPACE_CHARACTER_EIGENVECTOR_SCALAR = prove
 (`!d S R (chi:((complex->complex)->complex->complex)->complex).
        fspace S /\ fdimle d S /\ opfam S R (\x. x)
        ==> !m V. fspace V /\ V SUBSET S /\
                  (!x g. x IN R /\ g IN V ==> x g IN V) /\
                  fspace_dimbound m V /\
                  (?g. g IN V /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0)))
                      /\
                  (!x g lam. x IN R /\ g IN V /\
                             ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                             (!z. z IN upper_halfplane ==> x g z = lam * g z)
                             ==> lam = chi x)
                  ==> ?g. g IN V /\
                      ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                          !x z. x IN R /\ z IN upper_halfplane
                              ==> x g z = chi x * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`V:(complex->complex)->bool`; `g:complex->complex`]
      FSPACE_DIMBOUND_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `V:(complex->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")))))) THEN
  ASM_CASES_TAC
   `!x g z. x IN R /\ g IN V /\ z IN upper_halfplane
            ==> (x:(complex->complex)->complex->complex) g z =
                (chi:((complex->complex)->complex->complex)->complex) x *
                g z` THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x0:(complex->complex)->complex->complex`
    (X_CHOOSE_THEN `g1:complex->complex`
      (X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC)) o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`d:num`; `S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `\x:(complex->complex)->complex->complex. x`;
    `x0:(complex->complex)->complex->complex`;
    `V:(complex->complex)->bool`] OP_EIGENVECTOR_EXISTS)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:complex->complex`
    (X_CHOOSE_THEN `lam0:complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `lam0 = (chi:((complex->complex)->complex->complex)->complex) x0`
  SUBST_ALL_TAC THENL
   [USE_THEN "ev" MATCH_MP_TAC THEN EXISTS_TAC `g0:complex->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `K = {g | g IN V /\
             !z. z IN upper_halfplane
                 ==> (x0:(complex->complex)->complex->complex) g z =
                     (chi:((complex->complex)->complex->complex)->complex) x0 *
                     g z}` THEN
  SUBGOAL_THEN `fspace K` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN MATCH_MP_TAC(BETA_RULE(ISPECL
     [`S:(complex->complex)->bool`;
      `R:((complex->complex)->complex->complex)->bool`;
      `\x:(complex->complex)->complex->complex. x`] EIGENSPACE_FSPACE)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `K SUBSET (V:(complex->complex)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `K:(complex->complex)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET_TRANS];
      MAP_EVERY X_GEN_TAC [`x:(complex->complex)->complex->complex`;
                           `g:complex->complex`] THEN
      EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`S:(complex->complex)->bool`;
        `R:((complex->complex)->complex->complex)->bool`;
        `\x:(complex->complex)->complex->complex. x`]
          EIGENSPACE_INVARIANT)) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET];
      MATCH_MP_TAC FSPACE_DIMBOUND_PROPER THEN
      MAP_EVERY EXISTS_TAC [`V:(complex->complex)->bool`;
                            `g1:complex->complex`] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "K" THEN
      REWRITE_TAC[IN_ELIM_THM; NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(MP_TAC o SPEC `z1:complex` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC `g0:complex->complex` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "K" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      REPEAT STRIP_TAC THEN USE_THEN "ev" MATCH_MP_TAC THEN
      EXISTS_TAC `g:complex->complex` THEN ASM_SMT_TAC[SUBSET]];
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[SUBSET]]);;

let FSPACE_CHARACTER_EIGENVECTOR_BOUND = prove
 (`!d S R (chi:((complex->complex)->complex->complex)->complex).
        fspace S /\ fdimle d S /\ opfam S R (\x. x) /\
        (!x y. x IN R /\ y IN R
               ==> (\f. x (y f)) IN R /\ chi(\f. x (y f)) = chi x * chi y) /\
        (?e. e IN R /\ chi e = Cx(&1) /\
             !f z. f IN S /\ z IN upper_halfplane ==> e f z = f z)
        ==> !m V. fspace V /\ V SUBSET S /\
                  (!x g. x IN R /\ g IN V ==> x g IN V) /\
                  fspace_dimbound m V /\ opfam_admissible R chi V
                  ==> ?g. g IN V /\
                      ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                          !x z. x IN R /\ z IN upper_halfplane
                              ==> x g z = chi x * g z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (X_CHOOSE_THEN `e:(complex->complex)->complex->complex`
      STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!V. V SUBSET S /\ opfam_admissible R chi V
        ==> ?g. g IN V /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0))`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `V:(complex->complex)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    UNDISCH_TAC `opfam_admissible R chi V` THEN
    REWRITE_TAC[opfam_admissible] THEN
    DISCH_THEN(MP_TAC o REWRITE_RULE[FINITE_SING; VSUM_SING; IN_SING;
                                     FORALL_UNWIND_THM2; COMPLEX_MUL_LID] o
      SPECL [`{0}`; `\j:num. (e:(complex->complex)->complex->complex)`;
             `\j:num. Cx(&1)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(g:complex->complex) z` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
        ASM_MESON_TAC[]];
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "nz" (fun th -> MP_TAC(MATCH_MP th (CONJ
      (ASSUME `(V:(complex->complex)->bool) SUBSET S`)
      (ASSUME `opfam_admissible R
                 (chi:((complex->complex)->complex->complex)->complex)
                 (V:(complex->complex)->bool)`)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`V:(complex->complex)->bool`; `g:complex->complex`]
      FSPACE_DIMBOUND_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `V:(complex->complex)->bool` THEN
  STRIP_TAC THEN
  ASM_CASES_TAC
   `?x g lam. x IN R /\ g IN V /\
       ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
              (!z. z IN upper_halfplane
                   ==> (x:(complex->complex)->complex->complex) g z =
                       lam * g z) /\
              ~(lam = (chi:((complex->complex)->complex->complex)->complex) x)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:(complex->complex)->complex->complex`
      (X_CHOOSE_THEN `g0:complex->complex`
        (X_CHOOSE_THEN `lam:complex` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL
     [`S:(complex->complex)->bool`;
      `R:((complex->complex)->complex->complex)->bool`;
      `x0:(complex->complex)->complex->complex`; `lam:complex`;
      `V:(complex->complex)->bool`] FSPACE_OP_IMAGE_EIGENK) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC
     `{h | ?g. g IN V /\
               !z. z IN upper_halfplane
                   ==> h z = (x0:(complex->complex)->complex->complex) g z -
                             lam * g z}`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET_TRANS];
        MATCH_MP_TAC FSPACE_DIMBOUND_IMAGE THEN
        MAP_EVERY EXISTS_TAC [`S:(complex->complex)->bool`;
          `R:((complex->complex)->complex->complex)->bool`;
          `g0:complex->complex`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC OPFAM_ADMISSIBLE_IMAGE THEN
        EXISTS_TAC `S:(complex->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]];
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `chi:((complex->complex)->complex->complex)->complex`]
    FSPACE_CHARACTER_EIGENVECTOR_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`SUC m`; `V:(complex->complex)->bool`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]]);;

let FSPACE_CHARACTER_EIGENVECTOR =
  let opfam_id_in = prove
   (`!S R (x:(complex->complex)->complex->complex) f.
          opfam S R (\x. x) /\ x IN R /\ f IN S ==> x f IN S`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`S:(complex->complex)->bool`;
      `R:((complex->complex)->complex->complex)->bool`;
      `\x:(complex->complex)->complex->complex. x`;
      `x:(complex->complex)->complex->complex`; `f:complex->complex`]
      OPFAM_IN)) THEN ASM_REWRITE_TAC[]) in
  prove
 (`!d S R (chi:((complex->complex)->complex->complex)->complex).
        fspace S /\ fdimle d S /\ opfam S R (\x. x) /\
        (!x y. x IN R /\ y IN R
               ==> (\f. x (y f)) IN R /\ chi(\f. x (y f)) = chi x * chi y) /\
        (?e. e IN R /\ chi e = Cx(&1) /\
             !f z. f IN S /\ z IN upper_halfplane ==> e f z = f z) /\
        opfam_admissible R chi S
        ==> ?g. g IN S /\ ~(!z. z IN upper_halfplane ==> g z = Cx(&0)) /\
                !x z. x IN R /\ z IN upper_halfplane ==> x g z = chi x * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`d:num`; `S:(complex->complex)->bool`;
    `R:((complex->complex)->complex->complex)->bool`;
    `chi:((complex->complex)->complex->complex)->complex`]
    FSPACE_CHARACTER_EIGENVECTOR_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`d:num`; `S:(complex->complex)->bool`]) THEN
  ASM_SIMP_TAC[SUBSET_REFL; FSPACE_DIMBOUND_FDIMLE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[opfam_id_in]);;

the_interface := mf_fspacechar_saved_interface;;
