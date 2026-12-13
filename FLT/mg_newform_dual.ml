(* ========================================================================= *)
(* The newform side of G5: the dilates of newforms span S_2(Gamma0(M)), and  *)
(* multiplicity one in the dual of S_2(Gamma0(M)) (G5 is the statement       *)
(* MG_G5_ORDQ_SELF of FLT/mg_g5_ordq.ml).                                    *)
(*                                                                           *)
(* Two theorems in the notions of the FLT/mf_*.ml files: newform,            *)
(* normnew (mf_newforms.ml; GAMMA0_IS_NEWFORM_IFF_NORMNEW of                 *)
(* mf_newformnotions.ml is the bridge to gamma0_is_newform), petersson0      *)
(* (mf_petlevel.ml; linear in its first argument), dilates written h(Cx(&d)  *)
(* * z).                                                                     *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   FINDEP_IMAGE_INJ        an injectively indexed family whose image is    *)
(*                           independent is independent as a family (the     *)
(*                           converse of IINDEP_IMAGE of mf_albasis.ml).     *)
(*   NEWFORM_DILATES_BASIS   weight k >= 1, level M: a finite set bs of      *)
(*                           triples (rl,d,gn), gn a normalized newform of   *)
(*                           level rl and d * rl dividing M, such that the   *)
(*                           gn(d z) are a basis of S_k(Gamma0(M)). It is    *)
(*                           AL_BASIS of mf_albasis.ml (with ALMO_ALL of     *)
(*                           mf_almo.ml) indexed by triples: the family      *)
(*                           alfam M nb is the injective image of a set of   *)
(*                           triples (SUBSET_IMAGE_INJ).                     *)
(* The theorems:                                                             *)
(*   CUSP_FORM_GAMMA0_SPAN_NEWFORM_DILATES   the first theorem:              *)
(*                           the spanning clause of the basis at k = 2.      *)
(*   NORMNEW_DUAL_EIGENVECTOR   for a functional fl as in the second theorem *)
(*                           and a common eigenvector b of the T_l, l prime  *)
(*                           outside M: fl b <gn,gn> = <b,gn> fl gn. Either  *)
(*                           b has the eigenvalues a_l(gn) at all l outside  *)
(*                           M and ps, and then b is a multiple of gn        *)
(*                           (NORMNEW_PRIME_EIGENSPACE_EQ of                 *)
(*                           mf_heckealgebra.ml: strong multiplicity one),   *)
(*                           or it differs at one such l, and then fl b = 0  *)
(*                           and <b,gn> = 0 (EIGEN_ORTHOGONAL).              *)
(*   NORMNEW_DUAL_EIGENSPACE   the second theorem: a functional fl           *)
(*                           on S_2(Gamma0(M)) with fl o T_l = a_l(gn) fl at *)
(*                           the primes l outside M and a finite set ps is   *)
(*                           c <. ,gn>: expand in the eigenbasis of          *)
(*                           HECKE_EIGENBASIS_GAMMA0 and sum the identity    *)
(*                           above (FDIMLE_CRD_VSUM, IPROD_VSUM_SET_LEFT).   *)
(*   NORMNEW_DUAL_EIGENSPACE_PETERSSON   the functional <. ,gn> is such a    *)
(*                           functional (for every n prime to M) and is not  *)
(*                           0 at gn: with the second theorem, the common    *)
(*                           eigenspace of the dual maps has dimension       *)
(*                           exactly one.                                    *)
(*   NORMNEW_DUAL_EIGENSPACE_EQ   the second theorem and its converse as one *)
(*                           equivalence, in the manner of                   *)
(*                           NORMNEW_PRIME_EIGENSPACE_EQ: a linear           *)
(*                           functional has the eigenvalues of gn exactly    *)
(*                           when it is a multiple of <. ,gn>.               *)
(* Both are read off the Atkin-Lehner theory that the tree has already       *)
(* (mf_albasis.ml, mf_almo.ml, mf_heckealgebra.ml), without an induction of  *)
(* their own.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

needs "FLT/mf_heckealgebra.ml";;

let mg_newform_dual_saved_interface = !the_interface;;
let mg_newform_dual_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The second theorem. First on one common eigenvector b of the T_l, l prime *)
(* outside M: for a functional fl as in the theorem, fl b <gn,gn> = <b,gn>   *)
(* fl gn (both sides are a(1) of b times fl gn <gn,gn>, or both are 0).      *)
(* ------------------------------------------------------------------------- *)

let NORMNEW_DUAL_EIGENVECTOR = prove
 (`!M (gn:complex->complex) (ps:num->bool)
    (fl:(complex->complex)->complex) (b:complex->complex).
        ~(M = 0) /\ normnew M 2 gn /\ FINITE ps /\
        (!c f1. cusp_form 2 (congruence_subgroup_0 M) f1
                ==> fl (\z. c * f1 z) = c * fl f1) /\
        (!f1 f2. cusp_form 2 (congruence_subgroup_0 M) f1 /\
         cusp_form 2 (congruence_subgroup_0 M) f2 /\
                 (!z. z IN upper_halfplane ==> f1 z = f2 z)
                 ==> fl f1 = fl f2) /\
        (!l f1. prime l /\ ~(l divides M) /\ ~(l IN ps) /\
                cusp_form 2 (congruence_subgroup_0 M) f1
                ==> fl (hecke l 2 f1) = qcoefficient (&1) gn l * fl f1) /\
        cusp_form 2 (congruence_subgroup_0 M) b /\
        (!l. prime l /\ ~(l divides M)
             ==> ?e. !z. z IN upper_halfplane ==> hecke l 2 b z = e * b z)
        ==> fl b * petersson0 M 2 gn gn = petersson0 M 2 b gn * fl gn`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul")
    (CONJUNCTS_THEN2 (LABEL_TAC "ext") (CONJUNCTS_THEN2 (LABEL_TAC "eig")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "be")))))))) THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M) gn` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMNEW_CUSP_FORM THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `!l z. prime l /\ ~(l divides M) /\ ~(l IN ps) /\ z IN upper_halfplane
          ==> hecke l 2 b z = qcoefficient (&1) gn l * (b:complex->complex) z`
  THENL
   [MP_TAC(SPECL [`M:num`; `ps:num->bool`; `gn:complex->complex`;
                  `b:complex->complex`] NORMNEW_PRIME_EIGENSPACE_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
    SUBGOAL_THEN `(fl:(complex->complex)->complex) b = a * fl gn`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(fl:(complex->complex)->complex) (\z. a * gn z)` THEN
      CONJ_TAC THENL
       [USE_THEN "ext" MATCH_MP_TAC THEN ASM_SIMP_TAC[CUSP_FORM_CMUL];
        USE_THEN "mul" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `petersson0 M 2 b gn = a * petersson0 M 2 gn gn`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `petersson0 M 2 (\z. a * (gn:complex->complex) z) gn` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL
               [`{f | cusp_form 2 (congruence_subgroup_0 M) f}`; `petersson0 M
                2`;
                       `a:complex`; `gn:complex->complex`;
                       `gn:complex->complex`] IPROD_CMUL_LEFT) THEN
        ASM_SIMP_TAC[FSPACE_CUSP_GAMMA0; IPROD_PETERSSON0; IN_ELIM_THM]];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `w:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(l,M)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
      ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
    ALL_TAC] THEN
  USE_THEN "be" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:complex`) THEN
  SUBGOAL_THEN `~(e = qcoefficient (&1) gn l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(hecke l 2 b w = qcoefficient (&1) gn l * (b:complex->complex) w)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fl:(complex->complex)->complex) b = Cx(&0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(COMPLEX_FIELD
     `!x e q. ~(e = q) /\ q * x = e * x ==> x = Cx(&0)`) THEN
    MAP_EVERY EXISTS_TAC [`e:complex`; `qcoefficient (&1) gn l`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(fl:(complex->complex)->complex) (hecke l 2 b)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "eig" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `(fl:(complex->complex)->complex) (\z. e * b z)` THEN
    CONJ_TAC THENL
     [USE_THEN "ext" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[CUSP_FORM_CMUL; HECKE_CUSP_FORM_GAMMA0];
      USE_THEN "mul" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
     ==> hecke l 2 gn z = qcoefficient (&1) gn l * gn z) /\
    real(qcoefficient (&1) gn l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`M:num`; `2`; `gn:complex->complex`] NORMNEW_HECKE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NORMNEW_REAL THEN
      MAP_EVERY EXISTS_TAC [`M:num`; `2`] THEN ASM_REWRITE_TAC[ARITH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `petersson0 M 2 b gn = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`M:num`; `2`; `l:num`; `b:complex->complex`;
                  `gn:complex->complex`; `e:complex`; `qcoefficient (&1) gn l`]
      EIGEN_ORTHOGONAL) THEN
    ASM_REWRITE_TAC[ARITH];
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The second theorem: a functional on S_2(Gamma0(M)) with the eigenvalues   *)
(* of the normalized newform gn under the T_l, l prime outside M and a       *)
(* finite set ps, is a multiple of the Petersson product with gn.            *)
(* ------------------------------------------------------------------------- *)

let NORMNEW_DUAL_EIGENSPACE = prove
 (`!(M:num) (gn:complex->complex) (ps:num->bool)
   (fl:(complex->complex)->complex).
    ~(M = 0) /\ newform M 2 gn /\ qcoefficient (&1) gn 1 = Cx(&1) /\
        FINITE ps /\
    (!f1 f2. cusp_form 2 (congruence_subgroup_0 M) f1 /\
     cusp_form 2 (congruence_subgroup_0 M) f2
             ==> fl (\z. f1 z + f2 z) = fl f1 + fl f2) /\
    (!c f1. cusp_form 2 (congruence_subgroup_0 M) f1
            ==> fl (\z. c * f1 z) = c * fl f1) /\
    (!f1 f2. cusp_form 2 (congruence_subgroup_0 M) f1 /\
     cusp_form 2 (congruence_subgroup_0 M) f2 /\
             (!z. z IN upper_halfplane ==> f1 z = f2 z)
             ==> fl f1 = fl f2) /\
    (!l f1. prime l /\ ~(l divides M) /\ ~(l IN ps) /\
            cusp_form 2 (congruence_subgroup_0 M) f1
            ==> fl (hecke l 2 f1) = qcoefficient (&1) gn l * fl f1)
    ==> ?c. !f1. cusp_form 2 (congruence_subgroup_0 M) f1
                 ==> fl f1 = c * petersson0 M 2 f1 gn`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "add") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
     (CONJUNCTS_THEN2 (LABEL_TAC "ext") (LABEL_TAC "eig")))))))) THEN
  SUBGOAL_THEN `normnew M 2 gn` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[normnew]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 M) gn` ASSUME_TAC THENL
   [MATCH_MP_TAC NORMNEW_CUSP_FORM THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(petersson0 M 2 gn gn = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `newform M 2 gn` THEN
    REWRITE_TAC[newform] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `2`; `gn:complex->complex`]
      PETERSSON0_SELF_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1 f2 a b.
        cusp_form 2 (congruence_subgroup_0 M) f1 /\
            cusp_form 2 (congruence_subgroup_0 M) f2
        ==> (fl:(complex->complex)->complex) (\z. a * f1 z + b * f2 z) =
            a * fl f1 + b * fl f2`
  (LABEL_TAC "lin") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(fl:(complex->complex)->complex) (\z. a * f1 z) +
      fl (\z. b * f2 z)` THEN
    CONJ_TAC THENL
     [USE_THEN "add" (MP_TAC o SPECL
       [`\z. a * (f1:complex->complex) z`;
        `\z. b * (f2:complex->complex) z`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[CUSP_FORM_CMUL]; REWRITE_TAC[]];
      BINOP_TAC THEN USE_THEN "mul" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:num`; `2`] HECKE_EIGENBASIS_GAMMA0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bz:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "beig")
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "span") (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `!b. b IN bz
        ==> cusp_form 2 (congruence_subgroup_0 M) b /\
            (fl:(complex->complex)->complex) b * petersson0 M 2 gn gn =
            petersson0 M 2 b gn * fl gn`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "beig" (MP_TAC o SPEC `b:complex->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bn" o CONJUNCT2)) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `!l. prime l /\ ~(l divides M)
          ==> ?e. !z. z IN upper_halfplane
                      ==> hecke l 2 b z = e * (b:complex->complex) z`
    ASSUME_TAC THENL
     [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      USE_THEN "bn" (MP_TAC o SPEC `l:num`) THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN
          ASM_REWRITE_TAC[PRIME_0];
          ASM_SIMP_TAC[PRIME_COPRIME_EQ]];
        MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC NORMNEW_DUAL_EIGENVECTOR THEN
    EXISTS_TAC `ps:num->bool` THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `(fl:(complex->complex)->complex) gn / petersson0 M 2 gn gn` THEN
  X_GEN_TAC `f1:complex->complex` THEN DISCH_TAC THEN
  USE_THEN "span" (MP_TAC o SPEC `f1:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `ct:(complex->complex)->complex`) THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 M)
       (\z. vsum bz (\b. ct b * (b:complex->complex) z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{f | cusp_form 2 (congruence_subgroup_0 M) f}`;
                   `bz:(complex->complex)->bool`;
                   `ct:(complex->complex)->complex`] FSPACE_VSUM_SET) THEN
    REWRITE_TAC[FSPACE_CUSP_GAMMA0; SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fl:(complex->complex)->complex) f1 = vsum bz (\b. ct b * fl b)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(fl:(complex->complex)->complex)
        (\z. vsum bz (\b. ct b * b z))` THEN
    CONJ_TAC THENL
     [USE_THEN "ext" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`{f | cusp_form 2 (congruence_subgroup_0 M) f}`;
                   `\(f:complex->complex) (n:num).
                       (fl:(complex->complex)->complex) f`;
                   `\b:complex->complex. b`;
                   `ct:(complex->complex)->complex`;
                   `bz:(complex->complex)->bool`] FDIMLE_CRD_VSUM) THEN
    REWRITE_TAC[FSPACE_CUSP_GAMMA0; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o C AP_THM `0`) THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `petersson0 M 2 f1 gn = vsum bz (\b. ct b * petersson0 M 2 b gn)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `petersson0 M 2
        (\z. vsum bz (\b. ct b * (b:complex->complex) z)) gn` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PETERSSON0_EQ THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
             [`{f | cusp_form 2 (congruence_subgroup_0 M) f}`; `petersson0 M
              2`;
                     `bz:(complex->complex)->bool`;
                     `ct:(complex->complex)->complex`;
                     `gn:complex->complex`] IPROD_VSUM_SET_LEFT) THEN
      REWRITE_TAC[FSPACE_CUSP_GAMMA0; SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[IPROD_PETERSSON0]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "key" (MP_TAC o SPEC `b:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `~(petersson0 M 2 gn gn = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The two together, in the manner of NORMNEW_PRIME_EIGENSPACE_EQ: a linear  *)
(* functional on S_2(Gamma0(M)) lies in the common eigenspace of the dual    *)
(* maps exactly when it is a multiple of the Petersson product with gn.      *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_newform_dual_saved_interface;;
type_invention_error := mg_newform_dual_saved_tie;;
