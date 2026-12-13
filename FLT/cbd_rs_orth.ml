(* ========================================================================= *)
(* A proper subspace of a finite dimensional inner product space of complex  *)
(* functions has a nonzero orthogonal vector (Langlands-Tunnell).            *)
(*                                                                           *)
(* The spaces are those of FLT/cfunspectral.ml: a set s of functions         *)
(* A -> complex with a form ip (ips_space s ip), ips_finite_dimensional,     *)
(* ips_span, ips_orthogonal s ip v = the x in s with ip y x = 0 for all y in *)
(* v; ips_orthonormal is of FLT/cbd_hs_defs.ml.                              *)
(*                                                                           *)
(*   IPS_FINITE_DIMENSIONAL_PROPER_SUBSPACE_ORTHOGONAL  if s is finite       *)
(*        dimensional and v is a subspace of s other than s, some nonzero x  *)
(*        lies in ips_orthogonal s ip v.                                     *)
(*   IPS_FINITE_DIMENSIONAL_SUBSPACE_ORTHONORMAL_BASIS  a subspace v of a    *)
(*        finite dimensional s is the span of a finite orthonormal subset of *)
(*        v; IPS_FINITE_DIMENSIONAL_SUBSPACE: hence v is finite dimensional. *)
(*   IPS_RESIDUAL_ZERO_IN_SPAN  if y is the sum of the ip e y * e over the   *)
(*        finite set b, then y is in the span of b.                          *)
(*                                                                           *)
(* Route. The orthonormal subsets of v are orthonormal subsets of s, so they *)
(* are finite with at most as many elements as a finite spanning set of s    *)
(* (IPS_ORTHONORMAL_CARD_LE of FLT/cbd_hs_findim.ml). One of the             *)
(* largest size, b, spans v: for y in v the residual y - sum (ip e y * e)    *)
(* is orthogonal to b (IPS_ORTHONORMAL_RESIDUAL), and if it were not zero    *)
(* its normalization could be added to b (IPS_ORTHONORMAL_INSERT). For y in  *)
(* s outside v the residual with respect to b is not zero, lies in s and is  *)
(* orthogonal to b, hence to the span v of b (IPS_SEMI_ORTHOGONAL_SPAN of    *)
(* FLT/cbd_hs_inner.ml).                                                     *)
(*                                                                           *)
(* The four theorems are general. No new definitions. The one needs line is  *)
(* FLT/cbd_hs_findim.ml (its                                                 *)
(* closure has FLT/cfunspectral.ml, cbd_hs_defs.ml, cbd_hs_inner.ml and      *)
(* cfuncompactop.ml). The file pins the numeral priorities after it and      *)
(* restores the interface at its end; type_invention_error is switched off   *)
(* before the needs line, is on for the text below, and is put back at the   *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 4 theorems of this file are kept.    *)

let cbd_rs_orth_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_hs_findim.ml";;
type_invention_error := true;;

let cbd_rs_orth_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A vector with zero residual is in the span.                               *)
(* ------------------------------------------------------------------------- *)

let IPS_RESIDUAL_ZERO_IN_SPAN = prove
 (`!(b:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (y:A->complex).
        FINITE b /\
        (\a. y a - vsum b (\e. ip e y * e a)) = (\a. Cx(&0))
        ==> y IN ips_span b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `y = (\a:A. vsum b
            (\e:A->complex.
                (ip:(A->complex)->(A->complex)->complex) e y * e a))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM]) THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_0];
    MATCH_MP_TAC IPS_SPAN_VSUM THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Subspaces of a finite dimensional space.                                  *)
(* ------------------------------------------------------------------------- *)

let IPS_FINITE_DIMENSIONAL_SUBSPACE_ORTHONORMAL_BASIS = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
        ips_space s ip /\ ips_finite_dimensional s /\ v SUBSET s /\
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v)
        ==> ?b. FINITE b /\ b SUBSET v /\ ips_orthonormal ip b /\
                ips_span b = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ips_space (v:(A->complex)->bool)
              (ip:(A->complex)->(A->complex)->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IPS_SPACE_SUBSPACE THEN
    EXISTS_TAC `s:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ips_semi_space (s:(A->complex)->bool)
                   (ip:(A->complex)->(A->complex)->complex) /\
    ips_semi_space (v:(A->complex)->bool) ip`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[IPS_SPACE_IMP_SEMI_SPACE]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b0:(A->complex)->bool` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [ips_finite_dimensional]) THEN
  SUBGOAL_THEN
   `!b:(A->complex)->bool.
        b SUBSET v /\
        ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b
        ==> FINITE b /\ CARD b <= CARD(b0:(A->complex)->bool)`
  (LABEL_TAC "bound") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC IPS_ORTHONORMAL_CARD_LE THEN
    MAP_EVERY EXISTS_TAC
     [`s:(A->complex)->bool`;
      `ip:(A->complex)->(A->complex)->complex`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `v:(A->complex)->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC
   `\n. ?b:(A->complex)->bool.
          b SUBSET v /\
          ips_orthonormal (ip:(A->complex)->(A->complex)->complex) b /\
          CARD b = n` num_MAX) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`0`; `{}:(A->complex)->bool`] THEN
      REWRITE_TAC[EMPTY_SUBSET; CARD_CLAUSES; ips_orthonormal;
                  NOT_IN_EMPTY];
      EXISTS_TAC `CARD(b0:(A->complex)->bool)` THEN X_GEN_TAC `n:num` THEN
      DISCH_THEN(X_CHOOSE_THEN `b:(A->complex)->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b:(A->complex)->bool` STRIP_ASSUME_TAC)
   (LABEL_TAC "max"))) THEN
  REMOVE_THEN "bound" (MP_TAC o SPEC `b:(A->complex)->bool`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `b:(A->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC IPS_SPAN_SUBSET_SUBSPACE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `y:A->complex`] IPS_ORTHONORMAL_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = \a:A. (y:A->complex) a -
              vsum b (\e. (ip:(A->complex)->(A->complex)->complex) e y *
                          e a)` THEN
  STRIP_TAC THEN ASM_CASES_TAC `x = (\a:A. Cx(&0))` THENL
   [MATCH_MP_TAC IPS_RESIDUAL_ZERO_IN_SPAN THEN
    EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`v:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `x:A->complex`] IPS_ORTHONORMAL_INSERT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x1 = \a:A. Cx(inv(ips_norm
                  (ip:(A->complex)->(A->complex)->complex) x)) *
               (x:A->complex) a` THEN
  STRIP_TAC THEN REMOVE_THEN "max" (MP_TAC o SPEC `SUC m`) THEN
  REWRITE_TAC[ARITH_RULE `~(SUC m <= m)`] THEN
  MATCH_MP_TAC(TAUT `p ==> (~p ==> q)`) THEN
  EXISTS_TAC `(x1:A->complex) INSERT b` THEN
  ASM_SIMP_TAC[CARD_CLAUSES; INSERT_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A proper subspace has a nonzero orthogonal vector.                        *)
(* ------------------------------------------------------------------------- *)

let IPS_FINITE_DIMENSIONAL_PROPER_SUBSPACE_ORTHOGONAL = prove
 (`!(s:(A->complex)->bool) (ip:(A->complex)->(A->complex)->complex)
    (v:(A->complex)->bool).
        ips_space s ip /\ ips_finite_dimensional s /\ v SUBSET s /\
        (\a. Cx(&0)) IN v /\
        (!x y. x IN v /\ y IN v ==> (\a. x a + y a) IN v) /\
        (!c x. x IN v ==> (\a. c * x a) IN v) /\
        ~(v = s)
        ==> ?x. x IN ips_orthogonal s ip v /\ ~(x = (\a. Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `v:(A->complex)->bool`]
   IPS_FINITE_DIMENSIONAL_SUBSPACE_ORTHONORMAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(A->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ips_semi_space (s:(A->complex)->bool)
                   (ip:(A->complex)->(A->complex)->complex)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IPS_SPACE_IMP_SEMI_SPACE]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:(A->complex)->bool) SUBSET s` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `v:(A->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?y:A->complex. y IN s /\ ~(y IN v)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(v:(A->complex)->bool = s)` THEN
    UNDISCH_TAC `(v:(A->complex)->bool) SUBSET s` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
    `b:(A->complex)->bool`; `y:A->complex`] IPS_ORTHONORMAL_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `x = \a:A. (y:A->complex) a -
              vsum b (\e. (ip:(A->complex)->(A->complex)->complex) e y *
                          e a)` THEN
  STRIP_TAC THEN EXISTS_TAC `x:A->complex` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`s:(A->complex)->bool`; `ip:(A->complex)->(A->complex)->complex`;
      `b:(A->complex)->bool`] IPS_SEMI_ORTHOGONAL_SPAN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ips_orthogonal; IN_ELIM_THM];
    DISCH_TAC THEN UNDISCH_TAC `~((y:A->complex) IN v)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:A->complex) IN ips_span b` MP_TAC THENL
     [MATCH_MP_TAC IPS_RESIDUAL_ZERO_IN_SPAN THEN
      EXISTS_TAC `ip:(A->complex)->(A->complex)->complex` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

the_interface := cbd_rs_orth_saved_interface;;
type_invention_error := cbd_rs_orth_saved_tie;;
