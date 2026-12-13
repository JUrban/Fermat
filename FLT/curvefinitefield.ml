(* ========================================================================= *)
(* Three theorems over finite fields, with no new constant. Over a finite k, *)
(* with A_m the number of effective divisors of degree m and N_e that of     *)
(* places of degree e, n A_n = sum over r = 1..n of (sum over e dividing r   *)
(* of e N_e) A_(n-r), the logarithmic derivative of the zeta function. For   *)
(* k'/k algebraic and l' = l[k'] with constants k for l there is a           *)
(* k'-algebra endomorphism of l' acting as x |-> x^q on l, q = #k;           *)
(* conversely, if l' = k'(l) with k' algebraically closed has such an        *)
(* endomorphism, then the constants of l are k.                              *)
(*                                                                           *)
(* Counting: the double count n A_n = sum over d of the sum over v of d(v)   *)
(* deg v is done once over abstract index sets                               *)
(* (EFFECTIVE_COUNT_RECURSION_ABSTRACT); the effective divisors of each      *)
(* degree are finitely many (CURVE_EFFECTIVE_DIVISORS_FINITE, from the       *)
(* finitely many places of bounded degree), and d |-> d - m v counts those   *)
(* with d(v) >= m (CURVE_EFFECTIVE_DIVISORS_SHIFT_CARD). Frobenius: k is     *)
(* perfect, so the linear disjointness holds for finite sets                 *)
(* (CURVE_BASE_CHANGE_INDEPENDENT_FINITE_CONSTANTS); x |-> x^q is a ring     *)
(* endomorphism of l fixing h(k) (RING_ENDOMORPHISM_POW_CARD) that preserves *)
(* k-independence, so relations twist both ways                              *)
(* (CURVE_BASE_CHANGE_TWIST_RELATION_IFF) and the twist construction gives   *)
(* the endomorphism. Constants: an element of L(0) algebraic over k is fixed *)
(* by the q-power, so it lies in h(k) (FINITE_SUBFIELD_EXPLICIT); a          *)
(* transcendental one would have a pole at a place of l', which restricts to *)
(* a place of l (CURVE_PLACE_RESTRICT_NE).                                   *)
(*                                                                           *)
(* Constants k for l is curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier  *)
(* k); a k'-algebra endomorphism is a ring homomorphism fr of l' with fr(h'  *)
(* c) = h' c. Some hypotheses are kept where the proofs do not need them:    *)
(* the count uses neither the finite generation of l nor the Kahler conjunct *)
(* of curve_over; the Frobenius existence does not use the finite generation *)
(* of l; the constants theorem does not use that fr is a ring homomorphism.  *)
(* ========================================================================= *)

needs "FLT/curveconstaut.ml";;

(* ------------------------------------------------------------------------- *)
(* Double counting over an abstract index                                    *)
(* ------------------------------------------------------------------------- *)

(* for c <= N, c is the number of m in 1..N with m <= c *)
let NSUM_NUMSEG_INDICATOR = prove
 (`!c N. c <= N ==> nsum (1..N) (\m. if m <= c then 1 else 0) = c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
  SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT; FINITE_NUMSEG] THEN
  SUBGOAL_THEN `{m | m IN 1..N /\ m <= c} = 1..c` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN UNDISCH_TAC `c <= N:num` THEN ARITH_TAC;
    REWRITE_TAC[CARD_NUMSEG_1]]);;

(* a sum over the multiples of e in 1..n *)
let NSUM_NUMSEG_MULTIPLES = prove
 (`!e n f.
        ~(e = 0)
        ==> nsum (1..n) (\r. if e divides r then f r else 0) =
            nsum (1..n DIV e) (\m. f (m * e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{r | r IN 1..n /\ e divides r} = IMAGE (\m. m * e) (1..n DIV e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `r:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `?x:num. r = e * x` (X_CHOOSE_TAC `x:num`) THENL
       [EXISTS_TAC `r DIV e` THEN UNDISCH_TAC `e divides (r:num)` THEN
        REWRITE_TAC[DIVIDES_DIV_MULT] THEN MESON_TAC[MULT_SYM];
        ALL_TAC] THEN
      EXISTS_TAC `x:num` THEN ASM_SIMP_TAC[LE_RDIV_EQ] THEN
      REWRITE_TAC[MULT_SYM] THEN
      UNDISCH_TAC `1 <= (r:num)` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `x:num = 0` THEN ASM_REWRITE_TAC[MULT_CLAUSES] THEN
      ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `x <= n DIV e` THEN ASM_SIMP_TAC[LE_RDIV_EQ] THEN
      DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ARITH_RULE `1 <= (a:num) <=> ~(a = 0)`; MULT_EQ_0] THEN
        ASM_ARITH_TAC;
        ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_REWRITE_TAC[];
        CONV_TAC NUMBER_RULE]];
    W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[EQ_MULT_RCANCEL];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]]);;

(* The recursion for a family ee of finite sets with nonnegative             *)
(* coefficients cf on finitely many indices of nonzero weights dg, from the  *)
(* weight sums, the shift counts and the counts np of each weight            *)
let EFFECTIVE_COUNT_RECURSION_ABSTRACT = prove
 (`!(ee:num->X->bool) (pl:Y->bool) (dg:Y->num) (cf:X->Y->int)
    (np:num->num) n.
        FINITE pl /\ (!v. v IN pl ==> ~(dg v = 0)) /\ FINITE (ee n) /\
        (!d v. d IN ee n ==> &0 <= cf d v) /\
        (!d. d IN ee n ==> isum pl (\v. cf d v * &(dg v)) = &n) /\
        (!m v. v IN pl /\ 1 <= m /\ m * dg v <= n
               ==> CARD {d | d IN ee n /\ &m <= cf d v} =
                   CARD (ee (n - m * dg v))) /\
        (!e. ~(e = 0) /\ e <= n ==> np e = CARD {v | v IN pl /\ dg v = e})
        ==> n * CARD (ee n) =
            nsum (1..n)
             (\r. nsum {e | e divides r} (\e. e * np e) *
                  CARD (ee (n - r)))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sum")
   (CONJUNCTS_THEN2 (LABEL_TAC "shift") (LABEL_TAC "np"))) THEN
  SUBGOAL_THEN
   `!d. d IN ee n
        ==> nsum pl (\v. num_of_int((cf:X->Y->int) d v) * (dg:Y->num) v) =
            n`
  (LABEL_TAC "nsum") THENL
   [X_GEN_TAC `d:X` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_ISUM] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN pl
        ==> nsum (ee n) (\d. num_of_int((cf:X->Y->int) d v)) =
            nsum (1..n DIV dg v)
             (\m. CARD((ee:num->X->bool) (n - m * (dg:Y->num) v)))`
  (LABEL_TAC "layer") THENL
   [X_GEN_TAC `v:Y` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((dg:Y->num) v = 0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `nsum (ee n)
       (\d. nsum (1..n DIV (dg:Y->num) v)
             (\m. if m <= num_of_int((cf:X->Y->int) d v) then 1 else 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:X` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC NSUM_NUMSEG_INDICATOR THEN
      ASM_SIMP_TAC[LE_RDIV_EQ] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\v:Y. num_of_int((cf:X->Y->int) d v) * (dg:Y->num) v`;
        `n:num`; `pl:Y->bool`] NSUM_POS_BOUND)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `v:Y`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[GSYM NSUM_RESTRICT_SET] THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN
    SUBGOAL_THEN
     `{d | d IN ee n /\ m <= num_of_int((cf:X->Y->int) d v)} =
      {d | d IN (ee:num->X->bool) n /\ &m <= cf d v}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `d:X` THEN
      ASM_CASES_TAC `(d:X) IN (ee:num->X->bool) n` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 <= (cf:X->Y->int) d v` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [GSYM(MATCH_MP INT_OF_NUM_OF_INT th)]) THEN
      REWRITE_TAC[INT_OF_NUM_LE];
      ALL_TAC] THEN
    USE_THEN "shift" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[GSYM LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `n * CARD((ee:num->X->bool) n) =
    nsum pl (\v. (dg:Y->num) v *
                 nsum (1..n DIV dg v) (\m. CARD(ee (n - m * dg v))))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `nsum ((ee:num->X->bool) n) (\d. n)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NSUM_CONST] THEN REWRITE_TAC[MULT_SYM]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `nsum ((ee:num->X->bool) n)
       (\d. nsum pl
             (\v. num_of_int((cf:X->Y->int) d v) * (dg:Y->num) v))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `d:X` THEN DISCH_TAC THEN
      BETA_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "nsum" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `v:Y` THEN DISCH_TAC THEN
    BETA_TAC THEN REWRITE_TAC[NSUM_RMUL] THEN
    GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN AP_TERM_TAC THEN
    USE_THEN "layer" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN 1..n
        ==> nsum {e | e divides r} (\e. e * (np:num->num) e) =
            nsum {v | v IN pl /\ (dg:Y->num) v divides r} dg`
  (LABEL_TAC "group") THENL
   [X_GEN_TAC `r:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`dg:Y->num`; `dg:Y->num`;
                   `{v | v IN pl /\ (dg:Y->num) v divides r}`;
                   `{e:num | e divides r}`] NSUM_GROUP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `e:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(e = 0) /\ e <= (n:num)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `0 divides (r:num)` THEN REWRITE_TAC[DIVIDES_ZERO] THEN
        UNDISCH_TAC `1 <= (r:num)` THEN ARITH_TAC;
        FIRST_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
        MAP_EVERY UNDISCH_TAC [`1 <= (r:num)`; `r <= n:num`] THEN ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "np" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `~(e:num = 0)`) (ASSUME `e <= n:num`))]) THEN
    SUBGOAL_THEN
     `{x | (x IN pl /\ (dg:Y->num) x divides r) /\ dg x = e} =
      {v | v IN pl /\ dg v = e}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:Y` THEN
      ASM_CASES_TAC `(dg:Y->num) x = e` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `nsum {v | v IN pl /\ (dg:Y->num) v = e} (\v. e)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[NSUM_CONST; FINITE_RESTRICT] THEN REWRITE_TAC[MULT_SYM]];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `nsum (1..n)
     (\r. nsum pl
           (\v. if (dg:Y->num) v divides r
                then dg v * CARD((ee:num->X->bool) (n - r)) else 0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `r:num` THEN DISCH_TAC THEN
    BETA_TAC THEN
    USE_THEN "group" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `r IN 1..n`)]) THEN
    REWRITE_TAC[GSYM NSUM_RMUL; NSUM_RESTRICT_SET];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `v:Y` THEN DISCH_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `~((dg:Y->num) v = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_NUMSEG_MULTIPLES] THEN REWRITE_TAC[NSUM_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Effective divisors over a finite field                                    *)
(* ------------------------------------------------------------------------- *)

(* a term of the degree of an effective divisor is at most the degree *)
let CURVE_EFFECTIVE_DIVISOR_TERM_LE = prove
 (`!k l (h:A->B) d m v.
        (!w. &0 <= dest_frag d w) /\ curve_divisor_degree (k,l) h d = &m
        ==> dest_frag d v * &(curve_place_degree (k,l) h v) <= &m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(v:B->bool) IN frag_support d` THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`\w:B->bool. dest_frag d w * &(curve_place_degree (k,l) (h:A->B) w)`;
      `&m:int`; `frag_support (d:(B->bool)frag)`] ISUM_POS_BOUND)) THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_MUL THEN
        ASM_REWRITE_TAC[INT_POS];
        UNDISCH_TAC `curve_divisor_degree (k,l) (h:A->B) d = &m` THEN
        REWRITE_TAC[curve_divisor_degree] THEN SIMP_TAC[INT_LE_REFL]];
      DISCH_THEN(MP_TAC o SPEC `v:B->bool`) THEN ASM_REWRITE_TAC[]];
    UNDISCH_TAC `~((v:B->bool) IN frag_support d)` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_LZERO; INT_POS]]);;

(* an effective divisor of degree m lives on the places of degree <= m *)
let CURVE_EFFECTIVE_DIVISOR_SUPPORT = prove
 (`!k l (h:A->B) d m.
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. &0 <= dest_frag d w) /\ curve_divisor_degree (k,l) h d = &m
        ==> frag_support d SUBSET
            {v | curve_place (k,l) h v /\ curve_place_degree (k,l) h v <= m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:B->bool` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                   `v:B->bool`] CURVE_DIVISOR_SUPPORT_PLACE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                 `m:num`; `v:B->bool`] CURVE_EFFECTIVE_DIVISOR_TERM_LE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&1 <= dest_frag (d:(B->bool)frag) v` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:B->bool) IN frag_support d` THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`dest_frag (d:(B->bool)frag) v - &1`;
                 `&(curve_place_degree (k,l) (h:A->B) v):int`] INT_LE_MUL) THEN
  ASM_REWRITE_TAC[INT_SUB_LE; INT_POS] THEN INT_ARITH_TAC);;

(* over a finite k, finitely many places of degree <= m *)
let CURVE_PLACES_OF_DEGREE_LE_FINITE = prove
 (`!k l (h:A->B) m.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_over (k,l) h
        ==> FINITE {v | curve_place (k,l) h v /\
                        curve_place_degree (k,l) h v <= m}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [curve_over]) THEN
  MP_TAC(ISPECL [`curve_place_degree (k,l) (h:A->B)`;
                 `{w | curve_place (k,l) (h:A->B) w}`; `{e:num | e <= m}`]
    FINITE_FINITE_PREIMAGE_GENERAL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN ASM_CASES_TAC `e:num = 0` THENL
   [MATCH_MP_TAC(MESON[FINITE_EMPTY]
     `(s:(B->bool)->bool) = {} ==> FINITE s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC CURVE_PLACES_OF_DEGREE_FINITE_PRINCIPAL THEN
    ASM_REWRITE_TAC[]]);;

(* over a finite k, finitely many effective divisors of degree m *)
let CURVE_EFFECTIVE_DIVISORS_FINITE = prove
 (`!k l (h:A->B) m.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_over (k,l) h
        ==> FINITE {d | d IN group_carrier(free_abelian_group
                                            {w | curve_place (k,l) h w}) /\
                        (!w. &0 <= dest_frag d w) /\
                        curve_divisor_degree (k,l) h d = &m}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `m:num`]
    CURVE_PLACES_OF_DEGREE_LE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `t = {v | curve_place (k,l) (h:A->B) v /\
             curve_place_degree (k,l) h v <= m}` THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{d | dest_frag d IN
         {f:(B->bool)->int | (!x. x IN t ==> f x IN IMAGE int_of_num (0..m)) /\
                             (!x. ~(x IN t) ==> f x = &0)}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ THEN REWRITE_TAC[GSYM FRAG_EQ] THEN
    MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `d:(B->bool)frag` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `frag_support (d:(B->bool)frag) SUBSET t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC CURVE_EFFECTIVE_DIVISOR_SUPPORT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_NUMSEG; LE_0] THEN
    EXISTS_TAC `num_of_int(dest_frag (d:(B->bool)frag) w)` THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) w /\
      ~(curve_place_degree (k,l) h w = 0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(w:B->bool) IN t` THEN EXPAND_TAC "t" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [curve_over]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
                   `m:num`; `w:B->bool`] CURVE_EFFECTIVE_DIVISOR_TERM_LE) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`dest_frag (d:(B->bool)frag) w`;
                   `&(curve_place_degree (k,l) (h:A->B) w) - &1:int`]
      INT_LE_MUL) THEN
    ASM_REWRITE_TAC[INT_SUB_LE; INT_OF_NUM_LE] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; INT_ARITH_TAC];
    UNDISCH_TAC `frag_support (d:(B->bool)frag) SUBSET t` THEN
    REWRITE_TAC[SUBSET; frag_support; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* d |-> d - m v is a bijection from the effective divisors of degree n      *)
(* with d(v) >= m onto the effective divisors of degree n - m deg v          *)
let CURVE_EFFECTIVE_DIVISORS_SHIFT_CARD = prove
 (`!k l (h:A->B) n m v.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_over (k,l) h /\
        curve_place (k,l) h v /\ m * curve_place_degree (k,l) h v <= n
        ==> CARD {d | (d IN group_carrier(free_abelian_group
                                           {w | curve_place (k,l) h w}) /\
                       (!w. &0 <= dest_frag d w) /\
                       curve_divisor_degree (k,l) h d = &n) /\
                      &m <= dest_frag d v} =
            CARD {d | d IN group_carrier(free_abelian_group
                                          {w | curve_place (k,l) h w}) /\
                      (!w. &0 <= dest_frag d w) /\
                      curve_divisor_degree (k,l) h d =
                      &(n - m * curve_place_degree (k,l) h v)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  EXISTS_TAC `\d:(B->bool)frag. frag_sub d (frag_cmul (&m) (frag_of v))` THEN
  EXISTS_TAC `\d:(B->bool)frag. frag_add d (frag_cmul (&m) (frag_of v))` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [DISJ2_TAC THEN MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_FINITE THEN
       ASM_REWRITE_TAC[];
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                   IN_ELIM_THM];
      X_GEN_TAC `w:B->bool` THEN
      REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
      ASM_CASES_TAC `w:B->bool = v` THEN ASM_REWRITE_TAC[] THENL
       [UNDISCH_TAC `&m <= dest_frag (d:(B->bool)frag) v` THEN INT_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN INT_ARITH_TAC];
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_SINGLE] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_MUL] THEN ASM_SIMP_TAC[INT_OF_NUM_SUB];
      REWRITE_TAC[FRAG_MODULE
       `!x y:(B->bool)frag. frag_add (frag_sub x y) y = x`]];
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[FREE_ABELIAN_GROUP_CLOSURE; FRAG_OF_IN_FREE_ABELIAN_GROUP;
                   IN_ELIM_THM];
      X_GEN_TAC `w:B->bool` THEN
      REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:B->bool`) THEN
      COND_CASES_TAC THEN INT_ARITH_TAC;
      REWRITE_TAC[CURVE_DIVISOR_DEGREE_ADD; CURVE_DIVISOR_DEGREE_SINGLE] THEN
      ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
      ASM_SIMP_TAC[SUB_ADD];
      REWRITE_TAC[DEST_FRAG_ADD; DEST_FRAG_CMUL; DEST_FRAG_OF] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`) THEN INT_ARITH_TAC;
      REWRITE_TAC[FRAG_MODULE
       `!x y:(B->bool)frag. frag_sub (frag_add x y) y = x`]]]);;

(* ------------------------------------------------------------------------- *)
(* The count of effective divisors                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_EFFECTIVE_DIVISORS_COUNT_RECURSION = prove
 (`!k l (h:A->B) n.
        field_extension (k,l) h /\ FINITE (ring_carrier k) /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h
        ==> n * CARD
                {d | d IN group_carrier(free_abelian_group
                                        {w | curve_place (k,l) h w}) /\
                     (!w. &0 <= dest_frag d w) /\
                     curve_divisor_degree (k,l) h d = &n} =
            nsum (1..n)
             (\r. nsum {e:num | e divides r}
                   (\e. e * CARD {v | curve_place (k,l) h v /\
                                      curve_place_degree (k,l) h v = e}) *
                  CARD
                  {d | d IN group_carrier(free_abelian_group
                                          {w | curve_place (k,l) h w}) /\
                       (!w. &0 <= dest_frag d w) /\
                       curve_divisor_degree (k,l) h d = &(n - r)})`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`\m. {d | d IN group_carrier(free_abelian_group
                                  {w | curve_place (k,l) (h:A->B) w}) /\
              (!w. &0 <= dest_frag d w) /\
              curve_divisor_degree (k,l) h d = &m}`;
    `{v | curve_place (k,l) (h:A->B) v /\ curve_place_degree (k,l) h v <= n}`;
    `curve_place_degree (k,l) (h:A->B)`;
    `dest_frag:(B->bool)frag->(B->bool)->int`;
    `\e. CARD {v | curve_place (k,l) (h:A->B) v /\
                   curve_place_degree (k,l) h v = e}`;
    `n:num`] EFFECTIVE_COUNT_RECURSION_ABSTRACT)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_PLACES_OF_DEGREE_LE_FINITE THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_over]) THEN
    MESON_TAC[];
    MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_FINITE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[];
    X_GEN_TAC `d:(B->bool)frag` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `curve_divisor_degree (k,l) (h:A->B) d` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CURVE_DIVISOR_DEGREE_SUBSET THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_PLACES_OF_DEGREE_LE_FINITE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CURVE_EFFECTIVE_DIVISOR_SUPPORT THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CURVE_EFFECTIVE_DIVISORS_SHIFT_CARD THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `e:num` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `v:B->bool` THEN
    ASM_CASES_TAC `curve_place_degree (k,l) (h:A->B) v = e` THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Linear disjointness for finite sets, and relations twisted by Frobenius   *)
(* ------------------------------------------------------------------------- *)

(* A finite k-independent set of l stays k'-independent in l' when l is not  *)
(* finite over k (CURVE_BASE_CHANGE_INDEPENDENT on a num-indexed family      *)
(* through the set)                                                          *)
let CURVE_BASE_CHANGE_INDEPENDENT_FINITE_CONSTANTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) b.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        perfect_field k /\ algebraic_extension (k,k') i /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        ~finite_extension (k,l) h /\
        FINITE b /\ ring_independent (k,l) h b
        ==> ring_independent (k',l') h' (IMAGE j b)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:B->bool`]
    RING_INDEPENDENT_ENUM_EXTEND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:num->B`]
    RING_FAMILY_INDEPENDENT_SUBSETS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `u:num->B`]
    CURVE_BASE_CHANGE_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `b:B->bool`)) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC RING_IMAGE_FAMILY_INDEPENDENT THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; o_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[];
    X_GEN_TAC `c:num->C` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT]]);;

(* A relation over k' among the j(sum_z h(aa x z) u z), with the u z         *)
(* k'-independent in l', holds iff its coefficient sums vanish               *)
let CURVE_BASE_CHANGE_REGROUP_ZERO = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) (tt:X->bool)
    (b:B->bool) c aa (u:B->B).
        field k' /\
        ring_homomorphism (k,l) h /\ ring_homomorphism (k',l') h' /\
        ring_homomorphism (k,k') i /\ ring_monomorphism (l,l') j /\
        (!a. a IN ring_carrier k ==> j(h a) = h'(i a)) /\
        FINITE tt /\ FINITE b /\
        (!x. x IN tt ==> c x IN ring_carrier k') /\
        (!x z. x IN tt /\ z IN b ==> aa x z IN ring_carrier k) /\
        (!z. z IN b ==> u z IN ring_carrier l) /\
        (!y z. y IN b /\ z IN b /\ u y = u z ==> y = z) /\
        ring_independent (k',l') h' (IMAGE j (IMAGE u b))
        ==> (ring_sum l' tt
              (\x. ring_mul l' (h'(c x))
                    (j(ring_sum l b (\z. ring_mul l (h(aa x z)) (u z))))) =
             ring_0 l' <=>
             !z. z IN b
                 ==> ring_sum k' tt (\x. ring_mul k' (c x) (i(aa x z))) =
                     ring_0 k')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `tt:X->bool`;
                 `b:B->bool`; `c:X->C`; `aa:X->B->A`; `u:B->B`]
    CURVE_SEMILINEAR_REGROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k':C ring`; `l':D ring`; `h':C->D`; `\z:B. (j:B->D)((u:B->B) z)`;
      `b:B->bool`;
      `\z. ring_sum k' tt
            (\x. ring_mul k' ((c:X->C) x) ((i:A->C)((aa:X->B->A) x z)))`]
     RING_INDEPENDENT_IMAGE_SUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `IMAGE (\z:B. (j:B->D)((u:B->B) z)) b = IMAGE j (IMAGE u b)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[GSYM IMAGE_o; o_DEF];
      MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
      REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[]];
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `z:B` THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM((fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) o
      check (fun th -> concl th = `ring_homomorphism (k',l') (h':C->D)`)) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

(* For s a ring map of l fixing h(k), a relation over k' among elements y of *)
(* l holds iff it holds among the s y, given the finite linear disjointness  *)
let CURVE_BASE_CHANGE_TWIST_RELATION_IFF = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) s tt c.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!a. a IN ring_carrier k ==> j(h a) = h'(i a)) /\
        (!b. FINITE b /\ ring_independent (k,l) h b
             ==> ring_independent (k',l') h' (IMAGE j b)) /\
        ring_homomorphism (l,l) s /\
        (!a. a IN ring_carrier k ==> s(h a) = h a) /\
        FINITE tt /\ tt SUBSET ring_carrier l /\
        (!y. y IN tt ==> c y IN ring_carrier k')
        ==> (ring_sum l' tt (\y. ring_mul l' (h'(c y)) (j y)) = ring_0 l' <=>
             ring_sum l' tt (\y. ring_mul l' (h'(c y)) (j(s y))) =
             ring_0 l')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism (l,l) (s:B->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `tt:B->bool`]
    RING_SPAN_INDEPENDENT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(b:B->bool) /\ b SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?aa:B->B->A.
      !y. y IN tt
          ==> (!z. z IN b ==> aa y z IN ring_carrier k) /\
              y = ring_sum l b (\z. ring_mul l ((h:A->B)(aa y z)) z)`
  (X_CHOOSE_TAC `aa:B->B->A`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    UNDISCH_TAC `tt SUBSET ring_span (k,l) (h:A->B) b` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `y:B`) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
      RING_SPAN_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y z. y IN tt /\ z IN b
           ==> (aa:B->B->A) y z IN ring_carrier k /\
               (h:A->B)(aa y z) IN ring_carrier l) /\
    (!z. z IN b ==> z IN ring_carrier l /\ (s:B->B) z IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN tt
        ==> (s:B->B) y =
            ring_sum l b
             (\z. ring_mul l ((h:A->B)((aa:B->B->A) y z)) (s z))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [CONJUNCT2(MATCH_MP th (ASSUME `(y:B) IN tt`))]) o check (fun th ->
        is_forall(concl th) && free_in `aa:B->B->A` (concl th) &&
        not(free_in `s:B->B` (concl th)))) THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `s:B->B`; `b:B->bool`;
                   `\z. (h:A->B)((aa:B->B->A) y z)`; `\z:B. z`]
      RING_HOMOMORPHISM_SUM_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_independent (k,l) (h:A->B) (IMAGE (s:B->B) b)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `(s:B->B) o (h:A->B)`; `h:A->B`;
                   `IMAGE (s:B->B) b`] RING_INDEPENDENT_EQ) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`h:A->B`; `s:B->B`; `k:A ring`; `l:B ring`; `l:B ring`;
                   `b:B->bool`] RING_INDEPENDENT_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent (k',l') (h':C->D) (IMAGE (j:B->D) (IMAGE (\z:B. z) b)) /\
    ring_independent (k',l') h' (IMAGE j (IMAGE (s:B->B) b))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_ID] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l' tt (\y. ring_mul l' ((h':C->D)((c:B->C) y)) ((j:B->D) y)) =
    ring_sum l' tt
     (\x. ring_mul l' (h'(c x))
           (j(ring_sum l b
               (\z. ring_mul l ((h:A->B)((aa:B->B->A) x z)) z)))) /\
    ring_sum l' tt (\y. ring_mul l' (h'(c y)) (j((s:B->B) y))) =
    ring_sum l' tt
     (\x. ring_mul l' (h'(c x))
           (j(ring_sum l b (\z. ring_mul l (h(aa x z)) (s z)))))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o C MATCH_MP
        (ASSUME `(y:B) IN tt`) o check (fun th ->
          is_forall(concl th) && free_in `aa:B->B->A` (concl th) &&
          not(free_in `s:B->B` (concl th))));
      FIRST_ASSUM(ACCEPT_TAC o C MATCH_MP (ASSUME `(y:B) IN tt`) o
        check (fun th -> is_forall(concl th) &&
          free_in `aa:B->B->A` (concl th) && free_in `s:B->B` (concl th) &&
          not(is_conj(snd(dest_imp(snd(strip_forall(concl th))))))))];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `tt:B->bool`; `b:B->bool`; `c:B->C`;
    `aa:B->B->A`; `\z:B. z`] CURVE_BASE_CHANGE_REGROUP_ZERO)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`; `h':C->D`;
    `i:A->C`; `j:B->D`; `tt:B->bool`; `b:B->bool`; `c:B->C`;
    `aa:B->B->A`; `s:B->B`] CURVE_BASE_CHANGE_REGROUP_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ring_monomorphism (l,l) (s:B->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The relative Frobenius                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_RELATIVE_FROBENIUS_EXISTS = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        FINITE (ring_carrier k) /\
        curve_over (k,l) h /\ finitely_generated_extension (k,l) h /\
        algebraic_extension (k,k') i /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        subring_generated l'
         (IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')) = l'
        ==> ?fr. ring_homomorphism (l',l') fr /\
                  (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
                  (!x. x IN ring_carrier l
                       ==> fr (j x) =
                           j (ring_pow l x (CARD (ring_carrier k))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (k,k') (i:A->C) /\ ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `1:num`]
    RING_ENDOMORPHISM_POW_CARD) THEN
  ASM_REWRITE_TAC[EXP_1; ring_endomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `perfect_field (k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT]; ALL_TAC] THEN
  SUBGOAL_THEN `~finite_extension (k,l) (h:A->B)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_NOT_SEPARABLE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated l'
     (IMAGE (h':C->D) (ring_carrier k') UNION
      IMAGE (j:B->D) (ring_carrier l)) =
    l'`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (h':C->D) (ring_carrier k') UNION
      IMAGE (j:B->D) (ring_carrier l) =
      IMAGE j (ring_carrier l) UNION IMAGE h' (ring_carrier k')`
    SUBST1_TAC THENL [REWRITE_TAC[UNION_COMM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l':D ring`;
                   `IMAGE (j:B->D) (ring_carrier l) UNION
                    IMAGE (h':C->D) (ring_carrier k')`]
      SUBRING_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l:B ring`; `h':C->D`; `j:B->D`;
                 `\y:B. ring_pow l y (CARD(ring_carrier(k:A ring)))`;
                 `I:C->C`] CURVE_SEMILINEAR_TWIST_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`tt:B->bool`; `c:B->C`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`;
      `\y:B. ring_pow l y (CARD(ring_carrier(k:A ring)))`;
      `tt:B->bool`; `c:B->C`] CURVE_BASE_CHANGE_TWIST_RELATION_IFF)) THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`]
          CURVE_BASE_CHANGE_INDEPENDENT_FINITE_CONSTANTS) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The constants from a relative Frobenius                                   *)
(* ------------------------------------------------------------------------- *)

(* l' = k'(l) is finitely generated over k' when l is over a finite k        *)
let FINITELY_GENERATED_EXTENSION_BASE_CHANGE_FINITE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D).
        finitely_generated_extension (k,l) h /\ FINITE (ring_carrier k) /\
        field_extension (k',l') h' /\ field_extension (l,l') j /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l'
        ==> finitely_generated_extension (k',l') h'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_extension] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `b0:B->bool` STRIP_ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `field (l:B ring) /\ field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_monomorphism (l,l') (j:B->D) /\ ring_homomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(IMAGE (h:A->B) (ring_carrier k) UNION b0) SUBSET ring_carrier l /\
    FINITE (IMAGE (h:A->B) (ring_carrier k) UNION b0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC `s0 = IMAGE (h:A->B) (ring_carrier k) UNION b0` THEN
  EXISTS_TAC `IMAGE (j:B->D) s0` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  UNDISCH_TAC
   `subfield_generated l'
     (IMAGE (h':C->D) (ring_carrier k') UNION
      IMAGE (j:B->D) (ring_carrier l)) = l'` THEN
  REWRITE_TAC[SUBFIELD_GENERATED_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; UNION_SUBSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `c:C` THEN
    DISCH_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    REWRITE_TAC[IN_UNION] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      DISJ1_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS
   `ring_carrier(subfield_generated l' (IMAGE (j:B->D) s0))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `s0:B->bool`]
      SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[SUBSET_REFL];
    MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[]]);;

(* A fixed point n = m n with m >= 2 is 0                                    *)
let INT_EQ_MUL_SELF_IMP_ZERO = prove
 (`!m n:int. &2 <= m /\ n = m * n ==> n = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (INT_RING `!m n:int. n = m * n ==> (m - &1) * n = &0`)) THEN
  REWRITE_TAC[INT_ENTIRE] THEN
  UNDISCH_TAC `&2 <= (m:int)` THEN INT_ARITH_TAC);;

let CURVE_FROBENIUS_CONSTANTS_ARE_BASE = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (l,l') j /\
        FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
        curve_over (k',l') h' /\ finitely_generated_extension (k,l) h /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        ring_homomorphism (l',l') fr /\
        (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
        (!x. x IN ring_carrier l
             ==> fr (j x) =
                 j (ring_pow l x (CARD (ring_carrier k))))
        ==> curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field (k:A ring) /\ field (l:B ring) /\ field (k':C ring) /\
    field (l':D ring) /\
    ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k',l') (h':C->D) /\
    ring_homomorphism (l,l') (j:B->D) /\
    ring_monomorphism (k,l) h /\ ring_monomorphism (l,l') j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `1:num`]
    RING_ENDOMORPHISM_POW_CARD) THEN
  ASM_REWRITE_TAC[EXP_1; ring_endomorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= CARD(ring_carrier(k:A ring))` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(ring_0 k:A = ring_1 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`{ring_0 k:A,ring_1 k}`; `ring_carrier k:A->bool`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_lspace (k',l') (h':C->D) frag_0 = IMAGE h' (ring_carrier k')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_PERFECT] THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
        `h':C->D`; `j:B->D`] FINITELY_GENERATED_EXTENSION_BASE_CHANGE_FINITE)
            THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC)] THEN
    MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
    EXISTS_TAC `x:D` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; curve_lspace; IN_ELIM_THM;
                DEST_FRAG_0; INT_ADD_RID] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISJ2_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `c:A`]
      CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[INT_LE_REFL]] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) frag_0` THEN
    SIMP_TAC[curve_lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->D) y IN curve_lspace (k',l') (h':C->D) frag_0`
  MP_TAC THENL
   [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `y:B = ring_0 l` THENL
     [DISJ1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]; DISJ2_TAC] THEN
    X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(j:B->D) y IN ring_carrier l' /\ ~(j y = ring_0 l')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                   `(j:B->D) y`] CURVE_PLACE_MEM_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REFUTE_THEN ASSUME_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `j:B->D`; `w:D->bool`]
      CURVE_PLACE_RESTRICT_NE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(j:B->D)((h:A->B) a) IN ring_carrier l'`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        ASM_CASES_TAC `(j:B->D)((h:A->B) a) = ring_0 l'` THENL
         [ASM_SMT_TAC[CURVE_PLACE_IMP]; ALL_TAC] THEN
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                       `(j:B->D)((h:A->B) a)`] CURVE_PLACE_MEM_ORD) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(INT_ARITH `x:int = &0 ==> &0 <= x`) THEN
        MATCH_MP_TAC INT_EQ_MUL_SELF_IMP_ZERO THEN
        EXISTS_TAC `&(CARD(ring_carrier(k:A ring))):int` THEN
        ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
        MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                       `(j:B->D)((h:A->B) a)`;
                       `CARD(ring_carrier(k:A ring))`] CURVE_ORD_POW) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        AP_TERM_TAC THEN
        MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL
          [`(h:A->B) a`; `CARD(ring_carrier(k:A ring))`]) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
        GEN_REWRITE_TAC RAND_CONV [EXTENSION] THEN
        REWRITE_TAC[IN_ELIM_THM; NOT_FORALL_THM] THEN
        EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
      DISCH_TAC] THEN
    ABBREV_TAC `v = {x | x IN ring_carrier l /\ (j:B->D) x IN w}` THEN
    SUBGOAL_THEN `(y:B) IN v` MP_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `y:B`]
        CURVE_PLACE_MEM_ORD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `(y:B) IN curve_lspace (k,l) (h:A->B) frag_0` THEN
      ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0;
                      INT_ADD_RID] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC o
      REWRITE_RULE[IN_IMAGE])] THEN
  SUBGOAL_THEN `(j:B->D)(ring_pow l y (CARD(ring_carrier(k:A ring)))) = j y`
  ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(y:B) IN ring_carrier l`))]) o check (fun th ->
        is_forall(concl th) && free_in `fr:D->D` (concl th) &&
        free_in `j:B->D` (concl th))) THEN
    UNDISCH_TAC `(j:B->D) y = h' (c:C)` THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow l (y:B) (CARD(ring_carrier(k:A ring))) = y`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `IMAGE (h:A->B) (ring_carrier k)`]
    FINITE_SUBFIELD_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_IMAGE] THEN
    MATCH_MP_TAC SUBFIELD_OF_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBFIELD_OF];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`h:A->B`; `ring_carrier k:A->bool`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;
