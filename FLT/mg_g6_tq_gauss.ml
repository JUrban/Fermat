(* ========================================================================= *)
(* The Gauss valuation of the field of the Hecke correspondence at q on      *)
(* X_1(M), q exactly once in M, over a base (k,w) at q (the statement        *)
(* G6_T_L1).                                                                 *)
(*                                                                           *)
(* F is the field of X_1(M) over k, F' the field of the group Gamma_1(M)     *)
(* INTER Gamma_0(M q), both inside k((t)); alpha is the inclusion of F in    *)
(* F' and beta the map z(t) -> z(t^q). w0 and wa are the Gauss rings of F    *)
(* and of F'. Then wa meets F in w0, the preimage of wa under beta is w0,    *)
(* the residue of z(t^q) is the residue of z at t^q, the residues of wa      *)
(* generate with the constants the field of X_1(M) over the residue field,   *)
(* and wa is the only valuation ring of F' whose preimage under beta is w0.  *)
(*                                                                           *)
(* Section 1: Laurent series with pairwise distinct orders have a nonzero    *)
(* sum; the series c_i(t^q) x^i, i < q, for x of order 1 or -1 are           *)
(* independent; a finite family of elements of a field can be divided by     *)
(* one of its members so that all quotients lie in a given valuation         *)
(* ring; more elements than the degree of a finite extension are             *)
(* dependent.                                                                *)
(* Section 2: the stretch z(t) -> z(t^q) on presentations and residues of    *)
(* the Gauss ring of k((t)).                                                 *)
(* Section 3: the two fields and their Gauss rings.                          *)
(* Section 4: the dependence argument: the residues of 1, j, .., j^(q-1)     *)
(* have the orders 0, -1, .., -(q-1), so they are independent over the       *)
(* series in t^q, and the degree of F' over beta F is q.                     *)
(* Section 5: G6_T_L1.                                                       *)
(*                                                                           *)
(* The texts are read under prioritize_num with type_invention_error on;     *)
(* the interface is restored at the end.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 43 of the 46 theorems of this file are kept.  *)

let mg_g6_tq_gauss_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_ig.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_g6_gauss_cardbase.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_ops_degree_beta.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/curverestrict.ml";;
prioritize_int();;
prioritize_num();;
prioritize_complex();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/modcurve_qexpfrobpush.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mg_g6_dict_data.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_jqgamma0.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/modcurve_xonechart.ml";;
type_invention_error := mg_g6_tq_gauss_saved_tie;;

let mg_g6_tq_gauss_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. General lemmas.                                                *)
(* ========================================================================= *)

(* A product of a nonnegative integer x with a nonzero integer d is at       *)
(* least x or at most -x.                                                    *)
let INT_MUL_NONZERO_ESCAPE = prove
 (`!x d:int. &0 <= x /\ ~(d = &0) ==> x <= x * d \/ x * d <= --x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:int`; `&1:int`; `d:int`] INT_LE_LMUL) THEN
  MP_TAC(SPECL [`x:int`; `d:int`; `-- &1:int`] INT_LE_LMUL) THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_MUL_RNEG] THEN
  UNDISCH_TAC `~(d:int = &0)` THEN INT_ARITH_TAC);;

(* The integers q a + i e, i < q, e = 1 or -1, are pairwise distinct for     *)
(* distinct i, whatever the a.                                               *)
let INT_STRETCH_SHIFT_DISTINCT = prove
 (`!q i j (a:int) b e.
        i < q /\ j < q /\ ~(i = j) /\ (e = &1 \/ e = -- &1)
        ==> ~(&q * a + &i * e = &q * b + &j * e)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_EQ] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  (SUBGOAL_THEN `?d:int. a = b + d` (X_CHOOSE_THEN `d:int` SUBST1_TAC) THENL
    [EXISTS_TAC `a - b:int` THEN INT_ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[INT_ADD_LDISTRIB] THEN
   ASM_CASES_TAC `d:int = &0` THENL
    [ASM_REWRITE_TAC[INT_MUL_RZERO] THEN
     UNDISCH_TAC `~(&i:int = &j)` THEN INT_ARITH_TAC;
     ALL_TAC] THEN
   MP_TAC(SPECL [`&q:int`; `d:int`] INT_MUL_NONZERO_ESCAPE) THEN
   ASM_REWRITE_TAC[INT_POS] THEN
   MP_TAC(SPEC `i:num` INT_POS) THEN MP_TAC(SPEC `j:num` INT_POS) THEN
   UNDISCH_TAC `&i:int < &q` THEN UNDISCH_TAC `&j:int < &q` THEN
   INT_ARITH_TAC));;

(* The sum of a nonzero Laurent series z and a series w that is zero or of   *)
(* larger order is nonzero and has the order of z.                           *)
let LAURENT_ORD_ADD_LT = prove
 (`!(k:A ring) z w.
        field k /\ z IN ring_carrier(laurent_field k) /\
        w IN ring_carrier(laurent_field k) /\
        ~(z = ring_0(laurent_field k)) /\
        (w = ring_0(laurent_field k) \/ laurent_ord k z < laurent_ord k w)
        ==> ~(ring_add (laurent_field k) z w = ring_0(laurent_field k)) /\
            laurent_ord k (ring_add (laurent_field k) z w) = laurent_ord k z`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk zc wc zn wo" THEN
  MP_TAC(ISPECL [`k:A ring`; `z:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i <= laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool)
        ==> laurent_coeff k i (w:((1->num)->A)#((1->num)->A)->bool) =
            ring_0 k`
  ASSUME_TAC THENL
   [ASM_CASES_TAC
     `w:((1->num)->A)#((1->num)->A)->bool = ring_0(laurent_field k)`
    THENL [ASM_SIMP_TAC[LRF_COEFF_0]; ALL_TAC] THEN
    REMOVE_THEN "wo" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:((1->num)->A)#((1->num)->A)->bool`]
      LAURENT_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:int` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MATCH_MP_TAC th) THEN
    UNDISCH_TAC
     `i <= laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool)` THEN
    UNDISCH_TAC
     `laurent_ord k (z:((1->num)->A)#((1->num)->A)->bool) <
      laurent_ord k (w:((1->num)->A)#((1->num)->A)->bool)` THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(laurent_coeff k (laurent_ord k z)
        (ring_add (laurent_field k)
           (z:((1->num)->A)#((1->num)->A)->bool) w) = ring_0 k) /\
    (!i. i < laurent_ord k z
         ==> laurent_coeff k i (ring_add (laurent_field k) z w) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_COEFF_ADD; INT_LE_REFL; INT_LT_IMP_LE;
                 RING_ADD_RZERO; LAURENT_COEFF_IN_CARRIER; RING_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[LRF_COEFF_0];
    MATCH_MP_TAC LRF_ORD_UNIQUE THEN ASM_REWRITE_TAC[]]);;

(* A finite family of Laurent series, not all zero, in which the nonzero     *)
(* members have pairwise distinct orders, has a nonzero sum, of the order of *)
(* one of its nonzero members.                                               *)
let LAURENT_SUM_DISTINCT_ORD = prove
 (`!(k:A ring) (z:num->((1->num)->A)#((1->num)->A)->bool) n.
        field k /\
        (!i. i < n ==> z i IN ring_carrier(laurent_field k)) /\
        (!i j. i < n /\ j < n /\ ~(i = j) /\
               ~(z i = ring_0(laurent_field k)) /\
               ~(z j = ring_0(laurent_field k))
               ==> ~(laurent_ord k (z i) = laurent_ord k (z j))) /\
        (?i. i < n /\ ~(z i = ring_0(laurent_field k)))
        ==> ~(ring_sum (laurent_field k) {i | i < n} z =
              ring_0(laurent_field k)) /\
            ?i. i < n /\ ~(z i = ring_0(laurent_field k)) /\
                laurent_ord k (ring_sum (laurent_field k) {i | i < n} z) =
                laurent_ord k (z i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT] THEN MESON_TAC[]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  INTRO_TAC "fk zc ord (@i0. i0 nz)" THEN
  SUBGOAL_THEN
   `(z:num->((1->num)->A)#((1->num)->A)->bool) n IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [USE_THEN "zc" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THEN
  ABBREV_TAC
   `s = ring_sum (laurent_field k) {i | i < n}
          (z:num->((1->num)->A)#((1->num)->A)->bool)` THEN
  SUBGOAL_THEN `s IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  ASM_CASES_TAC
   `!i. i < n ==> (z:num->((1->num)->A)#((1->num)->A)->bool) i =
                  ring_0(laurent_field k)`
  THENL
   [SUBGOAL_THEN `s = ring_0(laurent_field (k:A ring))` SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    SUBGOAL_THEN `i0 = n:num` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LT];
    ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[LT]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `i1:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(n:num = i1) /\ n < SUC n /\ i1 < SUC n` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `i1 < n:num` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC
   `(z:num->((1->num)->A)#((1->num)->A)->bool) n = ring_0(laurent_field k) \/
    laurent_ord k (s:((1->num)->A)#((1->num)->A)->bool) < laurent_ord k (z n)`
  THENL
   [MP_TAC(ISPECL [`k:A ring`; `s:((1->num)->A)#((1->num)->A)->bool`;
                   `(z:num->((1->num)->A)#((1->num)->A)->bool) n`]
      LAURENT_ORD_ADD_LT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `i1:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[DE_MORGAN_THM; INT_NOT_LT] o check (is_neg o concl)) THEN
  SUBGOAL_THEN
   `laurent_ord k ((z:num->((1->num)->A)#((1->num)->A)->bool) n) <
    laurent_ord k (s:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [REMOVE_THEN "ord" (MP_TAC o SPECL [`n:num`; `i1:num`]) THEN
    UNDISCH_TAC
     `laurent_ord k ((z:num->((1->num)->A)#((1->num)->A)->bool) n) <=
      laurent_ord k (s:((1->num)->A)#((1->num)->A)->bool)` THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (laurent_field k) s
      ((z:num->((1->num)->A)#((1->num)->A)->bool) n) =
    ring_add (laurent_field k) (z n) s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `(z:num->((1->num)->A)#((1->num)->A)->bool) n`;
                 `s:((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_ORD_ADD_LT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* For a Laurent series x of order 1 or -1 the series c_i(t^q) x^i, i < q,   *)
(* are independent: the nonzero ones have the orders q ord(c_i) + i ord(x),  *)
(* pairwise distinct.                                                        *)
let LAURENT_QEXPAND_POWERS_INDEPENDENT = prove
 (`!(k:A ring) q x (c:num->((1->num)->A)#((1->num)->A)->bool).
        field k /\ ~(q = 0) /\
        x IN ring_carrier(laurent_field k) /\
        ~(x = ring_0(laurent_field k)) /\
        (laurent_ord k x = &1 \/ laurent_ord k x = -- &1) /\
        (!i. i < q ==> c i IN ring_carrier(laurent_field k)) /\
        ring_sum (laurent_field k) {i | i < q}
          (\i. ring_mul (laurent_field k) (laurent_qexpand k q (c i))
                        (ring_pow (laurent_field k) x i)) =
        ring_0(laurent_field k)
        ==> !i. i < q ==> c i = ring_0(laurent_field k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "fk q0 xc xn xo cc sm" THEN
  SUBGOAL_THEN `field(laurent_field (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_pow (laurent_field k) x i IN ring_carrier(laurent_field k) /\
        ~(ring_pow (laurent_field k)
            (x:((1->num)->A)#((1->num)->A)->bool) i =
          ring_0(laurent_field k)) /\
        laurent_ord k (ring_pow (laurent_field k) x i) =
        &i * laurent_ord k x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; LAURENT_ORD_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < q
        ==> laurent_qexpand k q
              ((c:num->((1->num)->A)#((1->num)->A)->bool) i) IN
            ring_carrier(laurent_field k) /\
            (laurent_qexpand k q (c i) = ring_0(laurent_field k) <=>
             c i = ring_0(laurent_field k)) /\
            (~(c i = ring_0(laurent_field k))
             ==> laurent_ord k (laurent_qexpand k q (c i)) =
                 &q * laurent_ord k (c i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND; LAURENT_QEXPAND_EQ_0; LAURENT_ORD_QEXPAND];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  GEN_REWRITE_TAC LAND_CONV [NOT_FORALL_THM] THEN REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\i. ring_mul (laurent_field k)
           (laurent_qexpand k q
              ((c:num->((1->num)->A)#((1->num)->A)->bool) i))
           (ring_pow (laurent_field k) x i)`;
    `q:num`] LAURENT_SUM_DISTINCT_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < q
        ==> (ring_mul (laurent_field k)
               (laurent_qexpand k q
                  ((c:num->((1->num)->A)#((1->num)->A)->bool) i))
               (ring_pow (laurent_field k) x i) =
             ring_0(laurent_field k) <=>
             c i = ring_0(laurent_field k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_EQ_0]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL];
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `~((c:num->((1->num)->A)#((1->num)->A)->bool) i =
        ring_0(laurent_field k)) /\
      ~(c j = ring_0(laurent_field k))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_ORD_MUL] THEN
    MATCH_MP_TAC INT_STRETCH_SHIFT_DISTINCT THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[]]);;

(* A quotient a / c through a third element b.                               *)
let FIELD_DIV_VIA_THIRD = prove
 (`!f a b c:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        c IN ring_carrier f /\ ~(b = ring_0 f) /\ ~(c = ring_0 f)
        ==> ring_div f a c =
            ring_mul f (ring_div f a b) (ring_inv f (ring_div f c b))`,
  FIELD_TAC);;

(* A finite family of elements of a field l, not all zero, has a nonzero     *)
(* member c m such that all the quotients c i / c m lie in a given valuation *)
(* ring of l (a member of least value).                                      *)
let VALUATION_SUBRING_FAMILY_SCALE = prove
 (`!(l:A ring) v (c:num->A) n.
        valuation_subring l v /\
        (!i. i < n ==> c i IN ring_carrier l) /\
        (?i. i < n /\ ~(c i = ring_0 l))
        ==> ?m. m < n /\ ~(c m = ring_0 l) /\
                !i. i < n ==> ring_div l (c i) (c m) IN v`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT] THEN MESON_TAC[]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN
  INTRO_TAC "vs cc (@i0. i0 nz)" THEN
  USE_THEN "vs" (fun th ->
    let cs = CONJUNCTS(GEN_REWRITE_RULE I [valuation_subring] th) in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs] THEN LABEL_TAC "val" (el 2 cs))
  THEN
  SUBGOAL_THEN `(c:num->A) n IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "cc" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 l IN (v:A->bool) /\ ring_1 l IN v` STRIP_ASSUME_TAC
  THENL [ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1]; ALL_TAC] THEN
  ASM_CASES_TAC `!i. i < n ==> (c:num->A) i = ring_0 l` THENL
   [SUBGOAL_THEN `i0 = n:num` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[LT]; ALL_TAC] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LT] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV];
      ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SMT_TAC[LT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(c:num->A) m IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "cc" MATCH_MP_TAC THEN UNDISCH_TAC `m < n:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ring_div l ((c:num->A) n) (c m) IN v` THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[LT] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div l ((c:num->A) n) (c m) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_div l ((c:num->A) n) (c m) = ring_0 l)` ASSUME_TAC
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:num->A) n = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(ring_div l ((c:num->A) n) (c m) = ring_0 l)` THEN
    ASM_SIMP_TAC[ring_div; RING_MUL_LZERO; RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l (ring_div l ((c:num->A) n) (c m)) IN v`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[LT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[ring_div; FIELD_MUL_RINV]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->A) i IN ring_carrier l` ASSUME_TAC THENL
   [USE_THEN "cc" MATCH_MP_TAC THEN UNDISCH_TAC `i < n:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div l ((c:num->A) i) (c n) =
    ring_mul l (ring_div l (c i) (c m))
               (ring_inv l (ring_div l (c n) (c m)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_DIV_VIA_THIRD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]);;

(* More elements than the degree of a finite extension are linearly          *)
(* dependent over the base field.                                            *)
let FINITE_EXTENSION_FAMILY_DEPENDENT = prove
 (`!(h:A->B) k l n (b:num->B).
        finite_extension (k,l) h /\ extension_degree (k,l) h < n /\
        (!i. i < n ==> b i IN ring_carrier l)
        ==> ?c. (!i. i < n ==> c i IN ring_carrier k) /\
                ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) (b i)) =
                ring_0 l /\
                ?i. i < n /\ ~(c i = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `b:num->B`]
    INDEPENDENT_FAMILY_LE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[GSYM NOT_LT] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; GSYM CONJ_ASSOC]);;

(* ========================================================================= *)
(* Section 2. The stretch z(t) -> z(t^q) on the Gauss ring of k((t)).        *)
(* ========================================================================= *)

(* The coefficients of the stretched power series u(t^q).                    *)
let POWSER_STRETCH_COEFF = prove
 (`!(k:A ring) q (u:(1->num)->A) n.
        coeff n (\m. if q divides m one then u (\v:1. m one DIV q)
                     else ring_0 k) =
        if q divides n then coeff (n DIV q) u else ring_0 k`,
  REWRITE_TAC[COEFF]);;

(* If z is presented by (x,y) then z(t^q) is presented by the stretched      *)
(* pair (x(t^q),y(t^q)).                                                     *)
let LAURENT_GAUSS_PRESENTATION_QEXPAND = prove
 (`!(k:A ring) w q z x y.
        valuation_subring k w /\ ~(q = 0) /\
        z IN ring_carrier(laurent_field k) /\
        laurent_gauss_presentation (k,w) z (x,y)
        ==> laurent_gauss_presentation (k,w) (laurent_qexpand k q z)
              ((\m. if q divides m one then x (\v:1. m one DIV q)
                    else ring_0 k),
               (\m. if q divides m one then y (\v:1. m one DIV q)
                    else ring_0 k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[laurent_gauss_presentation] THEN
  INTRO_TAC "vs q0 zc xc xw yc yw (@n0. yu) eq" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  SUBGOAL_THEN `ring_0 k IN (w:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:(1->num)->A.
        (!n. coeff n u IN w)
        ==> !n. coeff n (\m. if q divides m one then u (\v:1. m one DIV q)
                             else ring_0 k) IN w`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    REWRITE_TAC[POWSER_STRETCH_COEFF] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `q * n0:num` THEN REWRITE_TAC[POWSER_STRETCH_COEFF] THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `x:(1->num)->A`]
    LAURENT_QEXPAND_LAURENT_EMBED) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `y:(1->num)->A`]
    LAURENT_QEXPAND_LAURENT_EMBED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  REMOVE_THEN "eq" (SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_MUL THEN
  ASM_SIMP_TAC[LRF_EMBED]);;

(* The residue of z(t^q) is the residue of z at t^q, for every z with a      *)
(* presentation (LAURENT_GAUSS_RESIDUE_QEXPAND of                            *)
(* FLT/mg_g6_gauss_cardbase.ml is the case of coefficients in w).            *)
let LAURENT_GAUSS_RESIDUE_QEXPAND_GEN = prove
 (`!(k:A ring) w (kf:C ring) pr q z x y.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(q = 0) /\ z IN ring_carrier(laurent_field k) /\
        laurent_gauss_presentation (k,w) z (x,y)
        ==> laurent_gauss_residue (k,w) (kf,pr) (laurent_qexpand k q z) =
            laurent_qexpand kf q (laurent_gauss_residue (k,w) (kf,pr) z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rm q0 zc pres" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    LAURENT_GAUSS_REDUCTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    VALUATION_RESIDUE_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN
                       ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `q:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`;
                 `x:(1->num)->A`; `y:(1->num)->A`]
    LAURENT_GAUSS_PRESENTATION_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (z:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `laurent_qexpand k q (z:((1->num)->A)#((1->num)->A)->bool)`;
    `\m. if q divides m one then (x:(1->num)->A) (\v:1. m one DIV q)
         else ring_0 k`;
    `\m. if q divides m one then (y:(1->num)->A) (\v:1. m one DIV q)
         else ring_0 k`] LAURENT_GAUSS_RESIDUE_PRESENTATION) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `z:((1->num)->A)#((1->num)->A)->bool`;
    `x:(1->num)->A`; `y:(1->num)->A`] LAURENT_GAUSS_RESIDUE_PRESENTATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "pres" (STRIP_ASSUME_TAC o
    REWRITE_RULE[laurent_gauss_presentation]) THEN
  SUBGOAL_THEN
   `!u:(1->num)->A.
        (pr:A->C) o (\m. if q divides m one then u (\v:1. m one DIV q)
                         else ring_0 k) =
        (\m. if q divides m one then (pr o u) (\v:1. m one DIV q)
             else ring_0 kf)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pr:A->C) o (x:(1->num)->A) IN ring_carrier(powser_ring kf (:1)) /\
    pr o (y:(1->num)->A) IN ring_carrier(powser_ring kf (:1))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `(pr:A->C) o (x:(1->num)->A)`]
    LAURENT_QEXPAND_LAURENT_EMBED) THEN
  MP_TAC(ISPECL [`kf:C ring`; `q:num`; `(pr:A->C) o (y:(1->num)->A)`]
    LAURENT_QEXPAND_LAURENT_EMBED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC LAURENT_QEXPAND_DIV THEN
  ASM_SIMP_TAC[LRF_EMBED] THEN
  MP_TAC(ISPECL
   [`powser_ring (kf:C ring) (:1)`; `laurent_field (kf:C ring)`;
    `laurent_embed (kf:C ring)`; `(pr:A->C) o (y:(1->num)->A)`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_SIMP_TAC[LAURENT_FIELD; CONJUNCT2 POWSER_RING_CLAUSES] THEN
  ASM_SMT_TAC[]);;

(* ========================================================================= *)
(* Section 3. The two fields and their Gauss rings.                          *)
(* ========================================================================= *)

(* The field of X_1(M) over k and the field of the Hecke correspondence are  *)
(* fields of q-expansions.                                                   *)
let G6T_FIELD_EQ = prove
 (`!(k:A ring) (h:real->A) M t.
        field k /\ ring_homomorphism (rational_field,k) h
        ==> x1_function_field_bar k h M =
            qexp_function_field_c k (congruence_subgroup_1 M) /\
            laurent_base_change (rational_field,k) h (x1_function_field M) =
            qexp_function_field_c k (congruence_subgroup_1 M) /\
            laurent_base_change (rational_field,k) h
              (x1x0_function_field_c rational_field M t) =
            qexp_function_field_c k
                (congruence_subgroup_1 M INTER congruence_subgroup_0 t)`,
  SIMP_TAC[x1_function_field_bar; x1_function_field; x1_function_field_c;
           x1x0_function_field_c; LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C]);;

(* The operations of a field of q-expansions are those of k((t)).            *)
let G6T_FIELD_OPS = prove
 (`!(k:A ring) G.
        ring_0 (qexp_function_field_c k G) = ring_0 (laurent_field k) /\
        ring_1 (qexp_function_field_c k G) = ring_1 (laurent_field k) /\
        ring_neg (qexp_function_field_c k G) = ring_neg (laurent_field k) /\
        ring_add (qexp_function_field_c k G) = ring_add (laurent_field k) /\
        ring_mul (qexp_function_field_c k G) = ring_mul (laurent_field k) /\
        ring_sub (qexp_function_field_c k G) = ring_sub (laurent_field k) /\
        ring_pow (qexp_function_field_c k G) = ring_pow (laurent_field k) /\
        ring_carrier (qexp_function_field_c k G) SUBSET
        ring_carrier (laurent_field k) /\
        (field k ==> field (qexp_function_field_c k G))`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C; CONJUNCT2 SUBFIELD_GENERATED;
              RING_SUB_SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
              RING_CARRIER_SUBFIELD_GENERATED_SUBSET] THEN
  SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD]);;

(* F lies in F', the stretch carries F into F', j lies in F, and for q | M   *)
(* so does j(t^q) (it is a function of level q).                             *)
let G6T_FIELD_FACTS = prove
 (`!(k:A ring) M q.
        field k /\ ~(q = 0)
        ==> ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
            SUBSET
            ring_carrier(qexp_function_field_c k
                           (congruence_subgroup_1 M INTER
                            congruence_subgroup_0 (M * q))) /\
            (!z. z IN
             ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
                 ==> laurent_qexpand k q z IN
                     ring_carrier(qexp_function_field_c k
                                    (congruence_subgroup_1 M INTER
                                     congruence_subgroup_0 (M * q)))) /\
            modular_jq k IN
            ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M)) /\
            (q divides M
             ==> laurent_qexpand k q (modular_jq k) IN
                 ring_carrier(qexp_function_field_c k
                              (congruence_subgroup_1 M)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC QEXP_FUNCTION_FIELD_C_MONO THEN REWRITE_TAC[INTER_SUBSET];
    MP_TAC(ISPECL [`k:A ring`; `congruence_subgroup_1 M`;
                   `congruence_subgroup_1 M INTER
                       congruence_subgroup_0 (M * q)`; `q:num`]
      QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; CONGRUENCE_SUBGROUP_1_TRANSLATION]
      THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUBSET_TRANS THEN
        EXISTS_TAC `congruence_subgroup_1 M` THEN
        REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
        X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
        MATCH_MP_TAC GAMMA1_INTER_GAMMA0_STRETCH THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
    MATCH_MP_TAC MODULAR_JQ_IN_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z];
    DISCH_TAC THEN
    MP_TAC(ISPECL
           [`k:A ring`; `congruence_subgroup_0 (M DIV q)`;
            `congruence_subgroup_1 M`; `q:num`]
      QEXP_FUNCTION_FIELD_C_QEXPAND_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; GAMMA0_SUBSET_SL2Z;
                      CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MATCH_MP_TAC GAMMA0_MUL_STRETCH THEN
      SUBGOAL_THEN `M DIV q * q = M` SUBST1_TAC THENL
       [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
      ASM_MESON_TAC[GAMMA1_SUBSET_GAMMA0; SUBSET];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC MODULAR_JQ_IN_QEXP_FUNCTION_FIELD_C THEN
      ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z]]]);;

(* What a base at q gives: the valuation ring, the residue map, the residue  *)
(* characteristic, the uniformizer among the nonunits.                       *)
let G6T_BASE_FACTS = prove
 (`!(k:A ring) w (kf:C ring) pr q.
        gauss_q_base q (k,w) (kf,pr) /\ prime q
        ==> field k /\ valuation_subring k w /\
            DVR(subring_generated k w) /\
            valuation_residue_map (k,w) (kf,pr) /\ field kf /\
            perfect_field kf /\ ~(q = 0) /\
            ring_of_num k q IN w /\
            ring_of_num k q IN valuation_nonunits k w /\
            ring_char kf = q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gauss_q_base] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAUSS_BASE_UNIFORMIZER_NONUNIT) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [gauss_base]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_residue_map]) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `q:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  SUBGOAL_THEN `(pr:A->C) (ring_of_num k q) = ring_0 kf` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[RING_OF_NUM_EQ_0] THEN
  DISCH_TAC THEN UNDISCH_TAC `prime q` THEN REWRITE_TAC[prime] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_char (kf:C ring)` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[RING_CHAR_EQ_1] THEN
  ASM_SMT_TAC[FIELD_IMP_NONTRIVIAL_RING]);;

(* The Gauss ring of a field of q-expansions over a base at q (G6_GV with    *)
(* the uniformizer q).                                                       *)
let G6T_GV = prove
 (`!(k:A ring) w (kf:C ring) pr q G.
        gauss_q_base q (k,w) (kf,pr) /\ G SUBSET group_carrier modular_group
        ==> valuation_subring (qexp_function_field_c k G)
              (laurent_gauss_ring (k,w) (qexp_function_field_c k G)) /\
            valuation_nonunits (qexp_function_field_c k G)
              (laurent_gauss_ring (k,w) (qexp_function_field_c k G)) =
            {ring_mul (qexp_function_field_c k G)
                      (laurent_const k (ring_of_num k q)) z | z |
             z IN laurent_gauss_ring (k,w) (qexp_function_field_c k G)} /\
            ring_homomorphism
             (subring_generated (qexp_function_field_c k G)
                (laurent_gauss_ring (k,w) (qexp_function_field_c k G)),
              laurent_field kf)
             (laurent_gauss_residue (k,w) (kf,pr)) /\
            (!z. z IN laurent_gauss_ring (k,w) (qexp_function_field_c k G)
                 ==> (laurent_gauss_residue (k,w) (kf,pr) z =
                      ring_0 (laurent_field kf) <=>
                      z IN valuation_nonunits (qexp_function_field_c k G)
                             (laurent_gauss_ring (k,w)
                               (qexp_function_field_c k G))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gauss_q_base] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) q`;
                 `kf:C ring`; `pr:A->C`; `G:mat2->bool`] G6_GV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The stretch makes F' a finite extension of F of degree q when q | M.      *)
let G6T_BETA_EXTENSION = prove
 (`!(k:A ring) (h:real->A) M q.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        prime q /\ q divides M
        ==> finite_extension
             (qexp_function_field_c k (congruence_subgroup_1 M),
              qexp_function_field_c k
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * q)))
             (laurent_qexpand k q) /\
            extension_degree
             (qexp_function_field_c k (congruence_subgroup_1 M),
              qexp_function_field_c k
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * q)))
             (laurent_qexpand k q) = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_one_defined M q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[HECKE_BETA_ONE_DEFINED_OF_NE_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_beta_one_bar (k:A ring) M q = laurent_qexpand k q`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; hecke_beta_one_bar; hecke_beta_one_bar_of;
                    hecke_beta_one_bar_ring_hom_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
    FINRANK_ALONG_HECKE_BETA_ONE_BAR) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
    HECKE_INPUTS_ONE_ALONG_FIELD) THEN
  ASM_REWRITE_TAC[hecke_inputs_one_along] THEN
  ASM_SIMP_TAC[G6T_FIELD_EQ] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Section 4. Sums and powers of presented series; the dependence argument.  *)
(* ========================================================================= *)

(* A finite sum of presented Laurent series is presented, and its residue    *)
(* is the sum of the residues.                                               *)
let LAURENT_GAUSS_RESIDUE_SUM = prove
 (`!(k:A ring) w (kf:C ring) pr
    (f:num->((1->num)->A)#((1->num)->A)->bool) n.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        (!i. i < n
             ==> f i IN ring_carrier(laurent_field k) /\
                 ?x y. laurent_gauss_presentation (k,w) (f i) (x,y))
        ==> (?x y. laurent_gauss_presentation (k,w)
                     (ring_sum (laurent_field k) {i | i < n} f) (x,y)) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_sum (laurent_field k) {i | i < n} f) =
            ring_sum (laurent_field kf) {i | i < n}
              (\i. laurent_gauss_residue (k,w) (kf,pr) (f i))`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_0] THEN
    ASM_MESON_TAC[LAURENT_GAUSS_PRESENTATION_0];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ih") THEN INTRO_TAC "vs rm fc" THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "fc" MATCH_MP_TAC THEN UNDISCH_TAC `i < n:num` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `xs:(1->num)->A` (X_CHOOSE_TAC `ys:(1->num)->A`))
   ASSUME_TAC) THEN
  USE_THEN "fc" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[ARITH_RULE `n < SUC n`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xn:(1->num)->A` (X_CHOOSE_TAC `yn:(1->num)->A`))) THEN
  ABBREV_TAC
   `s = ring_sum (laurent_field k) {i | i < n}
          (f:num->((1->num)->A)#((1->num)->A)->bool)` THEN
  SUBGOAL_THEN `s IN ring_carrier(laurent_field (k:A ring))` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `(f:num->((1->num)->A)#((1->num)->A)->bool) n`;
    `xn:(1->num)->A`; `yn:(1->num)->A`] LAURENT_GAUSS_RESIDUE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG_LT] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`poly_add k (poly_mul k (xs:(1->num)->A) yn) (poly_mul k xn ys)`;
      `poly_mul k (ys:(1->num)->A) yn`] THEN
    MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_ADD THEN
    MAP_EVERY EXISTS_TAC [`kf:C ring`; `pr:A->C`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `s:((1->num)->A)#((1->num)->A)->bool`;
      `xs:(1->num)->A`; `ys:(1->num)->A`;
      `(f:num->((1->num)->A)#((1->num)->A)->bool) n`;
      `xn:(1->num)->A`; `yn:(1->num)->A`] LAURENT_GAUSS_RESIDUE_ADD) THEN
    ASM_REWRITE_TAC[]]);;

(* A power of a presented Laurent series is presented, and its residue is    *)
(* the power of the residue (LAURENT_GAUSS_RESIDUE_POW of                    *)
(* FLT/mg_g6_dict_level.ml is the statement in a subfield).                  *)
let LAURENT_GAUSS_RESIDUE_POW_GEN = prove
 (`!(k:A ring) w (kf:C ring) pr z n.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        z IN ring_carrier(laurent_field k) /\
        (?x y. laurent_gauss_presentation (k,w) z (x,y))
        ==> (?x y. laurent_gauss_presentation (k,w)
                     (ring_pow (laurent_field k) z n) (x,y)) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_pow (laurent_field k) z n) =
            ring_pow (laurent_field kf)
              (laurent_gauss_residue (k,w) (kf,pr) z) n`,
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ring_pow] THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_1] THEN
    ASM_MESON_TAC[LAURENT_GAUSS_PRESENTATION_1];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o C MP th) THEN STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `xn:(1->num)->A` (X_CHOOSE_TAC `yn:(1->num)->A`))
   ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field k) z n IN ring_carrier(laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`poly_mul k (x:(1->num)->A) xn`; `poly_mul k (y:(1->num)->A) yn`] THEN
    MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_MUL THEN
    MAP_EVERY EXISTS_TAC [`kf:C ring`; `pr:A->C`] THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `z:((1->num)->A)#((1->num)->A)->bool`;
      `x:(1->num)->A`; `y:(1->num)->A`;
      `ring_pow (laurent_field k) (z:((1->num)->A)#((1->num)->A)->bool) n`;
      `xn:(1->num)->A`; `yn:(1->num)->A`] LAURENT_GAUSS_RESIDUE_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* For presented series x and c_i, i < n, the sum of the c_i(t^q) x^i is     *)
(* presented, and its residue is the sum of the same expressions in the      *)
(* residues.                                                                 *)
let LAURENT_GAUSS_STRETCH_POWERS_SUM = prove
 (`!(k:A ring) w (kf:C ring) pr q x
    (c:num->((1->num)->A)#((1->num)->A)->bool) n.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(q = 0) /\ x IN ring_carrier(laurent_field k) /\
        (?xx xy. laurent_gauss_presentation (k,w) x (xx,xy)) /\
        (!i. i < n
             ==> c i IN ring_carrier(laurent_field k) /\
                 ?cx cy. laurent_gauss_presentation (k,w) (c i) (cx,cy))
        ==> (?sx sy. laurent_gauss_presentation (k,w)
               (ring_sum (laurent_field k) {i | i < n}
                 (\i. ring_mul (laurent_field k) (laurent_qexpand k q (c i))
                               (ring_pow (laurent_field k) x i))) (sx,sy)) /\
            laurent_gauss_residue (k,w) (kf,pr)
              (ring_sum (laurent_field k) {i | i < n}
                 (\i. ring_mul (laurent_field k) (laurent_qexpand k q (c i))
                               (ring_pow (laurent_field k) x i))) =
            ring_sum (laurent_field kf) {i | i < n}
              (\i. ring_mul (laurent_field kf)
                     (laurent_qexpand kf q
                        (laurent_gauss_residue (k,w) (kf,pr) (c i)))
                     (ring_pow (laurent_field kf)
                        (laurent_gauss_residue (k,w) (kf,pr) x) i))`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rm q0 xc (@xx xy. xp) cc" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_mul (laurent_field k)
              (laurent_qexpand k q
                 ((c:num->((1->num)->A)#((1->num)->A)->bool) i))
              (ring_pow (laurent_field k) x i) IN
            ring_carrier(laurent_field k) /\
            (?tx ty. laurent_gauss_presentation (k,w)
                      (ring_mul (laurent_field k)
                         (laurent_qexpand k q (c i))
                         (ring_pow (laurent_field k) x i)) (tx,ty)) /\
            laurent_gauss_residue (k,w) (kf:C ring,pr)
              (ring_mul (laurent_field k) (laurent_qexpand k q (c i))
                        (ring_pow (laurent_field k) x i)) =
            ring_mul (laurent_field kf)
              (laurent_qexpand kf q
                 (laurent_gauss_residue (k,w) (kf,pr) (c i)))
              (ring_pow (laurent_field kf)
                 (laurent_gauss_residue (k,w) (kf,pr) x) i)`
  (LABEL_TAC "tm") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "cc" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `cx:(1->num)->A` (X_CHOOSE_TAC `cy:(1->num)->A`))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
      `x:((1->num)->A)#((1->num)->A)->bool`; `i:num`]
      LAURENT_GAUSS_RESIDUE_POW_GEN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `px:(1->num)->A` (X_CHOOSE_TAC `py:(1->num)->A`))
     ASSUME_TAC) THEN
    SUBGOAL_THEN
     `?sx sy. laurent_gauss_presentation (k,w)
               (laurent_qexpand k q
                  ((c:num->((1->num)->A)#((1->num)->A)->bool) i)) (sx,sy)`
     (X_CHOOSE_THEN `sx:(1->num)->A` (X_CHOOSE_TAC `sy:(1->num)->A`))
    THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `w:A->bool`; `q:num`;
        `(c:num->((1->num)->A)#((1->num)->A)->bool) i`;
        `cx:(1->num)->A`; `cy:(1->num)->A`]
        LAURENT_GAUSS_PRESENTATION_QEXPAND) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        let l = rand(concl th) in
        MAP_EVERY EXISTS_TAC [rand(rator l); rand l] THEN ACCEPT_TAC th);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
      `(c:num->((1->num)->A)#((1->num)->A)->bool) i`;
      `cx:(1->num)->A`; `cy:(1->num)->A`]
      LAURENT_GAUSS_RESIDUE_QEXPAND_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `laurent_qexpand k q
        ((c:num->((1->num)->A)#((1->num)->A)->bool) i) IN
      ring_carrier(laurent_field k) /\
      ring_pow (laurent_field k) x i IN ring_carrier(laurent_field k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[LAURENT_QEXPAND; RING_POW]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`poly_mul k (sx:(1->num)->A) px`;
        `poly_mul k (sy:(1->num)->A) py`] THEN
      MATCH_MP_TAC LAURENT_GAUSS_PRESENTATION_MUL THEN
      MAP_EVERY EXISTS_TAC [`kf:C ring`; `pr:A->C`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
        `laurent_qexpand k q
           ((c:num->((1->num)->A)#((1->num)->A)->bool) i)`;
        `sx:(1->num)->A`; `sy:(1->num)->A`;
        `ring_pow (laurent_field k)
           (x:((1->num)->A)#((1->num)->A)->bool) i`;
        `px:(1->num)->A`; `py:(1->num)->A`] LAURENT_GAUSS_RESIDUE_MUL) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `\i. ring_mul (laurent_field k)
           (laurent_qexpand k q
              ((c:num->((1->num)->A)#((1->num)->A)->bool) i))
           (ring_pow (laurent_field k) x i)`; `n:num`]
    LAURENT_GAUSS_RESIDUE_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* For a presented series x whose residue has order 1 or -1 and presented    *)
(* series c_i, i < q: if the sum of the c_i(t^q) x^i has residue 0 then      *)
(* every c_i has residue 0.                                                  *)
let LAURENT_GAUSS_STRETCH_POWERS_INDEPENDENT = prove
 (`!(k:A ring) w (kf:C ring) pr q x
    (c:num->((1->num)->A)#((1->num)->A)->bool).
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(q = 0) /\ x IN ring_carrier(laurent_field k) /\
        (?xx xy. laurent_gauss_presentation (k,w) x (xx,xy)) /\
        (laurent_ord kf (laurent_gauss_residue (k,w) (kf,pr) x) = &1 \/
         laurent_ord kf (laurent_gauss_residue (k,w) (kf,pr) x) = -- &1) /\
        ~(laurent_gauss_residue (k,w) (kf,pr) x = ring_0(laurent_field kf)) /\
        (!i. i < q
             ==> c i IN ring_carrier(laurent_field k) /\
                 ?cx cy. laurent_gauss_presentation (k,w) (c i) (cx,cy)) /\
        laurent_gauss_residue (k,w) (kf,pr)
          (ring_sum (laurent_field k) {i | i < q}
            (\i. ring_mul (laurent_field k) (laurent_qexpand k q (c i))
                          (ring_pow (laurent_field k) x i))) =
        ring_0(laurent_field kf)
        ==> !i. i < q
                ==> laurent_gauss_residue (k,w) (kf,pr) (c i) =
                    ring_0(laurent_field kf)`,
  REPEAT GEN_TAC THEN INTRO_TAC "vs rm q0 xc xp xo xn cc sm" THEN
  SUBGOAL_THEN `field (kf:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_residue_map]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `c:num->((1->num)->A)#((1->num)->A)->bool`; `q:num`]
    LAURENT_GAUSS_STRETCH_POWERS_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `q:num`;
    `laurent_gauss_residue (k,w) (kf:C ring,pr)
       (x:((1->num)->A)#((1->num)->A)->bool)`;
    `\i. laurent_gauss_residue (k,w) (kf:C ring,pr)
           ((c:num->((1->num)->A)#((1->num)->A)->bool) i)`]
    LAURENT_QEXPAND_POWERS_INDEPENDENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[LAURENT_GAUSS_RESIDUE_IN_CARRIER]);;

(* (u e) v = e (u v) in a commutative ring.                                  *)
let RING_MUL_SWAP_INNER = prove
 (`!r u e v:A.
        u IN ring_carrier r /\ e IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_mul r (ring_mul r u e) v = ring_mul r e (ring_mul r u v)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* Sums in a field of q-expansions are sums in k((t)).                       *)
let G6T_FIELD_SUM = prove
 (`!(k:A ring) G t (g:K->((1->num)->A)#((1->num)->A)->bool).
        FINITE t /\
        (!i. i IN t ==> g i IN ring_carrier(qexp_function_field_c k G))
        ==> ring_sum (qexp_function_field_c k G) t g =
            ring_sum (laurent_field k) t g`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC RING_SUM_SUBFIELD_GENERATED);;

(* Every q + 1 elements b_i of F' satisfy a relation with coefficients       *)
(* a_i(t^q), the a_i in the Gauss ring of F and one of them equal to 1: the  *)
(* degree of F' over the image of the stretch is q, and a relation can be    *)
(* divided by a coefficient of least value.                                  *)
let G6T_NORMALIZED_RELATION = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q
    (b:num->((1->num)->A)#((1->num)->A)->bool).
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\
        (!i. i < q + 1
             ==> b i IN ring_carrier
                         (qexp_function_field_c k
                            (congruence_subgroup_1 M INTER
                             congruence_subgroup_0 (M * q))))
        ==> ?a m. m < q + 1 /\
                  (!i. i < q + 1
                       ==> a i IN laurent_gauss_ring (k,w)
                                    (qexp_function_field_c k
                                     (congruence_subgroup_1 M))) /\
                  a m = ring_1 (laurent_field k) /\
                  ring_sum (laurent_field k) {i | i < q + 1}
                    (\i. ring_mul (laurent_field k)
                           (laurent_qexpand k q (a i)) (b i)) =
                  ring_0 (laurent_field k)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm bc" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `q:num`]
    G6T_BETA_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "beta" o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(!z. z IN
     ring_carrier (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
         ==> z IN ring_carrier (laurent_field k)) /\
    (!z. z IN ring_carrier (qexp_function_field_c (k:A ring)
                              (congruence_subgroup_1 M INTER
                               congruence_subgroup_0 (M * q)))
         ==> z IN ring_carrier (laurent_field k)) /\
    field (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[G6T_FIELD_OPS] THEN MESON_TAC[G6T_FIELD_OPS; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_qexpand (k:A ring) q`;
    `qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `qexp_function_field_c (k:A ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `q + 1`; `b:num->((1->num)->A)#((1->num)->A)->bool`]
    FINITE_EXTENSION_FAMILY_DEPENDENT) THEN
  ASM_REWRITE_TAC[ARITH_RULE `q < q + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->((1->num)->A)#((1->num)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "cc")
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "nz")))) THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `laurent_gauss_ring (k:A ring,w)
        (qexp_function_field_c k (congruence_subgroup_1 M))`;
    `c:num->((1->num)->A)#((1->num)->A)->bool`; `q + 1`]
    VALUATION_SUBRING_FAMILY_SCALE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(c:num->((1->num)->A)#((1->num)->A)->bool) m IN
    ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `(c:num->((1->num)->A)#((1->num)->A)->bool) m`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_div; G6T_FIELD_OPS]) THEN
  ABBREV_TAC
   `u = ring_inv (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
          ((c:num->((1->num)->A)#((1->num)->A)->bool) m)` THEN
  SUBGOAL_THEN
   `u IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < q + 1
        ==> (c:num->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier(laurent_field k) /\
            (b:num->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier(laurent_field k) /\
            laurent_qexpand k q (c i) IN ring_carrier(laurent_field k) /\
            laurent_qexpand k q (c i) IN
            ring_carrier (qexp_function_field_c k
                            (congruence_subgroup_1 M INTER
                             congruence_subgroup_0 (M * q)))`
  (LABEL_TAC "mem") THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `u IN ring_carrier(laurent_field (k:A ring)) /\
    laurent_qexpand k q u IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`\i. ring_mul (laurent_field k)
           ((c:num->((1->num)->A)#((1->num)->A)->bool) i) u`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sum (laurent_field k) {i | i < q + 1}
      (\i. ring_mul (laurent_field k)
             (laurent_qexpand k q
                (ring_mul (laurent_field k)
                   ((c:num->((1->num)->A)#((1->num)->A)->bool) i) u))
             (b i)) =
    ring_sum (laurent_field k) {i | i < q + 1}
      (\i. ring_mul (laurent_field k) (laurent_qexpand k q u)
             (ring_mul (laurent_field k) (laurent_qexpand k q (c i)) (b i)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND_MUL] THEN
    MATCH_MP_TAC RING_MUL_SWAP_INNER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `\i. ring_mul (laurent_field k)
           (laurent_qexpand k q
              ((c:num->((1->num)->A)#((1->num)->A)->bool) i)) (b i)`;
    `laurent_qexpand k q (u:((1->num)->A)#((1->num)->A)->bool)`;
    `{i:num | i < q + 1}`] RING_SUM_LMUL) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum (laurent_field k) {i | i < q + 1}
      (\i. ring_mul (laurent_field k)
             (laurent_qexpand k q
                ((c:num->((1->num)->A)#((1->num)->A)->bool) i)) (b i)) =
    ring_0 (laurent_field k)`
  SUBST1_TAC THENL
   [REMOVE_THEN "rel" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC G6T_FIELD_SUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring)
      (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
      `laurent_qexpand k q
         ((c:num->((1->num)->A)#((1->num)->A)->bool) i)`;
      `(b:num->((1->num)->A)#((1->num)->A)->bool) i`] RING_MUL) THEN
    REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO]]);;

(* ========================================================================= *)
(* Section 5. The Gauss ring of F' along the inclusion and the stretch.      *)
(* ========================================================================= *)

(* The Gauss ring of F' meets F in the Gauss ring of F.                      *)
let G6T_GAUSS_ALPHA = prove
 (`!(k:A ring) w M q z.
        field k /\ ~(q = 0) /\
        z IN ring_carrier(qexp_function_field_c k (congruence_subgroup_1 M))
        ==> (z IN laurent_gauss_ring (k,w)
                    (qexp_function_field_c k
                       (congruence_subgroup_1 M INTER
                        congruence_subgroup_0 (M * q))) <=>
             z IN laurent_gauss_ring (k,w)
                    (qexp_function_field_c k (congruence_subgroup_1 M)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]);;

(* The stretch carries the Gauss ring of F into the Gauss ring of F'.        *)
let G6T_GAUSS_BETA_IMP = prove
 (`!(k:A ring) w M q z.
        valuation_subring k w /\ ~(q = 0) /\
        z IN
            laurent_gauss_ring (k,w)
                (qexp_function_field_c k (congruence_subgroup_1 M))
        ==> laurent_qexpand k q z IN
            laurent_gauss_ring (k,w)
              (qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:(1->num)->A` (X_CHOOSE_TAC `y:(1->num)->A`))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `q:num`;
                 `z:((1->num)->A)#((1->num)->A)->bool`;
                 `x:(1->num)->A`; `y:(1->num)->A`]
    LAURENT_GAUSS_PRESENTATION_QEXPAND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[G6T_FIELD_OPS; SUBSET]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let l = rand(concl th) in
    MAP_EVERY EXISTS_TAC [rand(rator l); rand l] THEN ACCEPT_TAC th));;

(* The Gauss ring of fn lies in fn.                                          *)
let LAURENT_GAUSS_RING_IN_CARRIER = prove
 (`!(k:A ring) w fn z.
        z IN laurent_gauss_ring (k,w) fn ==> z IN ring_carrier fn`,
  SIMP_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM]);;

(* The residue of z(t^q) is the residue of z at t^q on the Gauss ring.       *)
let G6T_GAUSS_RESIDUE_BETA = prove
 (`!(k:A ring) w (kf:C ring) pr G q z.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(q = 0) /\
        z IN laurent_gauss_ring (k,w) (qexp_function_field_c k G)
        ==> laurent_gauss_residue (k,w) (kf,pr) (laurent_qexpand k q z) =
            laurent_qexpand kf q (laurent_gauss_residue (k,w) (kf,pr) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC LAURENT_GAUSS_RESIDUE_QEXPAND_GEN THEN
  MAP_EVERY EXISTS_TAC [`x:(1->num)->A`; `y:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[G6T_FIELD_OPS; SUBSET]);;

(* An element of the Gauss ring of a field of q-expansions is a presented    *)
(* series of k((t)).                                                         *)
let G6T_GAUSS_RING_PRESENTED = prove
 (`!(k:A ring) w G z.
        z IN laurent_gauss_ring (k,w) (qexp_function_field_c k G)
        ==> z IN ring_carrier (qexp_function_field_c k G) /\
            z IN ring_carrier (laurent_field k) /\
            ?zx zy. laurent_gauss_presentation (k,w) z (zx,zy)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[G6T_FIELD_OPS; SUBSET]; ASM_MESON_TAC[]]);;

(* The relation in the form used twice below. For x in the Gauss ring of F'  *)
(* with a residue of order 1 or -1 and rho, y in F' there are a_0, .., a_q   *)
(* in the Gauss ring of F with                                               *)
(*    rho * (sum of a_i(t^q) x^i, i < q) + a_q(t^q) y = 0                    *)
(* such that the residues of a_q and of the sum do not both vanish.          *)
let G6T_RELATION_RESIDUES = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q x rho y.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\
        x IN laurent_gauss_ring (k,w)
               (qexp_function_field_c k
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
                    /\
        (laurent_ord kf (laurent_gauss_residue (k,w) (kf,pr) x) = &1 \/
         laurent_ord kf (laurent_gauss_residue (k,w) (kf,pr) x) = -- &1) /\
        ~(laurent_gauss_residue (k,w) (kf,pr) x = ring_0(laurent_field kf)) /\
        rho IN ring_carrier
                (qexp_function_field_c k
                 (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
                     /\
        y IN ring_carrier
              (qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
        ==> ?a. (!i. i < q + 1
                     ==> a i IN laurent_gauss_ring (k,w)
                                  (qexp_function_field_c k
                                   (congruence_subgroup_1 M))) /\
                ring_add (laurent_field k)
                  (ring_mul (laurent_field k) rho
                     (ring_sum (laurent_field k) {i | i < q}
                        (\i. ring_mul (laurent_field k)
                               (laurent_qexpand k q (a i))
                               (ring_pow (laurent_field k) x i))))
                  (ring_mul (laurent_field k) (laurent_qexpand k q (a q)) y) =
                ring_0 (laurent_field k) /\
                ~(laurent_gauss_residue (k,w) (kf,pr) (a q) =
                  ring_0(laurent_field kf) /\
                  laurent_gauss_residue (k,w) (kf,pr)
                    (ring_sum (laurent_field k) {i | i < q}
                       (\i. ring_mul (laurent_field k)
                              (laurent_qexpand k q (a i))
                              (ring_pow (laurent_field k) x i))) =
                  ring_0(laurent_field kf))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm xw xo xn rc yc" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * q)`;
                 `x:((1->num)->A)#((1->num)->A)->bool`]
    G6T_GAUSS_RING_PRESENTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xp"))) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier (qexp_function_field_c (k:A ring)
                             (congruence_subgroup_1 M INTER
                              congruence_subgroup_0 (M * q)))
        ==> z IN ring_carrier (laurent_field k)`
  (LABEL_TAC "sub2") THENL [MESON_TAC[G6T_FIELD_OPS; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`;
    `\i. if i < q
         then ring_mul (laurent_field k) rho
                (ring_pow (laurent_field k)
                   (x:((1->num)->A)#((1->num)->A)->bool) i)
         else (y:((1->num)->A)#((1->num)->A)->bool)`]
    G6T_NORMALIZED_RELATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring)
      (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
      `rho:((1->num)->A)#((1->num)->A)->bool`;
      `ring_pow (qexp_function_field_c (k:A ring)
                   (congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * q))) x i`] RING_MUL) THEN
    REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring)
      (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
      `x:((1->num)->A)#((1->num)->A)->bool`; `i:num`] RING_POW) THEN
    REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->((1->num)->A)#((1->num)->A)->bool`
   (X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "aw")
       (CONJUNCTS_THEN2 (LABEL_TAC "am") (LABEL_TAC "rel")))))) THEN
  EXISTS_TAC `a:num->((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. i < q + 1
        ==> (a:num->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier(laurent_field k) /\
            (?cx cy. laurent_gauss_presentation (k,w) (a i) (cx,cy)) /\
            laurent_qexpand k q (a i) IN ring_carrier(laurent_field k)`
  (LABEL_TAC "ap") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M`;
                   `(a:num->((1->num)->A)#((1->num)->A)->bool) i`]
      G6T_GAUSS_RING_PRESENTED) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. ring_pow (laurent_field k)
           (x:((1->num)->A)#((1->num)->A)->bool) i IN
         ring_carrier(laurent_field k)) /\
    rho IN ring_carrier(laurent_field (k:A ring)) /\
    y IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "rel" MP_TAC THEN
    REWRITE_TAC[GSYM ADD1; RING_SUM_CLAUSES_NUMSEG_LT; LT_REFL] THEN
    SUBGOAL_THEN
     `ring_mul (laurent_field k)
        (laurent_qexpand k q
           ((a:num->((1->num)->A)#((1->num)->A)->bool) q)) y IN
      ring_carrier(laurent_field k)`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[ARITH_RULE `q < q + 1`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum (laurent_field k) {i | i < q}
        (\i. ring_mul (laurent_field k)
               (laurent_qexpand k q
                  ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
               (if i < q
                then ring_mul (laurent_field k) rho
                       (ring_pow (laurent_field k) x i)
                else y)) =
      ring_mul (laurent_field k) rho
        (ring_sum (laurent_field k) {i | i < q}
           (\i. ring_mul (laurent_field k) (laurent_qexpand k q (a i))
                         (ring_pow (laurent_field k) x i)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
       `ring_sum (laurent_field k) {i | i < q}
          (\i. ring_mul (laurent_field k) rho
                 (ring_mul (laurent_field k)
                    (laurent_qexpand k q
                       ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
                    (ring_pow (laurent_field k) x i)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MUL_LEFT_COMM THEN
        ASM_SIMP_TAC[ARITH_RULE `i < q ==> i < q + 1`];
        MP_TAC(ISPECL
         [`laurent_field (k:A ring)`;
          `\i. ring_mul (laurent_field k)
                 (laurent_qexpand k q
                    ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
                 (ring_pow (laurent_field k) x i)`;
          `rho:((1->num)->A)#((1->num)->A)->bool`;
          `{i:num | i < q}`] RING_SUM_LMUL) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; ARITH_RULE `i < q ==> i < q + 1`]];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `a:num->((1->num)->A)#((1->num)->A)->bool`]
    LAURENT_GAUSS_STRETCH_POWERS_INDEPENDENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ap" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `i < q:num` THEN ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (k,w) (kf:C ring,pr)
      ((a:num->((1->num)->A)#((1->num)->A)->bool) m) =
    ring_0 (laurent_field kf)`
  MP_TAC THENL
   [ASM_CASES_TAC `m:num = q` THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `m < q + 1` THEN UNDISCH_TAC `~(m:num = q)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_1] THEN
  ASM_SMT_TAC[FIELD_NONTRIVIAL; LAURENT_FIELD]);;

(* A field of q-expansions is closed under the inverse of k((t)).            *)
let G6T_FIELD_INV = prove
 (`!(k:A ring) G z.
        field k /\ z IN ring_carrier (qexp_function_field_c k G)
        ==> ring_inv (laurent_field k) z IN
            ring_carrier (qexp_function_field_c k G)`,
  REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; LAURENT_FIELD]);;

(* The solution of s + e z = 0 in a field.                                   *)
let FIELD_SOLVE_ADD_MUL_EQ_0 = prove
 (`!f s e z:A.
        field f /\ s IN ring_carrier f /\ e IN ring_carrier f /\
        z IN ring_carrier f /\ ~(e = ring_0 f) /\
        ring_add f s (ring_mul f e z) = ring_0 f
        ==> z = ring_mul f (ring_inv f e) (ring_neg f s)`,
  FIELD_TAC);;

(* The field Ig of X_1(M) over the residue field: it holds the residues of   *)
(* the Gauss ring of F (G6_IG) and the constants, it is stable under the     *)
(* stretch by q (the q-th powers), and it holds j.                           *)
let G6T_IGUSA_FACTS = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
        5 <= M DIV q
        ==> (!u. u IN laurent_gauss_ring (k,w)
                        (qexp_function_field_c k (congruence_subgroup_1 M))
                 ==> laurent_gauss_residue (k,w) (kf,pr) u IN
                     ring_carrier
                         (qexp_function_field_c kf (congruence_subgroup_1 M)))
                             /\
            (!a. a IN ring_carrier kf
                 ==> laurent_const kf a IN
                     ring_carrier
                         (qexp_function_field_c kf (congruence_subgroup_1 M)))
                             /\
            (!v. v IN
             ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))
                 ==> laurent_qexpand kf q v IN
                     ring_carrier
                         (qexp_function_field_c kf (congruence_subgroup_1 M)))
                             /\
            modular_jq kf IN
            ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm q2 n5" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`;
                   `pr:A->C`; `M:num`; `q:num`] G6_IG) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[G6T_FIELD_EQ] THEN REWRITE_TAC[x1_function_field_c] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    X_GEN_TAC `u:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M`;
                     `u:((1->num)->A)#((1->num)->A)->bool`]
        G6T_GAUSS_RING_PRESENTED) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[LAURENT_GAUSS_RESIDUE_IN_CARRIER];
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
    MP_TAC(ISPECL [`kf:C ring`; `congruence_subgroup_1 M`; `q:num`]
      QEXP_FUNCTION_FIELD_C_QEXPAND_IMAGE_POW) THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE] THEN DISCH_TAC THEN
    X_GEN_TAC `v:((1->num)->C)#((1->num)->C)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `laurent_qexpand kf q (v:((1->num)->C)#((1->num)->C)->bool)`) THEN
    MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->C)#((1->num)->C)->bool`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
    ASM_SIMP_TAC[RING_POW];
    MATCH_MP_TAC MODULAR_JQ_IN_QEXP_FUNCTION_FIELD_C THEN
    ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z]]);;

(* The residue of every element z of the Gauss ring of F' lies in Ig: by     *)
(* the relation sum a_i(t^q) j^i + a_q(t^q) z = 0 the residue of a_q is not  *)
(* 0, and the residue of z is the quotient of two elements of Ig.            *)
let G6T_RESIDUE_IN_IGUSA = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q z.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
        5 <= M DIV q /\
        z IN laurent_gauss_ring (k,w)
               (qexp_function_field_c k
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
        ==> laurent_gauss_residue (k,w) (kf,pr) z IN
            ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm q2 n5 zw" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`;
                 `pr:A->C`; `M:num`; `q:num`] G6T_IGUSA_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "i2") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "i3") (LABEL_TAC "i4")))) THEN
  SUBGOAL_THEN
   `!y. y IN
       ring_carrier
           (qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M))
        ==> y IN ring_carrier (laurent_field kf)`
  (LABEL_TAC "subi") THENL [MESON_TAC[G6T_FIELD_OPS; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    LAURENT_GAUSS_RESIDUE_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "jp") (LABEL_TAC "jr"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[SUBSET] (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `modular_jq k IN
    laurent_gauss_ring (k:A ring,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) /\
    modular_jq k IN ring_carrier(laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MODULAR_JQ];
    ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_ORD_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * q)`;
                 `z:((1->num)->A)#((1->num)->A)->bool`]
    G6T_GAUSS_RING_PRESENTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `zx:(1->num)->A` (X_CHOOSE_TAC `zy:(1->num)->A`)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `z:((1->num)->A)#((1->num)->A)->bool`;
    `zx:(1->num)->A`; `zy:(1->num)->A`] LAURENT_GAUSS_RESIDUE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`; `modular_jq (k:A ring)`;
    `ring_1 (laurent_field (k:A ring))`;
    `z:((1->num)->A)#((1->num)->A)->bool`] G6T_RELATION_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC
     `qexp_function_field_c (k:A ring)
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
     RING_1) THEN
    REWRITE_TAC[G6T_FIELD_OPS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->((1->num)->A)#((1->num)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "aw")
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "nn")))) THEN
  ABBREV_TAC
   `sm = ring_sum (laurent_field k) {i | i < q}
           (\i. ring_mul (laurent_field k)
                  (laurent_qexpand k q
                     ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
                  (ring_pow (laurent_field k) (modular_jq k) i))` THEN
  SUBGOAL_THEN
   `!i. i < q + 1
        ==> (a:num->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier(laurent_field k) /\
            (?cx cy. laurent_gauss_presentation (k,w) (a i) (cx,cy)) /\
            laurent_gauss_residue (k,w) (kf:C ring,pr) (a i) IN
            ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))`
  (LABEL_TAC "ap") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M`;
                   `(a:num->((1->num)->A)#((1->num)->A)->bool) i`]
      G6T_GAUSS_RING_PRESENTED) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `modular_jq (k:A ring)`;
    `a:num->((1->num)->A)#((1->num)->A)->bool`; `q:num`]
    LAURENT_GAUSS_STRETCH_POWERS_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ap" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `i < q:num` THEN ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ss = ring_sum (laurent_field kf) {i | i < q}
           (\i. ring_mul (laurent_field kf)
                  (laurent_qexpand kf q
                     (laurent_gauss_residue (k,w) (kf:C ring,pr)
                        ((a:num->((1->num)->A)#((1->num)->A)->bool) i)))
                  (ring_pow (laurent_field kf) (modular_jq kf) i))` THEN
  SUBGOAL_THEN
   `ss IN
       ring_carrier
           (qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN
    MP_TAC(ISPECL
     [`kf:C ring`; `congruence_subgroup_1 M`; `{i:num | i < q}`;
      `\i. ring_mul (laurent_field kf)
             (laurent_qexpand kf q
                (laurent_gauss_residue (k,w) (kf:C ring,pr)
                   ((a:num->((1->num)->A)#((1->num)->A)->bool) i)))
             (ring_pow (laurent_field kf) (modular_jq kf) i)`]
      G6T_FIELD_SUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M)`;
        `laurent_qexpand kf q
           (laurent_gauss_residue (k,w) (kf:C ring,pr)
              ((a:num->((1->num)->A)#((1->num)->A)->bool) i))`;
        `ring_pow (qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M))
           (modular_jq kf) i`] RING_MUL) THEN
      REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "i3" MATCH_MP_TAC THEN
        USE_THEN "ap" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL [UNDISCH_TAC `i < q:num` THEN ARITH_TAC; SIMP_TAC[]];
        MP_TAC(ISPECL
         [`qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M)`;
          `modular_jq (kf:C ring)`; `i:num`] RING_POW) THEN
        REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `sx:(1->num)->A` (X_CHOOSE_TAC `sy:(1->num)->A`))
   ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(a:num->((1->num)->A)#((1->num)->A)->bool) q IN
    ring_carrier(laurent_field k) /\
    (?cx cy. laurent_gauss_presentation (k,w) (a q) (cx,cy)) /\
    laurent_gauss_residue (k,w) (kf:C ring,pr) (a q) IN
    ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ap" (MP_TAC o SPEC `q:num`) THEN
    REWRITE_TAC[ARITH_RULE `q < q + 1`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (k,w) (kf:C ring,pr)
      ((a:num->((1->num)->A)#((1->num)->A)->bool) q) IN
    ring_carrier (laurent_field kf) /\
    laurent_qexpand kf q
      (laurent_gauss_residue (k,w) (kf:C ring,pr)
         ((a:num->((1->num)->A)#((1->num)->A)->bool) q)) IN
    ring_carrier (qexp_function_field_c kf (congruence_subgroup_1 M)) /\
    laurent_qexpand kf q
      (laurent_gauss_residue (k,w) (kf:C ring,pr)
         ((a:num->((1->num)->A)#((1->num)->A)->bool) q)) IN
    ring_carrier (laurent_field kf) /\
    ss IN ring_carrier (laurent_field (kf:C ring)) /\
    laurent_qexpand k q
      ((a:num->((1->num)->A)#((1->num)->A)->bool) q) IN
    ring_carrier(laurent_field k) /\
    sm IN ring_carrier(laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "subi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "i3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "subi" MATCH_MP_TAC THEN USE_THEN "i3" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      USE_THEN "subi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[LAURENT_QEXPAND];
      EXPAND_TAC "sm" THEN REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ee = laurent_qexpand kf q
           (laurent_gauss_residue (k,w) (kf:C ring,pr)
              ((a:num->((1->num)->A)#((1->num)->A)->bool) q))` THEN
  REMOVE_THEN "rel" MP_TAC THEN ASM_SIMP_TAC[RING_MUL_LID] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `q:num`;
    `(a:num->((1->num)->A)#((1->num)->A)->bool) q`;
    `cx:(1->num)->A`; `cy:(1->num)->A`]
    LAURENT_GAUSS_PRESENTATION_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tx = \m. if q divides m one then (cx:(1->num)->A) (\v:1. m one DIV q)
             else ring_0 k` THEN
  ABBREV_TAC
   `ty = \m. if q divides m one then (cy:(1->num)->A) (\v:1. m one DIV q)
             else ring_0 k` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `(a:num->((1->num)->A)#((1->num)->A)->bool) q`;
    `cx:(1->num)->A`; `cy:(1->num)->A`]
    LAURENT_GAUSS_RESIDUE_QEXPAND_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `laurent_qexpand k q
       ((a:num->((1->num)->A)#((1->num)->A)->bool) q)`;
    `tx:(1->num)->A`; `ty:(1->num)->A`;
    `z:((1->num)->A)#((1->num)->A)->bool`;
    `zx:(1->num)->A`; `zy:(1->num)->A`] LAURENT_GAUSS_RESIDUE_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `laurent_qexpand k q
       ((a:num->((1->num)->A)#((1->num)->A)->bool) q)`;
    `tx:(1->num)->A`; `ty:(1->num)->A`;
    `z:((1->num)->A)#((1->num)->A)->bool`;
    `zx:(1->num)->A`; `zy:(1->num)->A`] LAURENT_GAUSS_PRESENTATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `sm:((1->num)->A)#((1->num)->A)->bool`;
    `sx:(1->num)->A`; `sy:(1->num)->A`;
    `ring_mul (laurent_field k)
       (laurent_qexpand k q
          ((a:num->((1->num)->A)#((1->num)->A)->bool) q)) z`;
    `poly_mul k (tx:(1->num)->A) zx`; `poly_mul k (ty:(1->num)->A) zy`]
    LAURENT_GAUSS_RESIDUE_ADD) THEN
  ASM_SIMP_TAC[RING_MUL; LAURENT_GAUSS_RESIDUE_0] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_CASES_TAC
   `laurent_gauss_residue (k,w) (kf:C ring,pr)
      ((a:num->((1->num)->A)#((1->num)->A)->bool) q) =
    ring_0 (laurent_field kf)`
  THENL
   [REMOVE_THEN "nn" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    SUBGOAL_THEN `ee = ring_0 (laurent_field (kf:C ring))` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[LAURENT_QEXPAND_EQ_0; RING_0]; ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add (laurent_field kf) ss
        (ring_mul (laurent_field kf) (ring_0 (laurent_field kf))
           (laurent_gauss_residue (k,w) (kf:C ring,pr)
              (z:((1->num)->A)#((1->num)->A)->bool))) =
      ring_0 (laurent_field kf)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ee = ring_0 (laurent_field (kf:C ring)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_QEXPAND_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (k,w) (kf:C ring,pr)
      (z:((1->num)->A)#((1->num)->A)->bool) =
    ring_mul (laurent_field kf) (ring_inv (laurent_field kf) ee)
             (ring_neg (laurent_field kf) ss)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FIELD_SOLVE_ADD_MUL_EQ_0 THEN ASM_SIMP_TAC[LAURENT_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M)`;
    `ring_inv (laurent_field kf) (ee:((1->num)->C)#((1->num)->C)->bool)`;
    `ring_neg (qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M))
        ss`]
    RING_MUL) THEN
  REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC G6T_FIELD_INV THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`qexp_function_field_c (kf:C ring) (congruence_subgroup_1 M)`;
      `ss:((1->num)->C)#((1->num)->C)->bool`] RING_NEG) THEN
    REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* The residue of a relation rho s + a(t^q) y = 0 between presented series.  *)
let LAURENT_GAUSS_RELATION_RESIDUE = prove
 (`!(k:A ring) w (kf:C ring) pr q rho s a y.
        valuation_subring k w /\ valuation_residue_map (k,w) (kf,pr) /\
        ~(q = 0) /\
        rho IN ring_carrier(laurent_field k) /\
        (?rx ry. laurent_gauss_presentation (k,w) rho (rx,ry)) /\
        s IN ring_carrier(laurent_field k) /\
        (?sx sy. laurent_gauss_presentation (k,w) s (sx,sy)) /\
        a IN ring_carrier(laurent_field k) /\
        (?ax ay. laurent_gauss_presentation (k,w) a (ax,ay)) /\
        y IN ring_carrier(laurent_field k) /\
        (?yx yy. laurent_gauss_presentation (k,w) y (yx,yy)) /\
        ring_add (laurent_field k) (ring_mul (laurent_field k) rho s)
          (ring_mul (laurent_field k) (laurent_qexpand k q a) y) =
        ring_0 (laurent_field k)
        ==> ring_add (laurent_field kf)
              (ring_mul (laurent_field kf)
                 (laurent_gauss_residue (k,w) (kf,pr) rho)
                 (laurent_gauss_residue (k,w) (kf,pr) s))
              (ring_mul (laurent_field kf)
                 (laurent_qexpand kf q (laurent_gauss_residue (k,w) (kf,pr) a))
                 (laurent_gauss_residue (k,w) (kf,pr) y)) =
            ring_0 (laurent_field kf)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "vs rm q0 rc (@rx ry. rp) sc (@sx sy. sp) ac (@ax ay. ap) yc
             (@yx yy. yp) rel" THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (a:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LAURENT_QEXPAND]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `q:num`;
    `a:((1->num)->A)#((1->num)->A)->bool`;
    `ax:(1->num)->A`; `ay:(1->num)->A`]
    LAURENT_GAUSS_PRESENTATION_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tx = \m. if q divides m one then (ax:(1->num)->A) (\v:1. m one DIV q)
             else ring_0 k` THEN
  ABBREV_TAC
   `ty = \m. if q divides m one then (ay:(1->num)->A) (\v:1. m one DIV q)
             else ring_0 k` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `a:((1->num)->A)#((1->num)->A)->bool`;
    `ax:(1->num)->A`; `ay:(1->num)->A`]
    LAURENT_GAUSS_RESIDUE_QEXPAND_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `rho:((1->num)->A)#((1->num)->A)->bool`;
    `rx:(1->num)->A`; `ry:(1->num)->A`;
    `s:((1->num)->A)#((1->num)->A)->bool`;
    `sx:(1->num)->A`; `sy:(1->num)->A`] LAURENT_GAUSS_RESIDUE_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `rho:((1->num)->A)#((1->num)->A)->bool`;
    `rx:(1->num)->A`; `ry:(1->num)->A`;
    `s:((1->num)->A)#((1->num)->A)->bool`;
    `sx:(1->num)->A`; `sy:(1->num)->A`] LAURENT_GAUSS_PRESENTATION_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `laurent_qexpand k q (a:((1->num)->A)#((1->num)->A)->bool)`;
    `tx:(1->num)->A`; `ty:(1->num)->A`;
    `y:((1->num)->A)#((1->num)->A)->bool`;
    `yx:(1->num)->A`; `yy:(1->num)->A`] LAURENT_GAUSS_RESIDUE_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `laurent_qexpand k q (a:((1->num)->A)#((1->num)->A)->bool)`;
    `tx:(1->num)->A`; `ty:(1->num)->A`;
    `y:((1->num)->A)#((1->num)->A)->bool`;
    `yx:(1->num)->A`; `yy:(1->num)->A`] LAURENT_GAUSS_PRESENTATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `ring_mul (laurent_field k)
       (rho:((1->num)->A)#((1->num)->A)->bool) s`;
    `poly_mul k (rx:(1->num)->A) sx`; `poly_mul k (ry:(1->num)->A) sy`;
    `ring_mul (laurent_field k)
       (laurent_qexpand k q (a:((1->num)->A)#((1->num)->A)->bool)) y`;
    `poly_mul k (tx:(1->num)->A) yx`; `poly_mul k (ty:(1->num)->A) yy`]
    LAURENT_GAUSS_RESIDUE_ADD) THEN
  ASM_SIMP_TAC[RING_MUL; LAURENT_GAUSS_RESIDUE_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[SYM th]));;

(* Every valuation ring vw of F' holds an element of the Gauss ring of F'    *)
(* whose residue has order 1 or -1: j or 1/j.                                *)
let G6T_ORDER_ONE_ELEMENT = prove
 (`!(k:A ring) w (kf:C ring) pr M q vw.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw
        ==> ?x. x IN vw /\
                x IN laurent_gauss_ring (k,w)
                       (qexp_function_field_c k
                          (congruence_subgroup_1 M INTER
                           congruence_subgroup_0 (M * q))) /\
                (laurent_ord kf (laurent_gauss_residue (k,w) (kf,pr) x) =
                 &1 \/
                 laurent_ord kf (laurent_gauss_residue (k,w) (kf,pr) x) =
                 -- &1) /\
                ~(laurent_gauss_residue (k,w) (kf,pr) x =
                  ring_0 (laurent_field kf))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq vv" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`]
    LAURENT_GAUSS_RESIDUE_MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "jp") (LABEL_TAC "jr"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE[SUBSET] (CONJUNCT1 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `modular_jq k IN
    ring_carrier (qexp_function_field_c (k:A ring)
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))) /\
    modular_jq k IN
    laurent_gauss_ring (k:A ring,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) /\
    modular_jq k IN ring_carrier(laurent_field k) /\
    ~(modular_jq (k:A ring) = ring_0 (laurent_field k))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MODULAR_JQ; MODULAR_JQ_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_ORD_MODULAR_JQ) THEN
  MP_TAC(ISPEC `kf:C ring` MODULAR_JQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `modular_jq (k:A ring) IN vw` THENL
   [EXISTS_TAC `modular_jq (k:A ring)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6T_GV) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
    REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va")
    (LABEL_TAC "rz" o CONJUNCT2 o CONJUNCT2)) THEN
  ABBREV_TAC
   `x = ring_inv (qexp_function_field_c (k:A ring)
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))) (modular_jq k)` THEN
  SUBGOAL_THEN `(x:((1->num)->A)#((1->num)->A)->bool) IN vw` ASSUME_TAC
  THENL
   [USE_THEN "vv" (MP_TAC o SPEC `modular_jq (k:A ring)` o CONJUNCT2 o
      CONJUNCT2 o GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_REWRITE_TAC[G6T_FIELD_OPS];
    ALL_TAC] THEN
  REMOVE_THEN "rz" (MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring)
    (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `laurent_gauss_ring (k:A ring,w)
       (qexp_function_field_c k
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))`]
    VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `modular_jq (k:A ring)` o el 6 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring)
    (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `modular_jq (k:A ring)`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * q)`;
                 `x:((1->num)->A)#((1->num)->A)->bool`]
    G6T_GAUSS_RING_PRESENTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xx:(1->num)->A` (X_CHOOSE_TAC `xy:(1->num)->A`)))) THEN
  USE_THEN "jp"
   (X_CHOOSE_THEN `jx:(1->num)->A` (X_CHOOSE_TAC `jy:(1->num)->A`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `modular_jq (k:A ring)`; `jx:(1->num)->A`; `jy:(1->num)->A`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `xx:(1->num)->A`; `xy:(1->num)->A`] LAURENT_GAUSS_RESIDUE_MUL) THEN
  ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_1] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `xx:(1->num)->A`; `xy:(1->num)->A`] LAURENT_GAUSS_RESIDUE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(laurent_gauss_residue (k,w) (kf:C ring,pr)
        (x:((1->num)->A)#((1->num)->A)->bool) =
      ring_0 (laurent_field kf))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_mul (laurent_field kf) (modular_jq kf)
        (laurent_gauss_residue (k,w) (kf:C ring,pr)
           (x:((1->num)->A)#((1->num)->A)->bool)) =
      ring_1 (laurent_field kf)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL; LAURENT_FIELD];
    ALL_TAC] THEN
  EXISTS_TAC `x:((1->num)->A)#((1->num)->A)->bool` THEN
  ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
  MP_TAC(ISPECL
   [`kf:C ring`; `modular_jq (kf:C ring)`;
    `laurent_gauss_residue (k,w) (kf:C ring,pr)
       (x:((1->num)->A)#((1->num)->A)->bool)`] LAURENT_ORD_MUL) THEN
  MP_TAC(ISPECL [`kf:C ring`; `modular_jq (kf:C ring)`; `0`]
    LAURENT_ORD_POW) THEN
  ASM_REWRITE_TAC[ring_pow] THEN INT_ARITH_TAC);;

(* b = 0 - a when a + b = 0.                                                 *)
let RING_ADD_EQ_0_SUB = prove
 (`!r a b:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        ring_add r a b = ring_0 r
        ==> b = ring_sub r (ring_0 r) a`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SYM) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN RING_TAC);;

(* For a valuation ring vw of F' whose preimage under the stretch is the     *)
(* Gauss ring of F: if u(t^q) is a nonunit of vw then u is a nonunit of the  *)
(* Gauss ring of F (else 1 = u(t^q) (1/u)(t^q) would be a nonunit of vw).    *)
let G6T_BETA_NONUNIT = prove
 (`!(k:A ring) w (kf:C ring) pr M q vw u.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw /\
        (!z. z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
             ==> (laurent_qexpand k q z IN vw <=>
                  z IN laurent_gauss_ring (k,w)
                         (qexp_function_field_c k (congruence_subgroup_1 M))))
                             /\
        u IN
            laurent_gauss_ring (k,w)
                (qexp_function_field_c k (congruence_subgroup_1 M)) /\
        laurent_qexpand k q u IN
        valuation_nonunits
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw
        ==> laurent_gauss_residue (k,w) (kf,pr) u =
            ring_0 (laurent_field kf)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq vv hyp uw un" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "v0")
    (LABEL_TAC "rz" o CONJUNCT2 o CONJUNCT2)) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `laurent_gauss_ring (k:A ring,w)
        (qexp_function_field_c k (congruence_subgroup_1 M))`]
    VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `u:((1->num)->A)#((1->num)->A)->bool` o
    el 6 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN
  ABBREV_TAC
   `v = ring_inv (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
          (u:((1->num)->A)#((1->num)->A)->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `u IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)) /\
    v IN
        ring_carrier
            (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)) /\
    u IN ring_carrier (laurent_field k) /\
    v IN ring_carrier (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_GAUSS_RING_IN_CARRIER; G6T_FIELD_OPS; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool) IN vw`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `u:((1->num)->A)#((1->num)->A)->bool`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_qexpand (k:A ring) q`) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_MUL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring)
    (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
    `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    VALUATION_NONUNITS_CLAUSES) THEN
  ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN
  DISCH_THEN(fun th ->
    MP_TAC(el 3 (CONJUNCTS th)) THEN
    MP_TAC(SPECL
     [`laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool)`;
      `laurent_qexpand k q (u:((1->num)->A)#((1->num)->A)->bool)`]
     (el 5 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The dependence argument for a second valuation ring. Let vw be a          *)
(* valuation ring of F' whose preimage under the stretch is the Gauss ring   *)
(* of F. A nonunit rho of vw that lies in the Gauss ring wa of F' is a       *)
(* nonunit of wa: else, for x = j or 1/j in vw, the q + 1 elements rho x^i   *)
(* and 1 satisfy a relation rho s + a_q(t^q) = 0; rho s is a nonunit of vw,  *)
(* so a_q is a nonunit, and then the residue of s vanishes too.              *)
let G6T_NO_SMALL_UNIT = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q vw rho.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw /\
        (!z. z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
             ==> (laurent_qexpand k q z IN vw <=>
                  z IN laurent_gauss_ring (k,w)
                         (qexp_function_field_c k (congruence_subgroup_1 M))))
                             /\
        rho IN valuation_nonunits
                (qexp_function_field_c k
                 (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
                     vw /\
        rho IN laurent_gauss_ring (k,w)
                 (qexp_function_field_c k
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * q)))
        ==> laurent_gauss_residue (k,w) (kf,pr) rho =
            ring_0 (laurent_field kf)`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm vv hyp rn rw" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `M:num`;
                 `q:num`; `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`]
    G6T_ORDER_ONE_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:((1->num)->A)#((1->num)->A)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
         [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * q)`;
                 `rho:((1->num)->A)#((1->num)->A)->bool`]
    G6T_GAUSS_RING_PRESENTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rp"))) THEN
  MP_TAC(ISPECL
         [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M INTER
          congruence_subgroup_0 (M * q)`;
                 `x:((1->num)->A)#((1->num)->A)->bool`]
    G6T_GAUSS_RING_PRESENTED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xp"))) THEN
  SUBGOAL_THEN
   `ring_1 (laurent_field k) IN
    ring_carrier (qexp_function_field_c (k:A ring)
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `qexp_function_field_c (k:A ring)
         (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
     RING_1) THEN
    REWRITE_TAC[G6T_FIELD_OPS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`; `x:((1->num)->A)#((1->num)->A)->bool`;
    `rho:((1->num)->A)#((1->num)->A)->bool`;
    `ring_1 (laurent_field (k:A ring))`] G6T_RELATION_RESIDUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->((1->num)->A)#((1->num)->A)->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "aw")
     (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "nn")))) THEN
  ABBREV_TAC
   `sm = ring_sum (laurent_field k) {i | i < q}
           (\i. ring_mul (laurent_field k)
                  (laurent_qexpand k q
                     ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
                  (ring_pow (laurent_field k) x i))` THEN
  SUBGOAL_THEN
   `!i. i < q + 1
        ==> (a:num->((1->num)->A)#((1->num)->A)->bool) i IN
            ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M)) /\
            a i IN ring_carrier(laurent_field k) /\
            (?cx cy. laurent_gauss_presentation (k,w) (a i) (cx,cy)) /\
            laurent_qexpand k q (a i) IN vw /\
            laurent_qexpand k q (a i) IN ring_carrier(laurent_field k)`
  (LABEL_TAC "ap") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `congruence_subgroup_1 M`;
                   `(a:num->((1->num)->A)#((1->num)->A)->bool) i`]
      G6T_GAUSS_RING_PRESENTED) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LAURENT_QEXPAND] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(vw:(((1->num)->A)#((1->num)->A)->bool)->bool) subring_of
    qexp_function_field_c k
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < q
        ==> ring_mul (laurent_field k)
              (laurent_qexpand k q
                 ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
              (ring_pow (laurent_field k) x i) IN vw`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`qexp_function_field_c (k:A ring)
      (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
      `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
      `laurent_qexpand k q
         ((a:num->((1->num)->A)#((1->num)->A)->bool) i)`;
      `ring_pow (qexp_function_field_c (k:A ring)
                   (congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * q))) x i`]
      IN_SUBRING_MUL) THEN
    REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "ap" (MP_TAC o SPEC `i:num`) THEN
      ANTS_TAC THENL [UNDISCH_TAC `i < q:num` THEN ARITH_TAC; SIMP_TAC[]];
      MP_TAC(ISPECL
       [`qexp_function_field_c (k:A ring)
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`;
        `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
        `x:((1->num)->A)#((1->num)->A)->bool`; `i:num`] IN_SUBRING_POW) THEN
      REWRITE_TAC[G6T_FIELD_OPS] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sm IN (vw:(((1->num)->A)#((1->num)->A)->bool)->bool) /\
    sm IN ring_carrier (laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "sm" THEN REWRITE_TAC[RING_SUM]] THEN
    EXPAND_TAC "sm" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `congruence_subgroup_1 M INTER
      congruence_subgroup_0 (M * q)`; `{i:num | i < q}`;
      `\i. ring_mul (laurent_field k)
             (laurent_qexpand k q
                ((a:num->((1->num)->A)#((1->num)->A)->bool) i))
             (ring_pow (laurent_field k) x i)`] G6T_FIELD_SUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "vv" (fun vv ->
    let th = REWRITE_RULE[G6T_FIELD_OPS]
              (MATCH_MP VALUATION_NONUNITS_CLAUSES vv) in
    LABEL_TAC "c2" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "c4" (el 4 (CONJUNCTS th)) THEN
    MP_TAC(SPECL [`sm:((1->num)->A)#((1->num)->A)->bool`;
                  `rho:((1->num)->A)#((1->num)->A)->bool`]
                 (el 5 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  USE_THEN "ap" (MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
  REMOVE_THEN "rel" MP_TAC THEN ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qexpand k q
      ((a:num->((1->num)->A)#((1->num)->A)->bool) q) IN
    valuation_nonunits
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `laurent_qexpand k q
        ((a:num->((1->num)->A)#((1->num)->A)->bool) q) =
      ring_sub (laurent_field k) (ring_0 (laurent_field k))
               (ring_mul (laurent_field k) rho sm)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_EQ_0_SUB THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    REMOVE_THEN "c4" (MP_TAC o SPECL
     [`ring_0 (laurent_field (k:A ring))`;
      `ring_mul (laurent_field k)
         (rho:((1->num)->A)#((1->num)->A)->bool) sm`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `M:num`; `q:num`;
    `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `(a:num->((1->num)->A)#((1->num)->A)->bool) q`] G6T_BETA_NONUNIT) THEN
  ASM_SIMP_TAC[ARITH_RULE `q < q + 1`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `x:((1->num)->A)#((1->num)->A)->bool`;
    `a:num->((1->num)->A)#((1->num)->A)->bool`; `q:num`]
    LAURENT_GAUSS_STRETCH_POWERS_SUM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ap" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `i < q:num` THEN ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sp" o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `rho:((1->num)->A)#((1->num)->A)->bool`;
    `sm:((1->num)->A)#((1->num)->A)->bool`;
    `(a:num->((1->num)->A)#((1->num)->A)->bool) q`;
    `ring_1 (laurent_field (k:A ring))`] LAURENT_GAUSS_RELATION_RESIDUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_1; RING_MUL_RID] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[LAURENT_GAUSS_PRESENTATION_1]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_1] THEN
  SUBGOAL_THEN
   `laurent_qexpand kf q (ring_0 (laurent_field kf)) =
    ring_0 (laurent_field (kf:C ring))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_0; RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_gauss_residue (k,w) (kf:C ring,pr)
      (rho:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (laurent_field kf) /\
    laurent_gauss_residue (k,w) (kf:C ring,pr)
      (sm:((1->num)->A)#((1->num)->A)->bool) IN
    ring_carrier (laurent_field kf)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_GAUSS_RESIDUE_IN_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_1; RING_ADD_RZERO; RING_MUL;
               FIELD_MUL_EQ_0; LAURENT_FIELD] THEN
  ASM_SMT_TAC[]);;

(* The constant of an element of w lies in the Gauss ring of a field of      *)
(* q-expansions, and the constant of a nonunit of w is a nonunit of it.      *)
let G6T_CONST_GAUSS = prove
 (`!(k:A ring) w (kf:C ring) pr q G a.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
            G SUBSET group_carrier modular_group /\ a IN w
        ==> laurent_const k a IN
            laurent_gauss_ring (k,w) (qexp_function_field_c k G) /\
            (a IN valuation_nonunits k w
             ==> laurent_const k a IN
                 valuation_nonunits (qexp_function_field_c k G)
                   (laurent_gauss_ring (k,w) (qexp_function_field_c k G)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq gs aw" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[LAURENT_GAUSS_RING; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[QEXP_FUNCTION_FIELD_C] THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[LAURENT_CONST; IN_UNION; FUN_IN_IMAGE];
      ASM_MESON_TAC[LAURENT_GAUSS_PRESENTATION_CONST]];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `G:mat2->bool`] G6T_GV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `laurent_const (k:A ring) a` o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[LAURENT_GAUSS_RESIDUE_CONST] THEN
  SUBGOAL_THEN `(pr:A->C) a = ring_0 kf` SUBST1_TAC THENL
   [ASM_SMT_TAC[valuation_residue_map]; ALL_TAC] THEN
  MP_TAC(ISPEC `kf:C ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0));;

(* For a valuation ring vw of F' whose preimage under the stretch is the     *)
(* Gauss ring of F: the stretch carries nonunits to nonunits of vw (the      *)
(* inverse of z(t^q) is (1/z)(t^q)).                                         *)
let G6T_BETA_NONUNIT_IMP = prove
 (`!(k:A ring) w (kf:C ring) pr M q vw z.
        gauss_q_base q (k,w) (kf,pr) /\ prime q /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw /\
        (!z. z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
             ==> (laurent_qexpand k q z IN vw <=>
                  z IN laurent_gauss_ring (k,w)
                         (qexp_function_field_c k (congruence_subgroup_1 M))))
                             /\
        z IN
            valuation_nonunits
                (qexp_function_field_c k (congruence_subgroup_1 M))
               (laurent_gauss_ring (k,w)
                  (qexp_function_field_c k (congruence_subgroup_1 M)))
        ==> laurent_qexpand k q z IN
            valuation_nonunits
              (qexp_function_field_c k
               (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
                   vw`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb pq vv hyp zn" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M`] G6T_GV) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  DISCH_THEN(LABEL_TAC "v0" o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`; `q:num`] G6T_FIELD_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "beta" o CONJUNCT1 o CONJUNCT2) THEN
  REMOVE_THEN "zn" (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zd") o
    REWRITE_RULE[valuation_nonunits; IN_ELIM_THM; G6T_FIELD_OPS]) THEN
  SUBGOAL_THEN
   `z IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)) /\
    z IN ring_carrier (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LAURENT_GAUSS_RING_IN_CARRIER; G6T_FIELD_OPS; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM; G6T_FIELD_OPS] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC
   `z:((1->num)->A)#((1->num)->A)->bool = ring_0 (laurent_field k)`
  THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[LAURENT_QEXPAND_EQ_0; RING_0]; ALL_TAC] THEN
  DISJ2_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "zd" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `v = ring_inv (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))
          (z:((1->num)->A)#((1->num)->A)->bool)` THEN
  SUBGOAL_THEN
   `v IN
       ring_carrier
           (qexp_function_field_c (k:A ring) (congruence_subgroup_1 M))`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool) IN vw`
  MP_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `ring_inv (qexp_function_field_c (k:A ring)
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
             (laurent_qexpand k q z) =
    laurent_qexpand k q (v:((1->num)->A)#((1->num)->A)->bool)`
   (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC RING_RINV_UNIQUE THEN REWRITE_TAC[G6T_FIELD_OPS] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`qexp_function_field_c (k:A ring) (congruence_subgroup_1 M)`;
    `z:((1->num)->A)#((1->num)->A)->bool`] FIELD_MUL_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN ASM_SMT_TAC[valuation_subring];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[G6T_FIELD_OPS] THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_qexpand (k:A ring) q`) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  SUBGOAL_THEN
   `v IN ring_carrier (laurent_field (k:A ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[G6T_FIELD_OPS; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_MUL]);;

(* A valuation ring vw of F' whose preimage under the stretch is the Gauss   *)
(* ring of F lies in the Gauss ring wa of F': an element s of vw outside wa  *)
(* is b t0 with t0 a unit of wa and a constant b outside w; then t0 = s / b  *)
(* is a nonunit of vw, against G6T_NO_SMALL_UNIT.                            *)
let G6T_GAUSS_UNIQUE_SUBSET = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q vw s.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw /\
        (!z. z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
             ==> (laurent_qexpand k q z IN vw <=>
                  z IN laurent_gauss_ring (k,w)
                         (qexp_function_field_c k (congruence_subgroup_1 M))))
                             /\
        s IN vw
        ==> s IN laurent_gauss_ring (k,w)
                   (qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm vv hyp sv" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LAURENT_GAUSS_BASE_FACTS) THEN
  SUBGOAL_THEN `congruence_subgroup_1 M INTER
      congruence_subgroup_0 (M * q) SUBSET
          group_carrier modular_group` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
    REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6T_GV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va")
    (LABEL_TAC "rz" o CONJUNCT2 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `(vw:(((1->num)->A)#((1->num)->A)->bool)->bool) subring_of
    qexp_function_field_c k
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)) /\
    laurent_gauss_ring (k:A ring,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
           subring_of
    qexp_function_field_c k
        (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s IN ring_carrier (qexp_function_field_c (k:A ring)
                         (congruence_subgroup_1 M INTER
                          congruence_subgroup_0 (M * q))) /\
    ~(s = ring_0 (qexp_function_field_c (k:A ring)
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
      ASM_SMT_TAC[IN_SUBRING_0]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `ring_of_num (k:A ring) q`; `kf:C ring`;
    `pr:A->C`; `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`;
    `s:((1->num)->A)#((1->num)->A)->bool`] G6D_GAUSS_UNIT_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[gauss_q_base]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A`
   (X_CHOOSE_THEN `t0:((1->num)->A)#((1->num)->A)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "seq"))))))) THEN
  ASM_CASES_TAC `(b:A) IN w` THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
      `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`; `b:A`]
      G6T_CONST_GAUSS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `~(s IN laurent_gauss_ring (k:A ring,w)
               (qexp_function_field_c k
                  (congruence_subgroup_1 M INTER
                   congruence_subgroup_0 (M * q))))` THEN
    REWRITE_TAC[] THEN USE_THEN "seq" SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`] VALUATION_NONUNITS_CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `b:A` (last(CONJUNCTS th))) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET] (el 1 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `c = ring_inv k (b:A)` THEN
  SUBGOAL_THEN `(c:A) IN w /\ c IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
    `congruence_subgroup_1 M`; `c:A`] G6T_CONST_GAUSS) THEN
  ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `M:num`; `q:num`;
    `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `laurent_const (k:A ring) c`] G6T_BETA_NONUNIT_IMP) THEN
  ASM_SIMP_TAC[LAURENT_QEXPAND_CONST] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_const k (b:A) IN ring_carrier (laurent_field k) /\
    laurent_const k (c:A) IN ring_carrier (laurent_field k) /\
    t0 IN ring_carrier (laurent_field (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_CONST] THEN
    ASM_SMT_TAC[LAURENT_GAUSS_RING_IN_CARRIER; G6T_FIELD_OPS; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_const k (c:A)) (laurent_const k b) =
    ring_1 (laurent_field k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPECL [`c:A`; `b:A`] (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    EXPAND_TAC "c" THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field k) (laurent_const k (c:A)) s =
    (t0:((1->num)->A)#((1->num)->A)->bool)`
  ASSUME_TAC THENL
   [USE_THEN "seq" SUBST1_TAC THEN REWRITE_TAC[G6T_FIELD_OPS] THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "vv" (fun vv ->
    MP_TAC(SPECL [`s:((1->num)->A)#((1->num)->A)->bool`;
                  `laurent_const (k:A ring) c`]
     (el 5 (CONJUNCTS(REWRITE_RULE[G6T_FIELD_OPS]
        (MATCH_MP VALUATION_NONUNITS_CLAUSES vv)))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`; `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `t0:((1->num)->A)#((1->num)->A)->bool`] G6T_NO_SMALL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "rz" (MP_TAC o SPEC
    `t0:((1->num)->A)#((1->num)->A)->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `~(s = ring_0 (qexp_function_field_c (k:A ring)
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q))))` THEN
  REWRITE_TAC[] THEN USE_THEN "seq" SUBST1_TAC THEN
  ASM_SIMP_TAC[G6T_FIELD_OPS; RING_MUL_RZERO]);;

(* The Gauss ring of F' is the only valuation ring of F' whose preimage      *)
(* under the stretch is the Gauss ring of F.                                 *)
let G6T_GAUSS_UNIQUE = prove
 (`!(k:A ring) (h:real->A) w (kf:C ring) pr M q vw.
        gauss_q_base q (k,w) (kf,pr) /\
        ring_homomorphism (rational_field,k) h /\
        ~(M = 0) /\ prime q /\ q divides M /\
        valuation_subring
          (qexp_function_field_c k
           (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) vw /\
        (!z. z IN
         ring_carrier (qexp_function_field_c k (congruence_subgroup_1 M))
             ==> (laurent_qexpand k q z IN vw <=>
                  z IN laurent_gauss_ring (k,w)
                         (qexp_function_field_c k (congruence_subgroup_1 M))))
        ==> vw = laurent_gauss_ring (k,w)
                   (qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q)))`,
  REPEAT GEN_TAC THEN INTRO_TAC "qb hh m0 pq qm vv hyp" THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`]
    G6T_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `congruence_subgroup_1 M INTER
      congruence_subgroup_0 (M * q) SUBSET
          group_carrier modular_group` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `congruence_subgroup_1 M` THEN
    REWRITE_TAC[INTER_SUBSET; GAMMA1_SUBSET_SL2Z];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `w:A->bool`; `kf:C ring`; `pr:A->C`; `q:num`;
                 `congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)`]
                 G6T_GV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "va")
    (LABEL_TAC "rz" o CONJUNCT2 o CONJUNCT2)) THEN
  SUBGOAL_THEN
   `!s. s IN (vw:(((1->num)->A)#((1->num)->A)->bool)->bool)
        ==> s IN laurent_gauss_ring (k,w)
                   (qexp_function_field_c k
                    (congruence_subgroup_1 M INTER
                     congruence_subgroup_0 (M * q)))`
  (LABEL_TAC "sub") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC G6T_GAUSS_UNIQUE_SUBSET THEN
    MAP_EVERY EXISTS_TAC
     [`h:real->A`; `kf:C ring`; `pr:A->C`;
      `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `s:((1->num)->A)#((1->num)->A)->bool` THEN EQ_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `field (qexp_function_field_c (k:A ring)
             (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q))) /\
    s IN ring_carrier (qexp_function_field_c (k:A ring)
                         (congruence_subgroup_1 M INTER
                          congruence_subgroup_0 (M * q)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[valuation_subring];
      ASM_SMT_TAC[LAURENT_GAUSS_RING_IN_CARRIER]];
    ALL_TAC] THEN
  USE_THEN "vv" (fun vv ->
    let th = MATCH_MP VALUATION_NONUNITS_CLAUSES vv in
    MP_TAC(SPEC `s:((1->num)->A)#((1->num)->A)->bool` (last(CONJUNCTS th)))
    THEN ASSUME_TAC(REWRITE_RULE[SUBSET] (el 1 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_inv (qexp_function_field_c (k:A ring)
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
                    s IN
    laurent_gauss_ring (k,w)
      (qexp_function_field_c k
       (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `h:real->A`; `w:A->bool`; `kf:C ring`; `pr:A->C`;
    `M:num`; `q:num`; `vw:(((1->num)->A)#((1->num)->A)->bool)->bool`;
    `ring_inv (qexp_function_field_c (k:A ring)
                 (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
              (s:((1->num)->A)#((1->num)->A)->bool)`]
    G6T_NO_SMALL_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "rz" (MP_TAC o SPEC
   `ring_inv (qexp_function_field_c (k:A ring)
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
             (s:((1->num)->A)#((1->num)->A)->bool)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[valuation_nonunits; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_inv (qexp_function_field_c (k:A ring)
                (congruence_subgroup_1 M INTER congruence_subgroup_0 (M * q)))
      (ring_inv (qexp_function_field_c (k:A ring)
                   (congruence_subgroup_1 M INTER
                    congruence_subgroup_0 (M * q))) s) = s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_INV_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The statement G6_T_L1 of the interface: the Gauss valuation of the field  *)
(* of the correspondence along the inclusion and along the stretch.          *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_tq_gauss_saved_interface;;
type_invention_error := mg_g6_tq_gauss_saved_tie;;
