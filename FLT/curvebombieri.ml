(* ========================================================================= *)
(* The Bombieri bound for curves over finite fields.                         *)
(*                                                                           *)
(* The Bombieri bound in three theorems: CURVE_STEPANOV_FUNCTION_EXISTS,     *)
(* CURVE_DEGREE_ONE_PLACES_LT and CURVE_PLACES_DIVISOR_SUM_LT_EVEN. Then     *)
(* TENSOR_RING_FIELD_SEPARABLE, CURVE_FROBENIUS_ENDO_RESTRICT_INJECTIVE and  *)
(* CURVE_FROBENIUS_ENDO_RAMIFICATION_INDEX. The helpers CURVE_STEPANOV_X     *)
(* stand before CURVE_STEPANOV_FUNCTION_EXISTS;                              *)
(* CURVE_FROBENIUS_ENDO_ORD_FIXED and CURVE_FROBENIUS_ENDO_STEPANOV are      *)
(* steps in the proof of CURVE_FROBENIUS_ENDO_FIXED_PLACES_LT, which has the *)
(* helpers CURVE_ORD_POW_ADD_1_SUB_1,                                        *)
(* CURVE_FROBENIUS_ENDO_FIXED_PLACE_RESIDUE and                              *)
(* CURVE_FROBENIUS_ENDO_FIXED_PLACE_CHAR before it; the helpers              *)
(* CURVE_BOMBIERI_GAP_BOUND, CURVE_LSPACE_MULTIPLE_PLACE_DIMENSION (with     *)
(* perfect_field k in place of FINITE k) and CURVE_LSPACE_ZEROS_CARD_LE      *)
(* stand before CURVE_DEGREE_ONE_PLACES_LT and are shared with               *)
(* CURVE_FROBENIUS_ENDO_FIXED_PLACES_LT.                                     *)
(*                                                                           *)
(* Route of CURVE_STEPANOV_FUNCTION_EXISTS: q = #k = q0^2, Q a place of      *)
(* degree 1 and m < q0. The dimension ell(jQ) of L(jQ) is at most the number *)
(* of b <= j with some u_b in L(bQ) of order -b at Q (CURVE_STEPANOV_JUMPS,  *)
(* by CURVE_STEPANOV_CARDLE). Counting (CURVE_STEPANOV_COUNT, with           *)
(* CURVE_STEPANOV_LSUB, CURVE_STEPANOV_LSUM, CURVE_STEPANOV_LMUL and         *)
(* CURVE_STEPANOV_LPOWQ) gives c_b in L(nQ), not all 0, with sum_b u_b^q0    *)
(* c_b = 0 when ell((q0 m + n)Q) < ell(mQ) ell(nQ). Then x = sum_b u_b       *)
(* c_b^q0 is in L((m + q0 n)Q) and is nonzero, since its terms have distinct *)
(* orders -b + q0 ord(c_b) at Q (CURVE_STEPANOV_ORDEQ,                       *)
(* CURVE_STEPANOV_DISTINCT). By Frobenius (CURVE_STEPANOV_FROB), x^q0 =      *)
(* sum_b u_b^q0 (c_b^q - c_b), and at each other place w of degree 1 every   *)
(* term has order >= 1 (CURVE_STEPANOV_RESID, CURVE_STEPANOV_TERM), so ord_w *)
(* x > 0 (CURVE_STEPANOV_ORDSUM).                                            *)
(*                                                                           *)
(* Route of CURVE_DEGREE_ONE_PLACES_LT: q = #k = q0^2 and (g + 1)^4 < q, so  *)
(* (g + 1)^2 < q0; fix a place Q of degree 1. The dimensions ell(NQ) step by *)
(* 0 or 1, jumps add, and ell(NQ) = N + 1 - g for large N, so every gap is   *)
(* at most 2g - 1 (CURVE_BOMBIERI_GAP_BOUND) and ell(NQ) = N + 1 - g for 2g  *)
(* <= N + 1 (CURVE_LSPACE_MULTIPLE_PLACE_DIMENSION). With m = q0 - 1 and n = *)
(* q0 + 2g this gives ell((q0 m + n)Q) < ell(mQ) ell(nQ) (c32_arith,         *)
(* c32_fin), so CURVE_STEPANOV_FUNCTION_EXISTS gives x <> 0 in L((m + q0     *)
(* n)Q) with ord_w x > 0 at every other place w of degree 1. As deg div x =  *)
(* 0 there are at most m + q0 n such w (CURVE_LSPACE_ZEROS_CARD_LE), and 1 + *)
(* m + q0 n = q0^2 + (2g + 1) q0.                                            *)
(*                                                                           *)
(* Route of CURVE_PLACES_DIVISOR_SUM_LT_EVEN: r = 2m (r = 0 is excluded by   *)
(* (g + 1)^4 < q^r). The constant field extension of degree r                *)
(* (CURVE_CONSTANT_EXTENSION_OF_FINITE) has q^r = (q^m)^2 elements and the   *)
(* same genus (CURVE_CONSTANT_EXTENSION_GENUS), and its places of degree 1   *)
(* number the sum over d | r of d times the places of degree d               *)
(* (CURVE_CONSTANT_EXTENSION_RATIONAL_PLACES_COUNT, with c33_alg: algebraic  *)
(* elements are constants); then CURVE_DEGREE_ONE_PLACES_LT with q0 = q^m    *)
(* (c33_gen), and sqrt(q)^r = q^m.                                           *)
(*                                                                           *)
(* Route of TENSOR_RING_FIELD_SEPARABLE: the tensor ring of l and k' over k  *)
(* is a domain by separable forms of the constant-extension lemmas of        *)
(* FLT/curveconstfieldext.ml: c5_indep and c5_indep_fin                      *)
(* (CURVE_BASE_CHANGE_INDEPENDENT and its finite-constants form),            *)
(* c5_lift_mono and c5_domain (its local C1_TENSOR_LIFT_MONO and             *)
(* C1_TENSOR_DOMAIN); c5_embed is a copy of its local C1_TENSOR_EMBED. The   *)
(* ring is integral over the image of l, as every element of k' is algebraic *)
(* over k, so it is a field (INTEGRAL_EXTENSION_FIELD).                      *)
(*                                                                           *)
(* Route of CURVE_FROBENIUS_ENDO_RESTRICT_INJECTIVE: x IN w iff x^q IN w     *)
(* (CURVE_PLACE_POW_IN), and every x^q is some fr y, so two places with the  *)
(* same restriction along fr are equal.                                      *)
(*                                                                           *)
(* Route of CURVE_FROBENIUS_ENDO_RAMIFICATION_INDEX: a nonzero uniformizer u *)
(* (ord_w u = 1) exists by CURVE_ORD_EQ_1, and c5_ram_core is the case with  *)
(* u given. The restriction v of w along fr is a place                       *)
(* (CURVE_PLACE_RESTRICT_NE), and CURVE_RAMIFICATION_INDEX_ORD with          *)
(* CURVE_RAMIFICATION_INDEX_POS (FLT/curverestrict.ml) give the index e > 0  *)
(* with ord_w (fr x) = e ord_v x. Every fr y is a q-th power, so q <= e, and *)
(* u^q = fr x1 for some x1, so e <= q (CURVE_ORD_POW).                       *)
(*                                                                           *)
(* Route of CURVE_FROBENIUS_ENDO_ORD_FIXED: fr maps nonzero elements to      *)
(* nonzero elements and keeps the sign of the order at the fixed place v     *)
(* (c5b_fixunit), so ord_v (fr x) = ord_v x ord_v (fr t) for a uniformizer t *)
(* at v (c5b_fixmul). As fr t is a q-th power and t^q is some fr y, ord_v    *)
(* (fr t) = q.                                                               *)
(*                                                                           *)
(* Route of CURVE_FROBENIUS_ENDO_STEPANOV: the route of                      *)
(* CURVE_STEPANOV_FUNCTION_EXISTS with fr in place of the q0-th power. The   *)
(* u_b are as there (CURVE_STEPANOV_JUMPS); c5b_kernel (a nonzero vector in  *)
(* the kernel of a k-linear map of the spaces L(D), by c5b_kerhom and        *)
(* c5b_kerex) gives c_b in L(nv), not all 0, with sum_b u_b^q c_b = 0 when   *)
(* ell((qm + n)v) < ell(mv) ell(nv). Every fr y is a q^2-th power, so        *)
(* c5b_root gives r_b with r_b^q = fr c_b, in L(qnv) (c5b_rootl) and with    *)
(* ord_v r_b = q ord_v c_b (CURVE_FROBENIUS_ENDO_ORD_FIXED). Then            *)
(* c5b_assemble (the last steps of CURVE_STEPANOV_FUNCTION_EXISTS, with      *)
(* c5b_gterm and c5b_fixres at the other places w fixed by fr) gives x =     *)
(* sum_b u_b r_b, nonzero in L((m + qn)v), with ord_w x > 0 at every other   *)
(* place w fixed by fr; c5b_fixunit there is a copy of the local lemma of    *)
(* CURVE_FROBENIUS_ENDO_ORD_FIXED.                                           *)
(*                                                                           *)
(* Route of CURVE_FROBENIUS_ENDO_FIXED_PLACE_CHAR (no Lucas): with r =       *)
(* ring_char l, Q = r^e m with ~(r divides m) and r prime if e > 0           *)
(* (c5c_powfact); for a uniformizer t at the fixed place v, (t + 1)^Q = (s + *)
(* 1)^m with s = t^(r^e). CURVE_FROBENIUS_ENDO_FIXED_PLACE_RESIDUE (x = t +  *)
(* 1, of order 0 at v) gives a constant c with (t + 1)^Q = h c or ord_v((t + *)
(* 1)^Q - h c) >= Q, while CURVE_ORD_POW_ADD_1_SUB_1 (by the binomial        *)
(* expansion c5c_binom) gives ord_v((s + 1)^m - 1) = ord_v s = r^e when m is *)
(* nonzero in l; so m = 1 and Q = r^e.                                       *)
(*                                                                           *)
(* Route of CURVE_FROBENIUS_ENDO_FIXED_PLACES_LT: with no place fixed by fr  *)
(* the set is empty; else, for a fixed place v, every place has degree 1     *)
(* (CURVE_PLACE_DEGREE_ALGCLOSED) and L(0) = k (CURVE_CONSTANTS_BASE);       *)
(* CURVE_FROBENIUS_ENDO_FIXED_PLACE_CHAR with Q = q^2 gives prime(ring_char  *)
(* l) and q a power of it, and CURVE_FROBENIUS_ENDO_STEPANOV with m = q - 1  *)
(* and n = q + 2g (the dimensions by CURVE_LSPACE_MULTIPLE_PLACE_DIMENSION,  *)
(* c5c_arith and c5c_fin) gives x <> 0 in L((m + qn)v) with ord_w x > 0 at   *)
(* every other fixed place w; there are at most m + qn such w                *)
(* (CURVE_LSPACE_ZEROS_CARD_LE), as in CURVE_DEGREE_ONE_PLACES_LT.           *)
(*                                                                           *)
(* No new constants. The file needs FLT/curveplace.ml, FLT/curvelspace.ml,   *)
(* FLT/curvedegree.ml, FLT/curveconstgenus.ml, FLT/curveconstdiff.ml,        *)
(* FLT/curveconstfieldext.ml, FLT/curvefrobendo.ml and                       *)
(* Library/fieldtheory.ml (already loaded by the others).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 29 theorems of this file is kept.    *)

needs "FLT/curveplace.ml";;
needs "FLT/curvelspace.ml";;
needs "FLT/curvedegree.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curveconstfieldext.ml";;
needs "FLT/curvefrobendo.ml";;
needs "Library/fieldtheory.ml";;

(* ------------------------------------------------------------------------- *)
(* The q-power Frobenius endomorphism fr and places: restriction along fr    *)
(* is injective and has ramification index q.                                *)
(* ------------------------------------------------------------------------- *)

let CURVE_FROBENIUS_ENDO_RAMIFICATION_INDEX =
  let c5_ram_core = prove
   (`!k l (h:A->B) fr q w.
          field_extension (k,l) h /\ ring_homomorphism (l,l) fr /\
          (!c. c IN ring_carrier k ==> fr (h c) = h c) /\
          (!x. x IN ring_carrier l
               ==> ?y. y IN ring_carrier l /\ fr y = ring_pow l x q) /\
          (!y. y IN ring_carrier l
               ==> ?x. x IN ring_carrier l /\ fr y = ring_pow l x q) /\
          ~(q = 0) /\ curve_place (k,l) h w /\
          (?u. u IN ring_carrier l /\ ~(u = ring_0 l) /\ curve_ord l w u = &1)
          ==> ramification_index
               (subring_generated l {x | x IN ring_carrier l /\ fr x IN w},
                subring_generated l w) fr
               {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} = q`,
    let ar1 = prove
     (`!e q z. &e:int = &q * z /\ 0 < e ==> q <= e`,
      REPEAT GEN_TAC THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
       (SPEC `z:int` INT_IMAGE) THEN
      REWRITE_TAC[INT_MUL_RNEG; INT_OF_NUM_MUL; INT_OF_NUM_EQ] THENL
       [STRIP_TAC THEN UNDISCH_TAC `0 < e` THEN
        ASM_REWRITE_TAC[LT_NZ; MULT_EQ_0; DE_MORGAN_THM] THEN STRIP_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `q = q * 1`] THEN
        REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
        STRIP_TAC THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP
         (INT_ARITH `!e m. &e:int = -- &m ==> &e:int = &0`)) THEN
        REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `e = ramification_index
           (subring_generated l {x | x IN ring_carrier l /\ (fr:B->B) x IN w},
            subring_generated l w) fr
           {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))}` THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
    SUBGOAL_THEN `field (k:A ring) /\ ring_homomorphism (k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism (l,l) (fr:B->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (l,l) (fr:B->B)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(fr:B->B) (ring_0 l) = ring_0 l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; ring_homomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (k,l) (h:A->B) {x | x IN ring_carrier l /\ (fr:B->B) x IN w}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l:B ring`;
                     `h:A->B`; `h:A->B`; `fr:B->B`; `w:B->bool`]
       CURVE_PLACE_RESTRICT_NE) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `?z:B. z IN ring_carrier l /\ ~(z IN w)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ASSUME `(w:B->bool) SUBSET ring_carrier l`) THEN
        UNDISCH_TAC `~(w:B->bool = ring_carrier l)` THEN SET_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `?y:B. y IN ring_carrier l /\ fr y = ring_pow l z q`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `z:B`;
                     `q:num`] CURVE_PLACE_POW_IN) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (k,l) ((fr:B->B) o (h:A->B)) w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k:A ring`; `l:B ring`;
                     `(fr:B->B) o (h:A->B)`; `h:A->B`; `I:B->B`; `w:B->bool`]
       CURVE_PLACE_RESTRICT_NE) THEN
      REWRITE_TAC[I_THM; o_THM; RING_HOMOMORPHISM_I] THEN
      SUBGOAL_THEN `{x | x IN ring_carrier l /\ x IN w} = (w:B->bool)`
      SUBST1_TAC THENL
       [MP_TAC(ASSUME `(w:B->bool) SUBSET ring_carrier l`) THEN SET_TAC[];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[field_extension] THEN
      MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier l
          ==> ((fr:B->B) y IN w <=> y IN
            {x | x IN ring_carrier l /\ fr x IN w})`
    ASSUME_TAC THENL [SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `fr:B->B`;
                   `{x | x IN ring_carrier l /\ (fr:B->B) x IN w}`; `w:B->bool`]
     CURVE_RAMIFICATION_INDEX_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l:B ring`; `h:A->B`; `fr:B->B`;
                   `{x | x IN ring_carrier l /\ (fr:B->B) x IN w}`; `w:B->bool`]
     CURVE_RAMIFICATION_INDEX_ORD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `t:B` STRIP_ASSUME_TAC)
      (LABEL_TAC "min")) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(e:num) <= q` ASSUME_TAC THENL
     [SUBGOAL_THEN `?x1:B. x1 IN ring_carrier l /\ fr x1 = ring_pow l u q`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(x1:B = ring_0 l)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `(fr:B->B) x1 = ring_pow l u q` THEN
        ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
        ASM_SIMP_TAC[FIELD_POW_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `u:B`;
                     `q:num`] CURVE_ORD_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&e <= curve_ord l w ((fr:B->B) x1)` MP_TAC THENL
       [USE_THEN "min" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LT; LT_NZ];
        ASM_REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_LE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `?y:B. y IN ring_carrier l /\ (fr:B->B) t = ring_pow l y q`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(y:B = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(fr:B->B) t = ring_pow l y q` THEN
      ASM_REWRITE_TAC[RING_POW_ZERO] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> concl th = `(fr:B->B) (ring_0 l) = ring_0 l`)) THEN
      ASM_SMT_TAC[ring_monomorphism; RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`;
                   `q:num`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l w ((fr:B->B) t) = &e` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:num) <= e` MP_TAC THENL
     [MATCH_MP_TAC ar1 THEN EXISTS_TAC `curve_ord l w (y:B)` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `(e:num) <= q` THEN ARITH_TAC]) in
  prove
   (`!k l (h:A->B) fr q w.
          field_extension (k,l) h /\ ring_homomorphism (l,l) fr /\
          (!c. c IN ring_carrier k ==> fr (h c) = h c) /\
          (!x. x IN ring_carrier l
               ==> ?y. y IN ring_carrier l /\ fr y = ring_pow l x q) /\
          (!y. y IN ring_carrier l
               ==> ?x. x IN ring_carrier l /\ fr y = ring_pow l x q) /\
          ~(q = 0) /\ curve_place (k,l) h w
          ==> ramification_index
               (subring_generated l {x | x IN ring_carrier l /\ fr x IN w},
                subring_generated l w) fr
               {y | y IN w /\ (y = ring_0 l \/ ~(ring_inv l y IN w))} = q`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `fr:B->B`; `q:num`;
                   `w:B->bool`] c5_ram_core) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
      CURVE_ORD_EQ_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `u:B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`;
                   `ring_0 l:B`; `2`] CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[RING_POW_ZERO; ARITH_EQ; RING_0] THEN
    INT_ARITH_TAC);;
