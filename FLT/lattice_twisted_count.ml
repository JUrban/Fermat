(* ========================================================================= *)
(* Lattice trees: twisted unit orbital counts.                               *)
(*                                                                           *)
(* The twisted norm sigma_norm_pow G s n x = x s(x) ... s^(n-1)(x) with its  *)
(* basic properties, twisted actions on lattices, and the finite-field facts *)
(* the twisted counts use: for a finite field extension l/k of degree n and  *)
(* f in its Galois group, if the norm x f(x) ... f^(n-1)(x) of every x in l  *)
(* lies in k, then f has order n (GALOIS_GROUP_FINITE_FIELD_NORM_ORDER).     *)
(* The file needs FLT/lattice_unit_orbital.ml and Library/finite_fields.ml.  *)
(*                                                                           *)
(* The anisotropic statement TWISTED_UNIT_ORBITAL_COUNT_ANISOTROPIC with its *)
(* helpers: base change of lattice vertices, Galois-fixed vertices and the   *)
(* first step to them, Hilbert 90 for sigma_norm_pow, residue cocycles, odd  *)
(* and even descent, the depth-zero and positive-depth counts.               *)
(* ========================================================================= *)
(* Pruned for this repository: 106 of 108 theorems of this file are kept.    *)

needs "FLT/lattice_unit_orbital.ml";;
needs "Library/finite_fields.ml";;

(* ------------------------------------------------------------------------- *)
(* Geometric sums and gcds.                                                  *)
(* ------------------------------------------------------------------------- *)

(* General lemmas. *)

let NSUM_GP_LT = prove
 (`!(q:num) (n:num).
        (q - 1) * nsum {i:num | i < n} (\i. q EXP i) = q EXP n - 1`,
  GEN_TAC THEN ASM_CASES_TAC `q = 0` THENL
   [ASM_REWRITE_TAC[EXP_ZERO; SUB_0; MULT_CLAUSES] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; NSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
               LT_REFL; MULT_CLAUSES; EXP; SUB_REFL; LEFT_ADD_DISTRIB] THEN
  SUBGOAL_THEN `~((q:num) EXP n = 0)` MP_TAC THENL
   [ASM_REWRITE_TAC[EXP_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `?r:num. q = r + 1` (X_CHOOSE_THEN `r:num` SUBST_ALL_TAC)
  THENL [EXISTS_TAC `(q:num) - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD_SUB; RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
  SPEC_TAC(`(r + 1) EXP n`,`w:num`) THEN ARITH_TAC);;

let MULT_SUB_1_LT_EXP_SUB_1 = prove
 (`!(q:num) (d:num). 2 <= q /\ 2 <= d ==> d * (q - 1) < q EXP d - 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?e:num. d = e + 2` (X_CHOOSE_THEN `e:num` SUBST1_TAC)
  THENL [EXISTS_TAC `(d:num) - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?r:num. q = r + 2` (X_CHOOSE_THEN `r:num` SUBST1_TAC)
  THENL [EXISTS_TAC `(q:num) - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_binary "<=" o concl))) THEN
  REWRITE_TAC[ARITH_RULE `(r + 2) - 1 = r + 1`] THEN
  SPEC_TAC(`e:num`,`e:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; EXP_2; LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB;
                MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC e + 2 = SUC(e + 2)`; EXP] THEN
  SPEC_TAC(`(r + 2) EXP (e + 2)`,`w:num`) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_CLAUSES] THEN
  ARITH_TAC);;

let GCD_MULT_DIV_GCD = prove
 (`!(n:num) (t:num).
        ~(n = 0) ==> ~(gcd(n,t) = 0) /\ n = gcd(n,t) * n DIV gcd(n,t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(gcd(n:num,t) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GCD_ZERO]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`gcd(n:num,t)`; `n:num`] DIVIDES_DIV_MULT) THEN
  REWRITE_TAC[NUMBER_RULE `gcd(n:num,t) divides n`] THEN
  MESON_TAC[MULT_SYM]);;

(* ------------------------------------------------------------------------- *)
(* Orders and images of powers in groups.                                    *)
(* ------------------------------------------------------------------------- *)

(* General lemmas. *)

let GROUP_ELEMENT_ORDER_POW_GCD = prove
 (`!(G:A group) (x:A) (t:num).
        x IN group_carrier G /\ ~(group_element_order G x = 0)
        ==> group_element_order G (group_pow G x t) =
            group_element_order G x DIV gcd(group_element_order G x,t)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_POW_GEN] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[GCD_0] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_REFL THEN ASM_REWRITE_TAC[]);;

let GROUP_POW_IMAGE_GCD = prove
 (`!(G:A group) (x:A) (t:num).
        x IN group_carrier G /\ ~(group_element_order G x = 0)
        ==> IMAGE (\i. group_pow G (group_pow G x t) i)
                  {i:num | i < group_element_order G x DIV
                               gcd(group_element_order G x,t)} =
            IMAGE (\j. group_pow G x (gcd(group_element_order G x,t) * j))
                  {j:num | j < group_element_order G x DIV
                               gcd(group_element_order G x,t)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `t:num`]
    GROUP_ELEMENT_ORDER_POW_GCD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`group_element_order G (x:A)`; `t:num`]
   (NUMBER_RULE `!a b:num. gcd(a,b) divides a /\ gcd(a,b) divides b`)) THEN
  MP_TAC(ISPECL [`group_element_order G (x:A)`; `t:num`] GCD_MULT_DIV_GCD) THEN
  UNDISCH_TAC `~(group_element_order G (x:A) = 0)` THEN
  ABBREV_TAC `n = group_element_order G (x:A)` THEN
  ABBREV_TAC `e = gcd(n:num,t)` THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
    (X_CHOOSE_THEN `u:num` SUBST_ALL_TAC) o REWRITE_RULE[divides]) THEN
  SUBGOAL_THEN `((e:num) * m) DIV e = m` (fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL [ASM_SIMP_TAC[DIV_MULT]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(m:num = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(u * i) MOD m` THEN ASM_REWRITE_TAC[MOD_LT_EQ] THEN
    ASM_SIMP_TAC[GROUP_POW_POW; GROUP_POW_EQ] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!b:num. (u * i == b) (mod m)
              ==> ((e * u) * i == e * b) (mod (e * m))`) THEN
    REWRITE_TAC[CONG_RMOD; CONG_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `!a b c:num. a = c /\ b = c ==> a = b`) THEN
  EXISTS_TAC `CARD {i:num | i < m}` THEN CONJ_TAC THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THENL
   [ASM_SIMP_TAC[GROUP_POW_EQ; GROUP_POW] THEN MESON_TAC[CONG_IMP_EQ];
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(e:num) * a`; `(e:num) * b`; `(e:num) * m`]
      CONG_IMP_EQ) THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL; EQ_MULT_LCANCEL] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `group_pow G (x:A) (e * a) = group_pow G x (e * b)` THEN
    ASM_SIMP_TAC[GROUP_POW_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Products in rings.                                                        *)
(* ------------------------------------------------------------------------- *)

(* General lemmas. *)

let RING_PRODUCT_PERIODIC = prove
 (`!(r:B ring) (f:num->B) (m:num) (d:num).
        (!i. f(i + m) = f i)
        ==> ring_product r {i:num | i < d * m} f =
            ring_pow r (ring_product r {i:num | i < m} f) d`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!(e:num) (i:num). (f:num->B)(i + e * m) = f i`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; ADD_ASSOC];
    ALL_TAC] THEN
  SPEC_TAC(`d:num`,`d:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; LT; EMPTY_GSPEC; RING_PRODUCT_CLAUSES;
                ring_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{i:num | i < SUC d * m} =
    {i:num | i < d * m} UNION IMAGE (\i:num. i + d * m) {i:num | i < m}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; MULT_CLAUSES] THEN
    X_GEN_TAC `x:num` THEN EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `(x:num) < d * m` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `(x:num) - d * m` THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_NUMSEG_LT; FINITE_IMAGE] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o
    rand o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[o_DEF; ETA_AX; ring_pow] THEN
  SIMP_TAC[RING_MUL_SYM; RING_PRODUCT; RING_POW]);;

let RING_PRODUCT_IMAGE_APPLY = prove
 (`!(r:B ring) (p:num->B->B) (s:num->bool) (z:B).
        (!i j. i IN s /\ j IN s /\ p i = p j ==> i = j)
        ==> ring_product r s (\i. p i z) =
            ring_product r (IMAGE p s) (\w. w z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `p:num->B->B`; `\w:B->B. w z`; `s:num->bool`]
    RING_PRODUCT_IMAGE) THEN
  ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Galois groups of finite fields: Frobenius powers and norms.               *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_EXTENSION_CARD_EXP = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (n:num).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        CARD(ring_carrier l) = CARD(ring_carrier k) EXP n
        ==> FINITE(ring_carrier k) /\ 2 <= CARD(ring_carrier k) /\
            extension_degree(k,l) h = n /\ ~(n = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(ring_carrier(k:A ring))` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension; FINITE_RING_MONOMORPHIC_PREIMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 <= CARD(ring_carrier(k:A ring)) /\ 2 <= CARD(ring_carrier(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_FIELD_CARD_GE_2; field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `2 <= CARD(ring_carrier(l:B ring))` THEN
    ASM_REWRITE_TAC[EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] CARD_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[EQ_EXP] THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> ~(q = 0) /\ ~(q = 1)`] THEN
  MESON_TAC[]);;

(* Twin of GALOIS_GROUP_POW_ITER in FLT/hilbert94.ml (same statement; the    *)
(* hilbert94 closure pulls in much of ANT).                                  *)
let GALOIS_GROUP_POW_EQ_ITER = prove
 (`!(h:A->B) k l f. group_pow (galois_group (k,l) h) f = \n. ITER n f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; BETA_THM] THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; GALOIS_GROUP; FUN_EQ_THM; ITER; I_THM; o_THM]);;

let FINITE_FIELD_RING_POW_FIXED_CONG = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (g:B) (a:num).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        g IN ring_carrier l /\ ~(ring_order l g = 0) /\
        ring_pow l g a IN IMAGE h (ring_carrier k)
        ==> (a * CARD(ring_carrier k) == a) (mod (ring_order l g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP] THEN
  DISCH_THEN(MP_TAC o SPEC `y:A` o last o CONJUNCTS o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW; RING_POW_EQ_GEN]);;

let GALOIS_GROUP_FROBENIUS_POW_ORBIT_PRODUCT = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (t:num) (x:B).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        ~(extension_degree(k,l) h = 0) /\ x IN ring_carrier l
        ==> ring_product l
             {i:num | i < extension_degree(k,l) h DIV
                          gcd(extension_degree(k,l) h,t)}
             (\i. group_pow (galois_group(k,l) h)
                   (group_pow (galois_group(k,l) h)
                     (\y. if y IN ring_carrier l
                          then ring_pow l y (CARD(ring_carrier k)) else y) t)
                   i x) =
            ring_pow l x
             (nsum {j:num | j < extension_degree(k,l) h DIV
                                gcd(extension_degree(k,l) h,t)}
                   (\j. CARD(ring_carrier k) EXP
                        (gcd(extension_degree(k,l) h,t) * j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fr = \y:B. if y IN ring_carrier l
                         then ring_pow l y (CARD(ring_carrier(k:A ring)))
                         else y` THEN
  ABBREV_TAC `n = extension_degree(k,l) (h:A->B)` THEN STRIP_TAC THEN
  ABBREV_TAC `e = gcd(n:num,t)` THEN ABBREV_TAC `m = n DIV e` THEN
  MP_TAC(ISPECL [`n:num`; `t:num`] GCD_MULT_DIV_GCD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `fr:B->B`; `t:num`]
    GROUP_ELEMENT_ORDER_POW_GCD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`l:B ring`;
    `\i:num. group_pow (galois_group(k,l) (h:A->B))
              (group_pow (galois_group(k,l) h) fr t) i`;
    `{i:num | i < m}`; `x:B`] RING_PRODUCT_IMAGE_APPLY)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW_EQ; GROUP_POW] THEN
    MESON_TAC[CONG_IMP_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `fr:B->B`; `t:num`]
    GROUP_POW_IMAGE_GCD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`l:B ring`;
    `\j:num. group_pow (galois_group(k,l) (h:A->B)) fr (e * j)`;
    `{j:num | j < m}`; `x:B`] RING_PRODUCT_IMAGE_APPLY)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(e:num) * a`; `(e:num) * b`; `(e:num) * m`]
      CONG_IMP_EQ) THEN
    ASM_REWRITE_TAC[LT_MULT_LCANCEL; EQ_MULT_LCANCEL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  EXPAND_TAC "fr" THEN REWRITE_TAC[GALOIS_GROUP_POW_RING_POW] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_PRODUCT_NSUM; FINITE_NUMSEG_LT]);;

let GALOIS_GROUP_FINITE_FIELD_NORM_ORDER = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (f:B->B).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        CARD(ring_carrier l) = CARD(ring_carrier k) EXP n /\
        f IN group_carrier(galois_group(k,l) h) /\
        (!x. x IN ring_carrier l
             ==> ring_product l {i:num | i < n} (\i. ITER i f x) IN
                 IMAGE h (ring_carrier k))
        ==> group_element_order (galois_group(k,l) h) f = n`,
  let lemma_cong = prove
   (`!(a:num) (d:num) (z:num).
          (a * (d + 1) == a) (mod z) ==> z divides (a * d)`,
    NUMBER_TAC) in
  let lemma_exp = prove
   (`!(q:num) (e:num).
          2 <= q /\ 2 <= e /\ (q EXP e - 1) divides (e * (q - 1)) ==> F`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `e:num`] MULT_SUB_1_LT_EXP_SUB_1) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    REWRITE_TAC[MULT_EQ_0] THEN
    UNDISCH_TAC `2 <= (q:num)` THEN UNDISCH_TAC `2 <= (e:num)` THEN
    SPEC_TAC(`(e:num) * (q - 1)`,`a:num`) THEN
    SPEC_TAC(`(q:num) EXP e - 1`,`b:num`) THEN
    ARITH_TAC) in
  let lemma_arith = prove
   (`!(q:num) (e:num) (m:num).
          2 <= q /\ ~(e = 0) /\ ~(m = 0) /\
          ((nsum {j:num | j < m} (\j. q EXP (e * j)) * e) * q ==
           nsum {j:num | j < m} (\j. q EXP (e * j)) * e)
          (mod (q EXP (e * m) - 1))
          ==> e = 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`(q:num) EXP e`; `m:num`] NSUM_GP_LT) THEN
    REWRITE_TAC[EXP_EXP] THEN
    ABBREV_TAC `w = nsum {j:num | j < m} (\j. q EXP (e * j))` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~((q:num) EXP (e * m) - 1 = 0)` ASSUME_TAC THENL
     [REWRITE_TAC[ARITH_RULE `(x:num) - 1 = 0 <=> x = 0 \/ x = 1`;
                  EXP_EQ_0; EXP_EQ_1; MULT_EQ_0] THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `2 <= (q:num)` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((w:num) = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `(q EXP e - 1) * w = q EXP (e * m) - 1` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    MP_TAC(SPECL [`(w:num) * e`; `(q:num) - 1`; `(q:num) EXP (e * m) - 1`]
      lemma_cong) THEN
    ASM_SIMP_TAC[SUB_ADD; ARITH_RULE `2 <= (q:num) ==> 1 <= q`] THEN
    UNDISCH_TAC `(q EXP e - 1) * w = q EXP (e * m) - 1` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `((w:num) * e) * (q - 1) = (e * (q - 1)) * w` SUBST1_TAC
    THENL [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
    ASM_SIMP_TAC[DIVIDES_RMUL2_EQ] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(e:num) = 1` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`q:num`; `e:num`] lemma_exp) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~((e:num) = 0)` THEN UNDISCH_TAC `~((e:num) = 1)` THEN
    ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:B ring` FINITE_FIELD_PRIMITIVE_ROOT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
    FINITE_FIELD_EXTENSION_CARD_EXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `f:B->B`]
    GALOIS_GROUP_FINITE_FIELD_FROBENIUS_POW) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `fr = \y:B. if y IN ring_carrier l
                         then ring_pow l y (CARD(ring_carrier(k:A ring)))
                         else y` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  STRIP_TAC THEN
  ABBREV_TAC `e = gcd(n:num,t)` THEN ABBREV_TAC `m = n DIV e` THEN
  MP_TAC(ISPECL [`n:num`; `t:num`] GCD_MULT_DIV_GCD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(m:num = 0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~((e:num) * m = 0)` THEN REWRITE_TAC[MULT_EQ_0] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `fr:B->B`; `t:num`]
    GROUP_ELEMENT_ORDER_POW_GCD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(e:num) = 1` (fun th -> REWRITE_TAC[th; MULT_CLAUSES]) THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(k:A ring)) EXP (e * m) - 1 = 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `(x:num) - 1 = 0 <=> x = 0 \/ x = 1`;
                EXP_EQ_0; EXP_EQ_1] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `2 <= CARD(ring_carrier(k:A ring))` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC lemma_arith THEN
  MAP_EVERY EXISTS_TAC [`CARD(ring_carrier(k:A ring))`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `g:B`;
    `nsum {j:num | j < m} (\j. CARD(ring_carrier(k:A ring)) EXP (e * j)) *
     e`] FINITE_FIELD_RING_POW_FIXED_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check
    (free_in `IMAGE (h:A->B) (ring_carrier k)` o concl)) THEN
  REWRITE_TAC[GSYM(BETA_RULE(AP_THM (ISPECL [`h:A->B`; `k:A ring`;
    `l:B ring`; `group_pow (galois_group(k,l) (h:A->B)) fr t`]
    GALOIS_GROUP_POW_EQ_ITER) `i:num`))] THEN
  MP_TAC(BETA_RULE(ISPECL [`l:B ring`;
    `\i:num. group_pow (galois_group(k,l) (h:A->B))
              (group_pow (galois_group(k,l) h) fr t) i (g:B)`;
    `m:num`; `e:num`] RING_PRODUCT_PERIODIC)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN AP_THM_TAC THEN
    ASM_SIMP_TAC[GROUP_POW_EQ; GROUP_POW] THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `t:num`; `g:B`]
    GALOIS_GROUP_FROBENIUS_POW_ORBIT_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_POW_POW]);;

let GALOIS_GROUP_ITER_EQ_IMP_EQ = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (f:B->B) (i:num) (j:num).
        f IN group_carrier(galois_group(k,l) h) /\
        group_element_order (galois_group(k,l) h) f = n /\
        i < n /\ j < n /\
        (!x. x IN ring_carrier l ==> ITER i f x = ITER j f x)
        ==> i = j`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!(m:num) (y:B). ~(y IN ring_carrier l) ==> ITER m (f:B->B) y = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `f:B->B`; `m:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER] THEN
    REWRITE_TAC[IN_GALOIS_GROUP; permutes] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `f:B->B`; `i:num`; `j:num`]
    GROUP_POW_EQ) THEN
  ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:B` THEN
  ASM_CASES_TAC `(x:B) IN ring_carrier l` THEN ASM_SIMP_TAC[]);;

let GALOIS_GROUP_FINITE_FIELD_ITER_IMAGE = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (f:B->B).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        CARD(ring_carrier l) = CARD(ring_carrier k) EXP n /\
        f IN group_carrier(galois_group(k,l) h) /\
        group_element_order (galois_group(k,l) h) f = n
        ==> IMAGE (\i. ITER i f) {i:num | i < n} =
            group_carrier(galois_group(k,l) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
    FINITE_FIELD_EXTENSION_CARD_EXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(k,l) (h:A->B)) SUBSET
    IMAGE (group_pow (galois_group(k,l) h)
            (\x. if x IN ring_carrier l
                 then ring_pow l x (CARD(ring_carrier k)) else x))
          {t:num | t < n}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `g:B->B`]
      GALOIS_GROUP_FINITE_FIELD_FROBENIUS_POW) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k,l) (h:A->B)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      FINITE_SUBSET)) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(group_carrier(galois_group(k,l) (h:A->B))) <= n`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC(ARITH_RULE `(b:num) <= n ==> (a:num) <= b ==> a <= n`) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_LE o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ITER m (f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`galois_group(k,l) (h:A->B)`; `f:B->B`; `m:num`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\i. ITER i (f:B->B)) {i:num | i < n} SUBSET
    group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (\i. ITER i (f:B->B)) {i:num | i < n}) = n`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_ITER_EQ_IMP_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `f:B->B`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`IMAGE (\i. ITER i (f:B->B)) {i:num | i < n}`;
                 `group_carrier(galois_group(k,l) (h:A->B))`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[]);;

let GALOIS_GROUP_FINITE_FIELD_ITER_NORM = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (f:B->B) (x:B).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        CARD(ring_carrier l) = CARD(ring_carrier k) EXP n /\
        f IN group_carrier(galois_group(k,l) h) /\
        group_element_order (galois_group(k,l) h) f = n /\
        x IN ring_carrier l
        ==> ring_product l {i:num | i < n} (\i. ITER i f x) =
            h(algebra_norm(k,l) h x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`]
    FINITE_FIELD_EXTENSION_CARD_EXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`] GALOIS_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`l:B ring`; `\i:num. ITER i (f:B->B)`;
    `{i:num | i < n}`; `x:B`] RING_PRODUCT_IMAGE_APPLY)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_ITER_EQ_IMP_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `f:B->B`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `f:B->B`]
    GALOIS_GROUP_FINITE_FIELD_ITER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`;
    `\x:B. if x IN ring_carrier l
           then ring_pow l x (CARD(ring_carrier(k:A ring))) else x`]
    GALOIS_GROUP_FINITE_FIELD_ITER_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(BETA_RULE(ISPECL [`l:B ring`;
    `\i:num. ITER i (\x:B. if x IN ring_carrier l
                           then ring_pow l x (CARD(ring_carrier(k:A ring)))
                           else x)`;
    `{i:num | i < n}`; `x:B`] RING_PRODUCT_IMAGE_APPLY)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_GROUP_ITER_EQ_IMP_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`;
      `\x:B. if x IN ring_carrier l
             then ring_pow l x (CARD(ring_carrier(k:A ring))) else x`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `!i. ITER i (\x:B. if x IN ring_carrier l
                      then ring_pow l x (CARD(ring_carrier(k:A ring)))
                      else x) =
        (\x. if x IN ring_carrier l
             then ring_pow l x (CARD(ring_carrier k) EXP i) else x)`
  (fun th -> ASM_REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
      `CARD(ring_carrier(k:A ring))`; `i:num`] GALOIS_GROUP_POW_RING_POW) THEN
    REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRA_NORM_FINITE_FIELD_POW] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(CARD(ring_carrier(k:A ring)) EXP n - 1) DIV (CARD(ring_carrier k) - 1) =
    nsum {i:num | i < n} (\i. CARD(ring_carrier k) EXP i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM NSUM_GP_LT] THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[RING_PRODUCT_NSUM; FINITE_NUMSEG_LT]]);;

let GALOIS_GROUP_FINITE_FIELD_ITER_NORM_SURJECTIVE = prove
 (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (f:B->B) (m:A).
        field_extension(k,l) h /\ FINITE(ring_carrier l) /\
        CARD(ring_carrier l) = CARD(ring_carrier k) EXP n /\
        f IN group_carrier(galois_group(k,l) h) /\
        group_element_order (galois_group(k,l) h) f = n /\
        m IN ring_carrier k /\ ~(m = ring_0 k)
        ==> ?x. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                ring_product l {i:num | i < n} (\i. ITER i f x) = h m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
    ALGEBRA_NORM_SURJECTIVE_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `m:A` o GEN_REWRITE_RULE I [EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GALOIS_GROUP_FINITE_FIELD_ITER_NORM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The twisted norm sigma_norm_pow.                                          *)
(* ------------------------------------------------------------------------- *)

let sigma_norm_pow = new_recursive_definition num_RECURSION
 `(!(G:A group) (s:A->A) (x:A). sigma_norm_pow G s 0 x = group_id G) /\
  (!(G:A group) (s:A->A) (n:num) (x:A).
        sigma_norm_pow G s (SUC n) x =
        group_mul G x (s(sigma_norm_pow G s n x)))`;;

let SIGMA_NORM_POW_IN_CARRIER = prove
 (`!(G:A group) (s:A->A) (n:num) (x:A).
        (!y. y IN group_carrier G ==> s y IN group_carrier G) /\
        x IN group_carrier G
        ==> sigma_norm_pow G s n x IN group_carrier G`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[sigma_norm_pow; GROUP_ID] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let SIGMA_NORM_ITER_IN_CARRIER = prove
 (`!(G:A group) (s:A->A) (m:num) (y:A).
        (!z. z IN group_carrier G ==> s z IN group_carrier G) /\
        y IN group_carrier G
        ==> ITER m s y IN group_carrier G`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[ITER] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let SIGMA_NORM_POW_1 = prove
 (`!(G:A group) (s:A->A) (x:A).
        group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> sigma_norm_pow G s 1 x = x`,
  REWRITE_TAC[group_homomorphism] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[num_CONV `1`; sigma_norm_pow; GROUP_MUL_RID]);;

let SIGMA_NORM_POW_ADD = prove
 (`!(G:A group) (s:A->A) (m:num) (n:num) (x:A).
        group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> sigma_norm_pow G s (m + n) x =
            group_mul G (sigma_norm_pow G s m x)
                        (ITER m s (sigma_norm_pow G s n x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!k:num. sigma_norm_pow G s k (x:A) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!(k:num) (y:A). y IN group_carrier G
                                ==> ITER k s y IN group_carrier G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_NORM_ITER_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num. s(ITER k s (sigma_norm_pow G s n (x:A))) IN group_carrier G /\
            s(sigma_norm_pow G s k x) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES; sigma_norm_pow; ITER; GROUP_MUL_LID] THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

let SIGMA_NORM_POW_COMMUTE = prove
 (`!(G:A group) (s:A->A) (n:num) (x:A).
        group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> group_mul G x (s(sigma_norm_pow G s n x)) =
            group_mul G (sigma_norm_pow G s n x) (ITER n s x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `1:num`; `x:A`]
    SIGMA_NORM_POW_ADD) THEN
  ASM_SIMP_TAC[SIGMA_NORM_POW_1; GSYM ADD1; sigma_norm_pow]);;

let SIGMA_NORM_POW_HOM = prove
 (`!(G:A group) (G':B group) (f:A->B) (s:A->A) (s':B->B) (n:num) (x:A).
        group_homomorphism (G,G') f /\
        (!y. y IN group_carrier G ==> s y IN group_carrier G) /\
        (!y. y IN group_carrier G ==> f(s y) = s'(f y)) /\
        x IN group_carrier G
        ==> f(sigma_norm_pow G s n x) = sigma_norm_pow G' s' n (f x)`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k:num. sigma_norm_pow G s k (x:A) IN group_carrier G /\
            s(sigma_norm_pow G s k x) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `sigma_norm_pow G s k (x:A) IN group_carrier G`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[sigma_norm_pow]);;

let SIGMA_NORM_POW_SIGMA_CONJ = prove
 (`!(G:A group) (s:A->A) (n:num) (a:A) (x:A).
        group_homomorphism (G,G) s /\
        a IN group_carrier G /\ x IN group_carrier G
        ==> sigma_norm_pow G s n
              (group_mul G (group_inv G a) (group_mul G x (s a))) =
            group_mul G (group_inv G a)
              (group_mul G (sigma_norm_pow G s n x) (ITER n s a))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!b1 b2 b3 b4 b5:A.
        b1 IN group_carrier G /\ b2 IN group_carrier G /\
        b3 IN group_carrier G /\ b4 IN group_carrier G /\
        b5 IN group_carrier G
        ==> group_mul G (group_mul G (group_inv G b1) (group_mul G b2 b3))
                        (group_mul G (group_inv G b3) (group_mul G b4 b5)) =
            group_mul G (group_inv G b1) (group_mul G (group_mul G b2 b4) b5)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_inv G (b1:A) IN group_carrier G /\
      group_inv G (b3:A) IN group_carrier G /\
      group_mul G (b4:A) b5 IN group_carrier G /\
      group_mul G (group_inv G b3) (group_mul G (b4:A) b5) IN
      group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID; GROUP_MUL;
                 GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:num. sigma_norm_pow G s k (x:A) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:num. ITER k s (a:A) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SIGMA_NORM_ITER_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num. s(sigma_norm_pow G s k (x:A)) IN group_carrier G /\
            s(ITER k s (a:A)) IN group_carrier G`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) a IN group_carrier G /\ group_inv G (a:A) IN group_carrier G /\
    group_inv G ((s:A->A) a) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[sigma_norm_pow; ITER; GROUP_MUL_LID; GROUP_MUL_LINV;
               GROUP_MUL; GROUP_INV]);;

(* ------------------------------------------------------------------------- *)
(* Twisted actions and iterated lattice automorphisms.                       *)
(* ------------------------------------------------------------------------- *)

let TWISTED_ACTION_ITER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (e:A^2^2) (s:A->A) (n:num)
    (x:(A^2->bool)->bool).
        ring_homomorphism(R,K) h /\ ring_homomorphism(K,K) s /\
        ring_matrix K e /\ x IN lattice_vertices (R,K) h
        ==> ITER n (lattice_vertex_twisted_action K e s) x =
            lattice_vertex_action K
             (sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n e)
             (lattice_vertex_gal_action (ITER n s) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k:num. ring_homomorphism(K,K) (ITER k (s:A->A))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; RING_HOMOMORPHISM_I] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num. ring_matrix K (sigma_norm_pow (general_linear_group K)
                            (ring_matrix_map s) k (e:A^2^2))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1;
                RING_MATRIX_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM lattice_vertex_twisted_action] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[ITER_POINTLESS; I_THM; LATTICE_VERTEX_TWISTED_ACTION_I;
                sigma_norm_pow; GENERAL_LINEAR_GROUP] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_1 K:A`;
                   `x:(A^2->bool)->bool`] LATTICE_VERTEX_ACTION_SCALAR) THEN
    ASM_REWRITE_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    REWRITE_TAC[ITER] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `e:A^2^2`;
      `sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n
        (e:A^2^2)`;
      `s:A->A`; `ITER n (s:A->A)`; `x:(A^2->bool)->bool`]
      LATTICE_VERTEX_TWISTED_ACTION_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; ITER_POINTLESS]]);;

let TWISTED_FIXED_SUBSET_FIXED = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (e:A^2^2) (s:A->A) (n:num).
        ring_homomorphism(R,K) h /\ ring_homomorphism(K,K) s /\
        ring_matrix K e /\ (!y. y IN ring_carrier K ==> ITER n s y = y)
        ==> twisted_fixed_vertex_set (R,K) h e s SUBSET
            fixed_vertex_set (R,K) h
             (sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n e)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; twisted_fixed_vertex_set; IN_FIXED_VERTEX_SET;
              IN_ELIM_THM] THEN
  X_GEN_TAC `x:(A^2->bool)->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lattice_vertex_gal_action (ITER n (s:A->A)) x = x`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LATTICE_VERTEX_GAL_ACTION_I] THEN
    REWRITE_TAC[lattice_vertex_gal_action] THEN
    MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `L:A^2->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
    MP_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        FULL_LATTICE_IMP_SUBSET) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `x:(A^2->bool)->bool`] LATTICE_VERTICES_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
    DISCH_TAC THEN MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `v:A^2` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `e:A^2^2`; `s:A->A`;
                 `n:num`; `x:(A^2->bool)->bool`] TWISTED_ACTION_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC ITER_FIXPOINT THEN ASM_REWRITE_TAC[]);;

let LATTICE_INTEGRAL_AUT_ITER_I = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (s:A->A) (s':B->B) (n:num).
        lattice_integral_aut ((R,K),h) (s,s') /\
        field_of_fractions (R,K) h /\
        (!x. x IN ring_carrier R ==> ITER n s' x = x)
        ==> !y. y IN ring_carrier K ==> ITER n s y = y`,
  REWRITE_TAC[lattice_integral_aut; ring_automorphism; field_of_fractions] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,K) (s:A->A) /\ ring_homomorphism(R,R) (s':B->B) /\
    ring_homomorphism(R,K) (h:B->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:num. ring_homomorphism(K,K) (ITER k (s:A->A))`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER_POINTLESS; RING_HOMOMORPHISM_I] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:B. r IN ring_carrier R ==> ITER n (s:A->A) ((h:B->A) r) = h r`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_carrier R:B->bool`; `h:B->A`; `s':B->B`; `s:A->A`]
      ITER_INTERTWINE_INVARIANT) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      UNDISCH_TAC `!x:B. x IN ring_carrier R ==> ITER n s' x = x` THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!x:A. x IN ring_carrier K
          ==> ?a b. a IN ring_carrier R /\ b IN ring_carrier R /\
                    ~(b = ring_0 R) /\ ring_mul K ((h:B->A) b) x = h a` THEN
  DISCH_THEN(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(h:B->A) a IN ring_carrier K /\ (h:B->A) b IN ring_carrier K /\
    ITER n (s:A->A) y IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `R:B ring`; EXISTS_TAC `R:B ring`; EXISTS_TAC `K:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `b:B`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`K:A ring`; `(h:B->A) b`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `ITER n (s:A->A)`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`(h:B->A) b`; `y:A`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Base change of lattice vertices and Galois-fixed vertices.                *)
(* ------------------------------------------------------------------------- *)

let LATTICE_VERTEX_GAL_ACTION_BASE_CHANGE =
  let LATTICE_BASE_CHANGE_GAL_FIXED = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (L:A^2->bool).
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h' /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          full_lattice (R,K) h L
          ==> IMAGE (\v:C^2. (lambda i. s(v$i)):C^2)
                    (lattice_base_change (R',K') h' j L) =
              lattice_base_change (R',K') h' j L`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP LATTICE_INTEGRAL_AUT_IMP_HOM) THEN
    SUBGOAL_THEN
     `!M. full_lattice (R',K') (h':D->C) M
          ==> IMAGE (\v:C^2. (lambda i. (s:C->C)(v$i)):C^2) M =
              lattice_base_change (R',K') h' s M`
    ASSUME_TAC THENL
     [X_GEN_TAC `M:C^2->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                     `M:C^2->bool`] FULL_LATTICE_GAL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[full_lattice] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      REWRITE_TAC[lattice_base_change] THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF; MODULE_LATTICE_MODULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `L:A^2->bool`]
      FULL_LATTICE_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [lattice_base_change] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `IMAGE (\v:A^2. (lambda i. (j:A->C)(v$i)):C^2) L`]
      LATTICE_BASE_CHANGE_SPAN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                     `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`]
        LATTICE_INTEGRAL_HOM_VECTOR_MAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[group_homomorphism] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
      FULL_LATTICE_IMP_SUBSET) THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[lattice_base_change] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:A^2. x IN u ==> (f:A^2->C^2) x = g x) ==> IMAGE f u = IMAGE g u`) THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
      FULL_LATTICE_IMP_SUBSET) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector] THEN
    DISCH_TAC THEN X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (x:(A^2->bool)->bool).
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h' /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          x IN lattice_vertices (R,K) h
          ==> lattice_vertex_gal_action s (vertex_base_change (R',K') h' j x) =
              vertex_base_change (R',K') h' j x`,
    REPEAT GEN_TAC THEN REWRITE_TAC[lattice_vertices; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `L:A^2->bool`]
      VERTEX_BASE_CHANGE_VERTEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `L:A^2->bool`]
      FULL_LATTICE_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `lattice_base_change (R',K') (h':D->C) (j:A->C) L`]
      LATTICE_VERTEX_GAL_ACTION_VERTEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`;
                   `L:A^2->bool`] LATTICE_BASE_CHANGE_GAL_FIXED) THEN
    ASM_REWRITE_TAC[]);;

let LATTICE_BASE_CHANGE_STANDARD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D).
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h'
        ==> lattice_base_change (R',K') h' j (standard_lattice (R,K) h) =
            standard_lattice (R',K') h'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  ASM_SIMP_TAC[STANDARD_LATTICE_EQ_SPAN] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`;
                 `IMAGE (ring_vector_basis (K:A ring):num->A^2)
                        (1..dimindex(:2))`]
    LATTICE_BASE_CHANGE_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM;
                    RING_VECTOR_RING_VECTOR_BASIS];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:num. x IN u ==> (f:num->C^2) x = g x) ==> IMAGE f u = IMAGE g u`) THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; ring_vector_basis] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

let VERTEX_BASE_CHANGE_STANDARD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D).
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h'
        ==> vertex_base_change (R',K') h' j
              (standard_lattice_vertex (R,K) h) =
            standard_lattice_vertex (R',K') h'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[standard_lattice_vertex] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`]
    LATTICE_BASE_CHANGE_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VERTEX_BASE_CHANGE_VERTEX THEN EXISTS_TAC `j':B->D` THEN
  ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE]);;

let LATTICE_VERTEX_WITHIN_STANDARD_FIXED = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (c:B^2^2) (u:B) (Y:B^2^2)
    (d:num) x.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
        ring_matrix R Y /\
        c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y) /\
        lattice_vertex_within (R,K) h (h p) d
          (standard_lattice_vertex (R,K) h) x
        ==> x IN fixed_vertex_set (R,K) h (ring_matrix_map h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (is_var o lhs o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ (u:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (c:B^2^2) /\ ring_unit R (ring_matrix_det R c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:B^2^2) IN group_carrier(general_linear_group R)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lattice_vertex_within]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`L:A^2->bool`; `M:A^2->bool`] THEN
  REWRITE_TAC[lattice_within] THEN STRIP_TAC THEN
  UNDISCH_THEN `x = lattice_vertex (R:B ring,K:A ring) (h:B->A) M`
    SUBST1_TAC THEN
  (* The integral matrix Y maps L, a homothetic of the standard lattice,    *)
  (* into itself.                                                           *)
  SUBGOAL_THEN
   `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A) (Y:B^2^2))) L
    SUBSET L`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A) (Y:B^2^2)))
        (standard_lattice (R,K) h) SUBSET standard_lattice (R,K) h`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `Y:B^2^2`] RING_MATRIX_2_COMPONENTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBST1_TAC(ISPEC `Y:B^2^2` RING_MAT2_EXPAND) THEN
      REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
        `(h:B->A)((Y:B^2^2)$1$1)`; `(h:B->A)((Y:B^2^2)$1$2)`;
        `(h:B->A)((Y:B^2^2)$2$1)`; `(h:B->A)((Y:B^2^2)$2$2)`]
        IMAGE_MAT2_STANDARD_LATTICE_SUBSET) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `L IN standard_lattice_vertex (R:B ring,K:A ring) (h:B->A)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LATTICE_VERTEX_REFL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[standard_lattice_vertex; IN_LATTICE_VERTEX] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`K:A ring`; `ring_matrix_map (h:B->A) (Y:B^2^2)`;
      `a:A`; `standard_lattice (R:B ring,K:A ring) (h:B->A)`]
      IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_COMM) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; STANDARD_LATTICE_SUBSET];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Fixed = stable for a unit determinant and an integral trace.           *)
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_matrix_map (h:B->A) (c:B^2^2)`;
    `ring_matrix_det R (c:B^2^2)`; `ring_matrix_trace R (c:B^2^2)`;
    `M:A^2->bool`] LATTICE_VERTEX_FIXED_EQ_STABLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_CARRIER] THEN
    MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `Y:B^2^2`;
    `u:B`; `d:num`] UOC_MAP_DEPTH_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_var o rhs o concl)) THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
    `(h:B->A) u`;
    `ring_matrix_mul K (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d))
       (ring_matrix_map h (Y:B^2^2))`] LATTICE_IMAGE_SCALAR_ADD_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE; RING_MATRIX_MUL] THEN
    ASM_SMT_TAC[full_lattice];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`]
    FULL_LATTICE_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`K:A ring`;
    `ring_matrix_scalar K (ring_pow K ((h:B->A) p) d):A^2^2`;
    `ring_matrix_map (h:B->A) (Y:B^2^2)`; `M:A^2->bool`]
    IMAGE_RING_MATRIX_VECTOR_MUL_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_POW];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (ring_matrix_vector_mul K
      (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d):A^2^2)) L` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC
   `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A) (Y:B^2^2)))
      L` THEN
  ASM_SIMP_TAC[IMAGE_SUBSET]);;

let LATTICE_BASE_CHANGE_SUBSET_IMP_SUBSET =
  let FULL_LATTICE_GL_STANDARD = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (M:A^2->bool).
          DVR R /\ field_of_fractions (R,K) h /\ full_lattice (R,K) h M
          ==> ?g. g IN group_carrier(general_linear_group K) /\
                  M = IMAGE (ring_matrix_vector_mul K g)
                        (standard_lattice (R,K) h)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `full_lattice (R,K) (h:B->A) (standard_lattice (R,K) h)`
    ASSUME_TAC THENL [ASM_MESON_TAC[FULL_LATTICE_STANDARD_LATTICE]; ALL_TAC]
      THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
      `lattice_vertex (R:B ring,K:A ring) (h:B->A) M`]
      EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
    REWRITE_TAC[standard_lattice_vertex] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `g:A^2^2`;
      `standard_lattice (R:B ring,K:A ring) (h:B->A)`]
      LATTICE_VERTEX_ACTION_VERTEX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
      `IMAGE (ring_matrix_vector_mul K (g:A^2^2))
         (standard_lattice (R,K) (h:B->A))`;
      `M:A^2->bool`] LATTICE_VERTEX_EQ) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FULL_LATTICE_IMAGE]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_matrix_mul K (ring_matrix_scalar K a) (g:A^2^2)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_mul K (ring_matrix_scalar K a) (g:A^2^2) =
        group_mul (general_linear_group K) (ring_matrix_scalar K a) g`
      SUBST1_TAC THENL [REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IMAGE_RING_MATRIX_VECTOR_MUL_MUL THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_UNIT_IN_CARRIER;
                   RING_MATRIX_GENERAL_LINEAR_GROUP; STANDARD_LATTICE_SUBSET]])
                     in
  let LATTICE_BASE_CHANGE_SUBSET_STANDARD = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (L:A^2->bool).
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
               ==> x IN IMAGE h (ring_carrier R)) /\
          L SUBSET group_carrier(ring_vector_group K) /\
          lattice_base_change (R',K') h' j L SUBSET standard_lattice (R',K') h'
          ==> L SUBSET standard_lattice (R,K) h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    SUBGOAL_THEN
     `IMAGE (\v:A^2. (lambda i. (j:A->C)(v$i)):C^2) L SUBSET
      standard_lattice (R',K') (h':D->C)`
    MP_TAC THENL
     [UNDISCH_TAC
       `lattice_base_change (R',K') (h':D->C) (j:A->C) L SUBSET
        standard_lattice (R',K') h'` THEN
      MATCH_MP_TAC(SET_RULE
       `(s:C^2->bool) SUBSET t ==> t SUBSET u ==> s SUBSET u`) THEN
      REWRITE_TAC[lattice_base_change; lattice_module] THEN
      MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
      UNDISCH_TAC `L SUBSET group_carrier(ring_vector_group(K:A
        ring):(A^2)group)`
      THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM]
      THEN SIMP_TAC[ring_vector; LAMBDA_BETA] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_STANDARD_LATTICE] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN DISCH_TAC THEN
    X_GEN_TAC `v:A^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(v:A^2)$1 IN ring_carrier K /\ v$2 IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `L SUBSET group_carrier(ring_vector_group(K:A
       ring):(A^2)group)`
      THEN REWRITE_TAC[SUBSET; RING_VECTOR_GROUP; IN_ELIM_THM; ring_vector;
                       DIMINDEX_2; FORALL_1_2] THEN
      ASM_MESON_TAC[];
      ASM_SMT_TAC[]]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (L:A^2->bool) (M:A^2->bool).
          DVR R /\ field_of_fractions (R,K) h /\ ring_homomorphism(R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
               ==> x IN IMAGE h (ring_carrier R)) /\
          L SUBSET group_carrier(ring_vector_group K) /\
          full_lattice (R,K) h M /\
          lattice_base_change (R',K') h' j L SUBSET
          lattice_base_change (R',K') h' j M
          ==> L SUBSET M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`]
      FULL_LATTICE_GL_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A^2^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ring_matrix K (g:A^2^2) /\ ring_unit K (ring_matrix_det K g)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A^2^2) IN group_carrier(general_linear_group K)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `ginv = ring_matrix_inv K (g:A^2^2)` THEN
    SUBGOAL_THEN
     `ring_matrix K (ginv:A^2^2) /\
      ring_matrix_mul K ginv g = ring_matrix_1 K /\
      ring_matrix_mul K g ginv = ring_matrix_1 K`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "ginv" THEN
      ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `standard_lattice (R,K) (h:B->A) SUBSET
      group_carrier(ring_vector_group K) /\
      standard_lattice (R',K') (h':D->C) SUBSET
      group_carrier(ring_vector_group K')`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[STANDARD_LATTICE_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix K' (ring_matrix_map (j:A->C) (ginv:A^2^2)) /\
      ring_matrix K' (ring_matrix_map (j:A->C) (g:A^2^2))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K (ginv:A^2^2)) L SUBSET
      standard_lattice (R,K) (h:B->A)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
        `IMAGE (ring_matrix_vector_mul K (ginv:A^2^2)) L`]
        LATTICE_BASE_CHANGE_SUBSET_STANDARD) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM;
                    RING_VECTOR_MATRIX_VECTOR_MUL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `ginv:A^2^2`;
        `L:A^2->bool`] LATTICE_BASE_CHANGE_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `IMAGE (ring_matrix_vector_mul K'
                (ring_matrix_map (j:A->C) (ginv:A^2^2)))
              (lattice_base_change (R',K') (h':D->C) j
                (IMAGE (ring_matrix_vector_mul K (g:A^2^2))
                       (standard_lattice (R,K) (h:B->A))))` THEN
      ASM_SIMP_TAC[IMAGE_SUBSET] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `g:A^2^2`;
        `standard_lattice (R:B ring,K:A ring) (h:B->A)`]
        LATTICE_BASE_CHANGE_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`]
        LATTICE_BASE_CHANGE_STANDARD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`K':C ring`; `ring_matrix_map (j:A->C) (ginv:A^2^2)`;
        `ring_matrix_map (j:A->C) (g:A^2^2)`;
        `standard_lattice (R':D ring,K':C ring) (h':D->C)`]
        IMAGE_RING_MATRIX_VECTOR_MUL_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `ginv:A^2^2`;
        `g:A^2^2`] RING_MATRIX_MAP_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1
        (ASSUME `ring_homomorphism(K:A ring,K':C ring) j`)] THEN
      ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_1; SUBSET_REFL];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `IMAGE (ring_matrix_vector_mul K (g:A^2^2))
            (IMAGE (ring_matrix_vector_mul K (ginv:A^2^2)) L)` THEN
    ASM_SIMP_TAC[IMAGE_SUBSET] THEN
    ASM_SIMP_TAC[IMAGE_RING_MATRIX_VECTOR_MUL_MUL;
      IMAGE_RING_MATRIX_VECTOR_MUL_1;
                 SUBSET_REFL]);;

let LATTICE_BASE_CHANGE_SCALAR_DESCENT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (a:C) (L:A^2->bool).
        ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        (!z. ring_unit K' z
             ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                       z = ring_mul K' (j w) (h' u)) /\
        ring_unit K' a /\ full_lattice (R,K) h L
        ==> ?w. ring_unit K w /\
                IMAGE (ring_matrix_vector_mul K'
                        (ring_matrix_scalar K' a:C^2^2))
                      (lattice_base_change (R',K') h' j L) =
                lattice_base_change (R',K') h' j
                  (IMAGE (ring_matrix_vector_mul K
                           (ring_matrix_scalar K w:A^2^2)) L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (X_CHOOSE_THEN `u:D` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier K /\ (u:D) IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
  ASSUME_TAC THENL [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `full_lattice (R',K') (h':D->C)
      (lattice_base_change (R',K') h' (j:A->C) L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
      `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`]
      FULL_LATTICE_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
    `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
    `ring_matrix_scalar K (w:A):A^2^2`; `L:A^2->bool`]
    LATTICE_BASE_CHANGE_IMAGE) THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_SCALAR
    (ASSUME `ring_homomorphism(K:A ring,K':C ring) j`)] THEN
  MP_TAC(ISPECL [`K':C ring`; `(h':D->C) u`; `(j:A->C) w`;
    `lattice_base_change (R',K') (h':D->C) (j:A->C) L`]
    IMAGE_RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FULL_LATTICE_IMP_SUBSET];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
    `lattice_base_change (R',K') (h':D->C) (j:A->C) L`; `u:D`]
    LATTICE_SCALAR_UNIT) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[full_lattice]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[]);;

let VERTEX_BASE_CHANGE_INJECTIVE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) x y.
        DVR R /\ field_of_fractions (R,K) h /\ ring_homomorphism(R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
             ==> x IN IMAGE h (ring_carrier R)) /\
        (!z. ring_unit K' z
             ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                       z = ring_mul K' (j w) (h' u)) /\
        x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h /\
        vertex_base_change (R',K') h' j x = vertex_base_change (R',K') h' j y
        ==> x = y`,
  REWRITE_TAC[IN_LATTICE_VERTICES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
     `R':D ring`; `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; t]
     VERTEX_BASE_CHANGE_VERTEX) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST_ALL_TAC])
   [`L:A^2->bool`; `L':A^2->bool`] THEN
  SUBGOAL_THEN
   `full_lattice (R',K') (h':D->C)
      (lattice_base_change (R',K') h' (j:A->C) L) /\
    full_lattice (R',K') (h':D->C)
      (lattice_base_change (R',K') h' (j:A->C) L')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
      `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`]
      FULL_LATTICE_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
    `lattice_base_change (R',K') (h':D->C) (j:A->C) L`;
    `lattice_base_change (R',K') (h':D->C) (j:A->C) L'`]
    LATTICE_VERTEX_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
    `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `a:C`; `L:A^2->bool`]
    LATTICE_BASE_CHANGE_SCALAR_DESCENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `full_lattice (R:B ring,K) (h:B->A)
      (IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (w:A):A^2^2))
             L)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FULL_LATTICE_IMAGE; RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
    `L':A^2->bool`] LATTICE_VERTEX_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `w:A` THEN REWRITE_TAC[ASSUME `ring_unit K (w:A)`] THEN
  SUBGOAL_THEN
   `(L':A^2->bool) SUBSET group_carrier(ring_vector_group K) /\
    IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (w:A):A^2^2)) L
    SUBSET group_carrier(ring_vector_group K)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
    `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`]
    LATTICE_BASE_CHANGE_SUBSET_IMP_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET_REFL]);;

let RING_MAT2_SHEAR_DIAG = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_matrix_mul r (ring_mat2 a (ring_1 r) (ring_1 r) (ring_0 r))
                              (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) b) =
            ring_mat2 a b (ring_1 r) (ring_0 r)`,
  SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MUL_RID; RING_MUL_LID;
           RING_MUL_RZERO; RING_MUL_LZERO; RING_ADD_RZERO; RING_ADD_LZERO]);;

let RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV = prove
 (`!(K:A ring) (K':C ring) (j:A->C) (g:A^N^N).
        ring_homomorphism(K,K') j /\ g IN group_carrier(general_linear_group K)
        ==> ring_matrix_map j g IN group_carrier(general_linear_group K') /\
            ring_matrix_map j (group_inv (general_linear_group K) g) =
            group_inv (general_linear_group K') (ring_matrix_map j g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let LATTICE_VERTEX_GAL_FIXED_DESCENT =
  let LATTICE_VERTEX_GAL_FIXED_NEIGHBOUR_DESCENT = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (y:(C^2->bool)->bool).
          field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          {standard_lattice_vertex (R',K') h', y} IN
          bruhat_tits_edges (R',K') h' /\
          lattice_vertex_gal_action s y = y
          ==> ?w. w IN lattice_vertices (R,K) h /\
                  y = vertex_base_change (R',K') h' j w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `lattice_vertex_gal_action (s:C->C) y = y` THEN
    SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h /\
                  ring_homomorphism(R':D ring,K':C ring) h'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut])
      THEN
    SUBGOAL_THEN `ring_homomorphism(K':C ring,K') s /\
                  ring_homomorphism(R':D ring,R') s'` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN
     `(!u. u IN ring_carrier R' ==> (h':D->C) u IN ring_carrier K') /\
      (!u. u IN ring_carrier R ==> (h:B->A) u IN ring_carrier K) /\
      (!u. u IN ring_carrier R ==> (j':B->D) u IN ring_carrier R') /\
      (!u. u IN ring_carrier R' ==> (s':D->D) u IN ring_carrier R')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:A->C)(ring_0 K) = ring_0 K' /\ j(ring_1 K) = ring_1 K' /\
      (s:C->C)(ring_0 K') = ring_0 K' /\ s(ring_1 K') = ring_1 K'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:A->C)((h:B->A) p) = (h':D->C)((j':B->D) p) /\
                  (s:C->C)(h'(j' p)) = h'(j' p)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s':D->D)((j':B->D) p) = j' p` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP
        FIELD_OF_FRACTIONS_IMP_MONOMORPHISM
       (ASSUME `field_of_fractions (R':D ring,K':C ring) h'`))))) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:B->A) p = ring_0 K)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP
        FIELD_OF_FRACTIONS_IMP_MONOMORPHISM
       (ASSUME `field_of_fractions (R':D ring,K':C ring) h'`))))) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MP_TAC o SPECL [`(j':B->D) p`; `ring_0 R':D`] o CONJUNCT2)
        THEN
      ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_of_fractions (R:B ring,K:A ring) h` THEN
      SIMP_TAC[field_of_fractions; FIELD_UNIT] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `ring_mat2 (ring_1 K') (ring_0 K') (ring_0 K') ((h':D->C)((j':B->D)
        p))`;
      `\t:D. ring_mat2 ((h':D->C) t) (ring_1 K') (ring_1 K') (ring_0 K':C)`]
     BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (MP_TAC o SPEC `y:(C^2->bool)->bool`)
                      (CONJUNCTS_THEN2 (LABEL_TAC "eq") (K ALL_TAC))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `t:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
     [DISCH_THEN(K ALL_TAC) THEN
      EXISTS_TAC `lattice_vertex_action K
         (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p))
         (standard_lattice_vertex (R:B ring,K) h)` THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p) IN
        group_carrier(general_linear_group K)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
         RING_MUL_LID;
                     RING_MUL_LZERO; RING_SUB_RZERO];
        ALL_TAC] THEN
      ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES;
                   STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
        `j:A->C`; `j':B->D`;
        `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`;
        `standard_lattice_vertex (R:B ring,K:A ring) h`]
       VERTEX_BASE_CHANGE_ACTION) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC]
         THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
        `j:A->C`; `j':B->D`] VERTEX_BASE_CHANGE_STANDARD) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:D. u IN ring_carrier R'
            ==> ring_matrix_mul K'
                 (ring_mat2 ((h':D->C) u) (ring_1 K') (ring_1 K') (ring_0 K'))
                 (ring_mat2 (ring_1 K') (ring_0 K') (ring_0 K')
                            (h'((j':B->D) p))) =
                ring_mat2 (h' u) (h'(j' p)) (ring_1 K') (ring_0 K')`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MAT2_SHEAR_DIAG]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
      `ring_mat2 ((h':D->C) t) (h'((j':B->D) p)) (ring_1 K') (ring_0 K':C)`;
      `standard_lattice_vertex (R':D ring,K':C ring) h'`]
     LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1;
                   STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`]
      LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `ring_divides R' ((j':B->D) p) (ring_sub R' ((s':D->D) t) t)`
      ASSUME_TAC THENL
       [REMOVE_THEN "eq" (MP_TAC o SPECL [`(s':D->D) t`; `t:D`]) THEN
        ASM_SIMP_TAC[th];
        ALL_TAC]) THEN
    MP_TAC(SPEC `t:D` (ASSUME
     `!t:D. t IN ring_carrier R' /\
            ring_divides R' ((j':B->D) p) (ring_sub R' ((s':D->D) t) t)
            ==> ?t0:B. t0 IN ring_carrier R /\
                       ring_divides R' (j' p) (ring_sub R' t (j' t0))`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC)]
       THEN
    SUBGOAL_THEN
     `lattice_vertex_action K'
       (ring_mat2 ((h':D->C) t) (h'((j':B->D) p)) (ring_1 K') (ring_0 K'))
       (standard_lattice_vertex (R',K') h') =
      lattice_vertex_action K'
       (ring_mat2 (h'(j' (t0:B))) (h'(j' p)) (ring_1 K') (ring_0 K'))
       (standard_lattice_vertex (R',K') h')`
    SUBST1_TAC THENL
     [REMOVE_THEN "eq" (MP_TAC o SPECL [`t:D`; `(j':B->D) t0`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `lattice_vertex_action K
       (ring_mat2 ((h:B->A) t0) (h p) (ring_1 K) (ring_0 K))
       (standard_lattice_vertex (R:B ring,K) h)` THEN
    SUBGOAL_THEN
     `ring_mat2 ((h:B->A) t0) (h p) (ring_1 K) (ring_0 K) IN
      group_carrier(general_linear_group K)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
       RING_MUL_RZERO;
                   RING_MUL_RID; RING_SUB_LZERO; RING_UNIT_NEG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES;
                 STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`;
      `ring_mat2 ((h:B->A) t0) (h p) (ring_1 K) (ring_0 K)`;
      `standard_lattice_vertex (R:B ring,K:A ring) h`]
     VERTEX_BASE_CHANGE_ACTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`] VERTEX_BASE_CHANGE_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (v:(C^2->bool)->bool).
          DVR R /\ field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          v IN lattice_vertices (R',K') h' /\
          lattice_vertex_gal_action s v = v
          ==> ?w. w IN lattice_vertices (R,K) h /\
                  v = vertex_base_change (R',K') h' j w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h /\
                  ring_homomorphism(R':D ring,K':C ring) h'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    SUBGOAL_THEN `ring_homomorphism(K':C ring,K') s` ASSUME_TAC THENL
     [ASM_SMT_TAC[lattice_integral_aut; ring_automorphism;
                    RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`] BRUHAT_TITS_TREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [graph_tree]) THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
      GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
    ASM_REWRITE_TAC[graph_action] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "edgecl")) THEN
    SUBGOAL_THEN
     `standard_lattice_vertex (R':D ring,K':C ring) h' IN
      lattice_vertices (R':D ring,K':C ring) h' /\
      lattice_vertex_gal_action s
        (standard_lattice_vertex (R':D ring,K':C ring) h') =
      standard_lattice_vertex (R':D ring,K':C ring) h'` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                    LATTICE_VERTEX_GAL_ACTION_STANDARD]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m:A^2^2. m IN group_carrier(general_linear_group K)
         ==> ring_matrix_map (s:C->C) (ring_matrix_map (j:A->C) m) =
             ring_matrix_map j m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `ring_matrix_map ((s:C->C) o (j:A->C)) (m:A^2^2)`
        THEN
      CONJ_TAC THENL
       [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; o_THM];
        MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN EXISTS_TAC `K:A ring` THEN
        ASM_SIMP_TAC[o_THM] THEN
        UNDISCH_TAC `(m:A^2^2) IN group_carrier(general_linear_group K)` THEN
        SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n x. x IN lattice_vertices (R':D ring,K':C ring) h' /\
            lattice_vertex_gal_action (s:C->C) x = x /\
            graph_distance (bruhat_tits_edges (R':D ring,K':C ring) h')
              (standard_lattice_vertex (R':D ring,K':C ring) h') x = n
            ==> ?w. w IN lattice_vertices (R:B ring,K:A ring) h /\
                    x = vertex_base_change (R':D ring,K':C ring) h' (j:A->C)
                      w`
     (fun th -> MATCH_MP_TAC th THEN
                EXISTS_TAC
                 `graph_distance (bruhat_tits_edges (R':D ring,K':C ring) h')
                   (standard_lattice_vertex (R':D ring,K':C ring) h')
                   (v:(C^2->bool)->bool)` THEN
                ASM_REWRITE_TAC[]) THEN
    INDUCT_TAC THENL
     [X_GEN_TAC `x:(C^2->bool)->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `x = standard_lattice_vertex (R':D ring,K':C ring) h'`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`bruhat_tits_edges (R':D ring,K':C ring) h'`;
                       `standard_lattice_vertex (R':D ring,K':C ring) h'`;
                       `x:(C^2->bool)->bool`] GRAPH_DISTANCE_EQ_0) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [connected_graph]) THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
        ALL_TAC] THEN
      EXISTS_TAC `standard_lattice_vertex (R:B ring,K:A ring) h` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC VERTEX_BASE_CHANGE_STANDARD THEN
        EXISTS_TAC `j':B->D` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(LABEL_TAC "ih") THEN
    X_GEN_TAC `x:(C^2->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`lattice_vertices (R':D ring,K':C ring) h'`;
      `bruhat_tits_edges (R':D ring,K':C ring) h'`;
      `standard_lattice_vertex (R':D ring,K':C ring) h'`;
      `x:(C^2->bool)->bool`; `n:num`] GRAPH_DISTANCE_CLOSER_NEIGHBOUR) THEN
    ASM_REWRITE_TAC[GSYM ADD1] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(C^2->bool)->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(u:(C^2->bool)->bool) IN lattice_vertices (R':D ring,K':C ring) h'`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `{x:(C^2->bool)->bool,u}` o
        GEN_REWRITE_RULE I [simple_graph]) THEN
      ASM_REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `lattice_vertex_gal_action (s:C->C) u = u` ASSUME_TAC THENL
     [MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`lattice_vertices (R':D ring,K':C ring) h'`;
        `bruhat_tits_edges (R':D ring,K':C ring) h'`;
        `standard_lattice_vertex (R':D ring,K':C ring) h'`;
        `x:(C^2->bool)->bool`] THEN
      ASM_REWRITE_TAC[GSYM ADD1; SUC_INJ] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
                       `s':D->D`; `x:(C^2->bool)->bool`;
                       `u:(C^2->bool)->bool`] LATTICE_VERTEX_GAL_ACTION_EDGE)
                         THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
                       `s':D->D`;
                       `standard_lattice_vertex (R':D ring,K':C ring) h'`;
                       `u:(C^2->bool)->bool`]
          LATTICE_VERTEX_GAL_ACTION_DISTANCE) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `u:(C^2->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:(A^2->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `w0:(A^2->bool)->bool`]
      EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    SUBGOAL_THEN
     `vertex_base_change (R':D ring,K':C ring) h' (j:A->C)
        (lattice_vertex_action K (g:A^2^2)
          (standard_lattice_vertex (R:B ring,K:A ring) h)) =
      lattice_vertex_action K' (ring_matrix_map j g)
        (standard_lattice_vertex (R':D ring,K':C ring) h')`
    SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL
       [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
        `j:A->C`; `j':B->D`; `g:A^2^2`;
        `standard_lattice_vertex (R:B ring,K:A ring) h`]
       VERTEX_BASE_CHANGE_ACTION) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC]
         THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC VERTEX_BASE_CHANGE_STANDARD THEN
      EXISTS_TAC `j':B->D` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `g:A^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
      `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
      `lattice_vertex_action K'
        (ring_matrix_map (j:A->C) (group_inv (general_linear_group K)
          (g:A^2^2))) x`]
      LATTICE_VERTEX_GAL_FIXED_NEIGHBOUR_DESCENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `IMAGE (lattice_vertex_action K'
                 (group_inv (general_linear_group K')
                            (ring_matrix_map (j:A->C) (g:A^2^2))))
                {x, lattice_vertex_action K' (ring_matrix_map j g)
                      (standard_lattice_vertex (R':D ring,K':C ring) h')} IN
          bruhat_tits_edges (R':D ring,K':C ring) h'`
        MP_TAC THENL
         [USE_THEN "edgecl" MATCH_MP_TAC THEN CONJ_TAC THENL
           [MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`general_linear_group (K':C ring):(C^2^2)group`;
                       `lattice_vertices (R':D ring,K':C ring) h'`;
                       `lattice_vertex_action (K':C ring)`;
                       `ring_matrix_map (j:A->C) (g:A^2^2)`;
                       `standard_lattice_vertex (R':D ring,K':C ring) h'`]
          GROUP_ACTION_LINV) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[th; IMAGE_CLAUSES])] THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [INSERT_COMM] THEN
        REWRITE_TAC[];
        MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
          `ring_matrix_map (j:A->C) (group_inv (general_linear_group K)
          (g:A^2^2))`;
          `x:(C^2->bool)->bool`] LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`general_linear_group (K':C ring):(C^2^2)group`;
                         `ring_matrix_map (j:A->C) (g:A^2^2)`] GROUP_INV) THEN
          ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w1:(A^2->bool)->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `lattice_vertex_action K (g:A^2^2) w1` THEN
    ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `g:A^2^2`; `w1:(A^2->bool)->bool`]
     VERTEX_BASE_CHANGE_ACTION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `vertex_base_change (R':D ring,K':C ring) h' (j:A->C) w1 =
      lattice_vertex_action K'
        (ring_matrix_map j (group_inv (general_linear_group K)
          (g:A^2^2))) x`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group (K':C ring):(C^2^2)group`;
                   `lattice_vertices (R':D ring,K':C ring) h'`;
                   `lattice_vertex_action (K':C ring)`;
                   `ring_matrix_map (j:A->C) (g:A^2^2)`;
                   `x:(C^2->bool)->bool`] GROUP_ACTION_RINV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let TWISTED_FIXED_VERTEX_SET_EQ_IMAGE_BASE_CHANGE =
  let LATTICE_VERTEX_WITHIN_GAL_ACTION = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (c:A) (n:num) x y.
          lattice_integral_aut ((R,K),h) (f,g) /\ ring_homomorphism(R,K) h /\
          c IN ring_carrier K /\ lattice_vertex_within (R,K) h c n x y
          ==> lattice_vertex_within (R,K) h (f c) n
                (lattice_vertex_gal_action f x)
                (lattice_vertex_gal_action f y)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[lattice_vertex_within; lattice_within] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(K:A ring,K) f` ASSUME_TAC THENL
     [ASM_SMT_TAC[LATTICE_INTEGRAL_AUT_IMP_HOM; lattice_integral_hom];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
       `f:A->A`; `g:B->B`; t] LATTICE_VERTEX_GAL_ACTION_VERTEX))
     [`L:A^2->bool`; `M:A^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`IMAGE (\v:A^2. (lambda i. (f:A->A)(v$i)):A^2) L`;
      `IMAGE (\v:A^2. (lambda i. (f:A->A)(v$i)):A^2) M`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[FULL_LATTICE_GAL];
      ASM_MESON_TAC[FULL_LATTICE_GAL];
      ALL_TAC;
      MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_pow K ((f:A->A) c) n = f(ring_pow K c n)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `f:A->A`; `ring_pow K (c:A) n`;
      `L:A^2->bool`] IMAGE_RING_VECTOR_MAP_SCALAR) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POW] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`]
        FULL_LATTICE_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]) in
  let LATTICE_VERTEX_WITHIN_BASE_CHANGE_UP = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (c:A) (n:num) x y.
          ring_homomorphism(R,K) h /\ ring_homomorphism(R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          c IN ring_carrier K /\ lattice_vertex_within (R,K) h c n x y
          ==> lattice_vertex_within (R',K') h' (j c) n
                (vertex_base_change (R',K') h' j x)
                (vertex_base_change (R',K') h' j y)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[lattice_vertex_within] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
       `R':D ring`; `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; t]
       VERTEX_BASE_CHANGE_VERTEX))
     [`L:A^2->bool`; `M:A^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`lattice_base_change (R',K') (h':D->C) (j:A->C) L`;
      `lattice_base_change (R',K') (h':D->C) (j:A->C) M`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[FULL_LATTICE_BASE_CHANGE];
      ASM_SMT_TAC[FULL_LATTICE_BASE_CHANGE];
      ALL_TAC] THEN
    REWRITE_TAC[lattice_within] THEN
    UNDISCH_TAC `lattice_within K (c:A) n L M` THEN
    REWRITE_TAC[lattice_within] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow K' ((j:A->C) c) n = j(ring_pow K c n)`
    SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
    REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_SCALAR
      (ASSUME `ring_homomorphism(K:A ring,K':C ring) j`))] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
      `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
      `ring_matrix_scalar K (ring_pow K (c:A) n):A^2^2`; `L:A^2->bool`]
      LATTICE_BASE_CHANGE_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_POW] THEN
      ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    CONJ_TAC THEN REWRITE_TAC[lattice_base_change] THEN
    MATCH_MP_TAC MODULE_SPAN_MONO THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[]) in
  let LATTICE_VERTEX_WITHIN_BASE_CHANGE_DOWN =
    let LATTICE_WITHIN_BASE_CHANGE = prove
     (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
        (j:A->C) (j':B->D) (c:A) (n:num) (L:A^2->bool) (M:A^2->bool).
            DVR R /\ field_of_fractions (R,K) h /\ ring_homomorphism(R',K') h'
              /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
                 ==> x IN IMAGE h (ring_carrier R)) /\
            c IN ring_carrier K /\
            full_lattice (R,K) h L /\ full_lattice (R,K) h M
            ==> (lattice_within K' (j c) n (lattice_base_change (R',K') h' j L)
                   (lattice_base_change (R',K') h' j M) <=>
                 lattice_within K c n L M)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
        THEN
      SUBGOAL_THEN
       `(L:A^2->bool) SUBSET group_carrier(ring_vector_group K) /\
        (M:A^2->bool) SUBSET group_carrier(ring_vector_group K)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[FULL_LATTICE_IMP_SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[lattice_within] THEN
      SUBGOAL_THEN `ring_pow K' ((j:A->C) c) n = j(ring_pow K c n)`
      SUBST1_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
      REWRITE_TAC[GSYM(MATCH_MP RING_MATRIX_MAP_SCALAR
        (ASSUME `ring_homomorphism(K:A ring,K':C ring) j`))] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
        `ring_matrix_scalar K (ring_pow K (c:A) n):A^2^2`; `L:A^2->bool`]
        LATTICE_BASE_CHANGE_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_POW];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K (c:A) n):A^2^2)) L SUBSET
        group_carrier(ring_vector_group K)`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_VECTOR_GROUP; IN_ELIM_THM;
                    RING_VECTOR_MATRIX_VECTOR_MUL];
        ALL_TAC] THEN
      EQ_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
          `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
          `IMAGE (ring_matrix_vector_mul K
                   (ring_matrix_scalar K (ring_pow K (c:A) n):A^2^2)) L`;
          `M:A^2->bool`] LATTICE_BASE_CHANGE_SUBSET_IMP_SUBSET) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
          `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
          `M:A^2->bool`; `L:A^2->bool`] LATTICE_BASE_CHANGE_SUBSET_IMP_SUBSET)
            THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[lattice_base_change] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
        MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[lattice_base_change] THEN MATCH_MP_TAC MODULE_SPAN_MONO THEN
        MATCH_MP_TAC IMAGE_SUBSET THEN ASM_REWRITE_TAC[]]) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
        (j:A->C) (j':B->D) (c:A) (n:num) x y.
            DVR R /\ field_of_fractions (R,K) h /\ ring_homomorphism(R',K') h'
              /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
                 ==> x IN IMAGE h (ring_carrier R)) /\
            (!z. ring_unit K' z
                 ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                           z = ring_mul K' (j w) (h' u)) /\
            c IN ring_carrier K /\
            x IN lattice_vertices (R,K) h /\ y IN lattice_vertices (R,K) h /\
            lattice_vertex_within (R',K') h' (j c) n
              (vertex_base_change (R',K') h' j x)
              (vertex_base_change (R',K') h' j y)
            ==> lattice_vertex_within (R,K) h c n x y`,
      REWRITE_TAC[IN_LATTICE_VERTICES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
        THEN
      MAP_EVERY (fun t -> MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
         `R':D ring`; `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; t]
         VERTEX_BASE_CHANGE_VERTEX))
       [`L:A^2->bool`; `L':A^2->bool`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [lattice_vertex_within]) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`P:C^2->bool`; `Q:C^2->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `full_lattice (R',K') (h':D->C)
          (lattice_base_change (R',K') h' (j:A->C) L) /\
        full_lattice (R',K') (h':D->C)
          (lattice_base_change (R',K') h' (j:A->C) L')`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
          `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`]
          FULL_LATTICE_BASE_CHANGE) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
        `lattice_base_change (R',K') (h':D->C) (j:A->C) L`; `P:C^2->bool`]
        LATTICE_VERTEX_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:C`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
        `lattice_base_change (R',K') (h':D->C) (j:A->C) L'`; `Q:C^2->bool`]
        LATTICE_VERTEX_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:C`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `a:C`; `L:A^2->bool`]
        LATTICE_BASE_CHANGE_SCALAR_DESCENT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w1:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `b:C`; `L':A^2->bool`]
        LATTICE_BASE_CHANGE_SCALAR_DESCENT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w2:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      REWRITE_TAC[lattice_vertex_within] THEN
      MAP_EVERY EXISTS_TAC
       [`IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (w1:A):A^2^2))
         L`;
        `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (w2:A):A^2^2))
           L'`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
         RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
        ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
          RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
        ASM_SIMP_TAC[LATTICE_VERTEX_EQ; FULL_LATTICE_IMAGE;
                     RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
        ASM_SMT_TAC[];
        ASM_SIMP_TAC[LATTICE_VERTEX_EQ; FULL_LATTICE_IMAGE;
                     RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP] THEN
        ASM_SMT_TAC[];
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
          `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `c:A`; `n:num`;
          `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (w1:A):A^2^2))
             L`;
          `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (w2:A):A^2^2))
             L'`]
          LATTICE_WITHIN_BASE_CHANGE) THEN
        ASM_SIMP_TAC[FULL_LATTICE_IMAGE;
                     RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP]]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num)
      (dl:D^2^2) (lam:D) (Yd:D^2^2) (gm:B^2^2) (ug:B) (Yg:B^2^2).
          DVR R /\ field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          p IN ring_carrier R /\ ring_irreducible R p /\
          ring_irreducible R' (j' p) /\ s'(j' p) = j' p /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
               ==> x IN IMAGE h (ring_carrier R)) /\
          (!z. ring_unit K' z
               ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                         z = ring_mul K' (j w) (h' u)) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          dl IN group_carrier(general_linear_group R') /\ ring_unit R' lam /\
          ring_matrix R' Yd /\
          dl = ring_matrix_add R' (ring_matrix_scalar R' lam)
                 (ring_matrix_mul R'
                   (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Yd) /\
          gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
          ring_matrix R Yg /\
          gm = ring_matrix_add R (ring_matrix_scalar R ug)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                   /\
          (!v. v IN twisted_fixed_vertex_set (R',K') h' (ring_matrix_map h' dl)
            s
               ==> lattice_vertex_within (R',K') h' (h'(j' p)) d
                     (standard_lattice_vertex (R',K') h') v) /\
          (!v. v IN fixed_vertex_set (R,K) h (ring_matrix_map h gm)
               ==> lattice_vertex_within (R,K) h (h p) d
                     (standard_lattice_vertex (R,K) h) v)
          ==> twisted_fixed_vertex_set (R',K') h' (ring_matrix_map h' dl) s =
              IMAGE (vertex_base_change (R',K') h' j)
                    (fixed_vertex_set (R,K) h (ring_matrix_map h gm))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
    SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h /\
                  ring_homomorphism(R':D ring,K':C ring) h'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut])
      THEN
    SUBGOAL_THEN `(j':B->D) p IN ring_carrier R'` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(R:B ring,R':D ring) j'` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(R:B ring,K:A ring) h` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h':D->C) ((j':B->D) p) IN ring_carrier K'` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(R':D ring,K':C ring) h'` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j:A->C) ((h:B->A) p) = (h':D->C) ((j':B->D) p)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:C->C) ((h':D->C) ((j':B->D) p)) = h' (j' p)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `standard_lattice_vertex (R:B ring,K:A ring) h IN
                  lattice_vertices (R,K) h`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `vertex_base_change (R':D ring,K':C ring) h' (j:A->C)
        (standard_lattice_vertex (R:B ring,K:A ring) h) =
      standard_lattice_vertex (R',K') h'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VERTEX_BASE_CHANGE_STANDARD THEN
      EXISTS_TAC `j':B->D` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `standard_lattice_vertex (R':D ring,K':C ring) h' IN
      lattice_vertices (R':D ring,K':C ring) h' /\
      lattice_vertex_gal_action s
        (standard_lattice_vertex (R':D ring,K':C ring) h') =
      standard_lattice_vertex (R':D ring,K':C ring) h'` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                    LATTICE_VERTEX_GAL_ACTION_STANDARD]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `v:(C^2->bool)->bool` THEN REWRITE_TAC[IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(fun vth -> FIRST_ASSUM(ASSUME_TAC o C MATCH_MP vth) THEN
        STRIP_ASSUME_TAC(REWRITE_RULE[twisted_fixed_vertex_set; IN_ELIM_THM;
                           lattice_vertex_twisted_action] vth)) THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
                     `s':D->D`; `(h':D->C) ((j':B->D) p)`; `d:num`;
                     `standard_lattice_vertex (R':D ring,K':C ring) h'`;
                     `v:(C^2->bool)->bool`] LATTICE_VERTEX_WITHIN_GAL_ACTION)
                       THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
        `ring_matrix_add (R':D ring) (ring_matrix_scalar R' lam)
           (ring_matrix_mul R'
             (ring_matrix_scalar R' (ring_pow R' ((j':B->D) p) d)) (Yd:D^2^2))`;
        `lam:D`; `Yd:D^2^2`; `d:num`;
        `lattice_vertex_gal_action (s:C->C) v`]
        LATTICE_VERTEX_WITHIN_STANDARD_FIXED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT2) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`;
        `p:B`; `v:(C^2->bool)->bool`] LATTICE_VERTEX_GAL_FIXED_DESCENT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:(A^2->bool)->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `(h:B->A) p`; `d:num`;
        `standard_lattice_vertex (R:B ring,K:A ring) h`;
        `w:(A^2->bool)->bool`] LATTICE_VERTEX_WITHIN_BASE_CHANGE_DOWN) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
        `ring_matrix_add (R:B ring) (ring_matrix_scalar R ug)
           (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
             (Yg:B^2^2))`;
        `ug:B`; `Yg:B^2^2`; `d:num`; `w:(A^2->bool)->bool`]
        LATTICE_VERTEX_WITHIN_STANDARD_FIXED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN STRIP_TAC THEN
      EXISTS_TAC `w:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:(A^2->bool)->bool`
        (CONJUNCTS_THEN2 SUBST1_TAC (fun wth ->
           FIRST_ASSUM(ASSUME_TAC o C MATCH_MP wth) THEN
           STRIP_ASSUME_TAC(REWRITE_RULE[fixed_vertex_set; IN_ELIM_THM] wth))))
      THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `(h:B->A) p`; `d:num`;
        `standard_lattice_vertex (R:B ring,K:A ring) h`;
        `w:(A^2->bool)->bool`] LATTICE_VERTEX_WITHIN_BASE_CHANGE_UP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
        `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`;
        `w:(A^2->bool)->bool`] LATTICE_VERTEX_GAL_ACTION_BASE_CHANGE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
        `ring_matrix_add (R':D ring) (ring_matrix_scalar R' lam)
           (ring_matrix_mul R'
             (ring_matrix_scalar R' (ring_pow R' ((j':B->D) p) d)) (Yd:D^2^2))`;
        `lam:D`; `Yd:D^2^2`; `d:num`;
        `vertex_base_change (R':D ring,K':C ring) h' (j:A->C) w`]
        LATTICE_VERTEX_WITHIN_STANDARD_FIXED) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[twisted_fixed_vertex_set; IN_ELIM_THM;
                      lattice_vertex_twisted_action]]);;

let TWISTED_UNIT_ORBITAL_COUNT_EQ_OF_IMAGE_BASE_CHANGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (dl:C^2^2) (s:C->C) (gm:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\
        ring_homomorphism(R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
             ==> x IN IMAGE h (ring_carrier R)) /\
        (!z. ring_unit K' z
             ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                       z = ring_mul K' (j w) (h' u)) /\
        twisted_fixed_vertex_set (R',K') h' dl s =
        IMAGE (vertex_base_change (R',K') h' j) (fixed_vertex_set (R,K) h gm)
        ==> twisted_unit_orbital_count (R',K') h' dl s =
            unit_orbital_count (R,K) h gm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN fixed_vertex_set (R:B ring,K:A ring) h (gm:A^2^2) /\
          y IN fixed_vertex_set (R,K) h gm /\
          vertex_base_change (R':D ring,K':C ring) h' (j:A->C) x =
          vertex_base_change (R',K') h' j y
          ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
      `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
      `x:(A^2->bool)->bool`; `y:(A^2->bool)->bool`]
      VERTEX_BASE_CHANGE_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[twisted_unit_orbital_count; unit_orbital_count] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`vertex_base_change (R':D ring,K':C ring) h' (j:A->C)`;
                 `fixed_vertex_set (R:B ring,K:A ring) h (gm:A^2^2)`]
    FINITE_IMAGE_INJ_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Stable vertices and the first step to a fixed vertex.                     *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR = prove
 (`!(K:A ring) (a:A) (b:A) (v:A^2).
        a IN ring_carrier K /\ b IN ring_carrier K /\ ring_vector K v
        ==> ring_matrix_vector_mul K (ring_matrix_scalar K a)
              (ring_matrix_vector_mul K (ring_matrix_scalar K b) v) =
            ring_matrix_vector_mul K (ring_matrix_scalar K (ring_mul K a b)) v`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR;
               RING_MATRIX_SCALAR_MUL]);;

let SUBMODULE_LATTICE_MODULE_MATRIX_IMAGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (g:A^2^2) (L:A^2->bool).
        ring_homomorphism(R,K) h /\ ring_matrix K g /\
        submodule R (lattice_module (R,K) h) L
        ==> submodule R (lattice_module (R,K) h)
              (IMAGE (ring_matrix_vector_mul K g) L)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `lattice_module (R,K) (h:B->A)` THEN
  ASM_SIMP_TAC[MODULE_LATTICE_MODULE; MODULE_HOMOMORPHISM_LATTICE_MODULE]);;

let LATTICE_VERTEX_DISTANCE_LE_SANDWICH = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (N1:A^2->bool) (N2:A^2->bool)
    (n:num).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        full_lattice (R,K) h N1 /\ full_lattice (R,K) h N2 /\
        N2 SUBSET N1 /\
        IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K (ring_pow K (h p) n):A^2^2)) N1
        SUBSET N2
        ==> graph_distance (bruhat_tits_edges (R,K) h)
              (lattice_vertex (R,K) h N1) (lattice_vertex (R,K) h N2) <= n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_WITHIN_IMP_DISTANCE THEN
  EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[lattice_vertex_within] THEN
  MAP_EVERY EXISTS_TAC [`N1:A^2->bool`; `N2:A^2->bool`] THEN
  ASM_REWRITE_TAC[lattice_within]);;

let GRAPH_TREE_ISOMETRY_FIXED_FIRST_STEP = prove
 (`!V E (f:A->A) (x:A) (y:A) (v:A) (e:num).
        graph_tree V E /\
        (!u w. u IN V /\ w IN V ==> graph_reachable E u w) /\
        (!u. u IN V ==> f u IN V) /\
        (!u w. u IN V /\ w IN V
               ==> graph_distance E (f u) (f w) = graph_distance E u w) /\
        x IN V /\ y IN V /\ v IN V /\ f x = x /\ f v = v /\
        graph_distance E x y = 1 /\ graph_distance E y v = e - 1 /\
        graph_distance E x v = e /\ 0 < e
        ==> f y = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "reach")
    (CONJUNCTS_THEN2 (LABEL_TAC "into") (CONJUNCTS_THEN2 (LABEL_TAC "iso")
      STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(f:A->A) y IN V` ASSUME_TAC THENL
   [USE_THEN "into" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `graph_distance E (x:A) ((f:A->A) y) = 1` ASSUME_TAC THENL
   [USE_THEN "iso" (MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    REWRITE_TAC[ASSUME `(x:A) IN V`; ASSUME `(y:A) IN V`;
                ASSUME `(f:A->A) x = x`;
                ASSUME `graph_distance E (x:A) y = 1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `graph_distance E (v:A) ((f:A->A) y) = graph_distance E v y`
  ASSUME_TAC THENL
   [USE_THEN "iso" (MP_TAC o SPECL [`v:A`; `y:A`]) THEN
    REWRITE_TAC[ASSUME `(v:A) IN V`; ASSUME `(y:A) IN V`;
                ASSUME `(f:A->A) v = v`];
    ALL_TAC] THEN
  MATCH_MP_TAC GRAPH_TREE_CLOSER_NEIGHBOUR_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`V:A->bool`; `E:(A->bool)->bool`; `v:A`; `x:A`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "reach" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "reach" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[GRAPH_DISTANCE_SYM] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `0 < (e:num)` THEN ARITH_TAC]);;

let LATTICE_VERTEX_EQ_MATRIX_STABLE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (G:A^2^2) (Y:A^2->bool) (N:A^2->bool).
        full_lattice (R,K) h Y /\ full_lattice (R,K) h N /\
        lattice_vertex (R,K) h Y = lattice_vertex (R,K) h N /\
        ring_matrix K G /\
        IMAGE (ring_matrix_vector_mul K G) Y SUBSET Y
        ==> IMAGE (ring_matrix_vector_mul K G) N SUBSET N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `submodule R (lattice_module (R,K) (h:B->A)) (Y:A^2->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[full_lattice]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `Y:A^2->bool`;
                 `N:A^2->bool`] LATTICE_VERTEX_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier K` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix K (ring_matrix_scalar K (c:A):A^2^2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:A^2` THEN
  DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_matrix_vector_mul K (G:A^2^2) w` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ring_vector K (w:A^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC LATTICE_SUBMODULE_RING_VECTOR THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
      EXISTS_TAC `Y:A^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
             ASSUME `ring_matrix K (G:A^2^2)`;
             ASSUME `ring_matrix K (ring_matrix_scalar K (c:A):A^2^2)`;
             ASSUME `ring_vector K (w:A^2)`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(GSYM RING_MATRIX_SCALAR_CENTRAL) THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `IMAGE (ring_matrix_vector_mul K (G:A^2^2)) Y SUBSET Y` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let LATTICE_NEIGHBOUR_STABLE_DIVIDES =
  let LFS_STABLE_MAT2_COLUMN = prove
   (`!(R:B ring) (K:A ring) (h:B->A)
      (g11:A) (g12:A) (g21:A) (g22:A) (m11:A) (m12:A) (m21:A) (m22:A).
          DVR R /\ field_of_fractions (R,K) h /\
          ring_matrix K (ring_mat2 g11 g12 g21 g22) /\
          ring_matrix K (ring_mat2 m11 m12 m21 m22) /\
          IMAGE (ring_matrix_vector_mul K (ring_mat2 g11 g12 g21 g22))
            (IMAGE (ring_matrix_vector_mul K (ring_mat2 m11 m12 m21 m22))
                   (standard_lattice (R,K) h)) SUBSET
          IMAGE (ring_matrix_vector_mul K (ring_mat2 m11 m12 m21 m22))
                (standard_lattice (R,K) h)
          ==> ?x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                    ring_add K (ring_mul K g11 m11) (ring_mul K g12 m21) =
                    ring_add K (ring_mul K m11 (h x)) (ring_mul K m12 (h y)) /\
                    ring_add K (ring_mul K g21 m11) (ring_mul K g22 m21) =
                    ring_add K (ring_mul K m21 (h x)) (ring_mul K m22 (h y))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2])
        (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[RING_MATRIX_MAT2])
          MP_TAC)))) THEN
    SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(lambda i. if i = 1 then ring_1 K else ring_0 K):A^2`) THEN
    SUBGOAL_THEN
     `ring_1 K IN IMAGE (h:B->A) (ring_carrier R) /\
      ring_0 K IN IMAGE (h:B->A) (ring_carrier R)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
       [EXISTS_TAC `ring_1 R:B`; EXISTS_TAC `ring_0 R:B`] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_0; RING_1; RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_STANDARD_LATTICE; LAMBDA_2_COMPONENTS; ARITH;
      RING_MATRIX_VECTOR_MUL_MAT2; UOC_RING_VECTOR_2; RING_0; RING_1;
      RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
      IN_IMAGE_MAT2_STANDARD_LATTICE; RING_ADD; RING_MUL] THEN
    REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (p:B)
      (g11:B) (g12:B) (g21:B) (g22:B).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          g11 IN ring_carrier R /\ g12 IN ring_carrier R /\
          g21 IN ring_carrier R /\ g22 IN ring_carrier R
          ==> (IMAGE (ring_matrix_vector_mul K
                       (ring_mat2 (h g11) (h g12) (h g21) (h g22)))
                 (IMAGE (ring_matrix_vector_mul K
                          (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)))
                        (standard_lattice (R,K) h)) SUBSET
               IMAGE (ring_matrix_vector_mul K
                       (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)))
                     (standard_lattice (R,K) h)
               ==> ring_divides R p g21) /\
              (!t. t IN ring_carrier R /\
                   IMAGE (ring_matrix_vector_mul K
                           (ring_mat2 (h g11) (h g12) (h g21) (h g22)))
                     (IMAGE (ring_matrix_vector_mul K
                              (ring_mat2 (h t) (h p) (ring_1 K) (ring_0 K)))
                            (standard_lattice (R,K) h)) SUBSET
                   IMAGE (ring_matrix_vector_mul K
                           (ring_mat2 (h t) (h p) (ring_1 K) (ring_0 K)))
                         (standard_lattice (R,K) h)
                   ==> ring_divides R p
                         (ring_sub R (ring_add R (ring_mul R g11 t) g12)
                            (ring_mul R t
                               (ring_add R (ring_mul R g21 t) g22))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN ring_carrier R ==> (h:B->A) x IN ring_carrier K`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:B->A) p = ring_0 K)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN(MP_TAC o SPECL [`p:B`; `ring_0 R:B`]) THEN
      ASM_SIMP_TAC[RING_0;
        ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
        `(h:B->A) g11`; `(h:B->A) g12`; `(h:B->A) g21`; `(h:B->A) g22`;
        `ring_1 K:A`; `ring_0 K:A`; `ring_0 K:A`; `(h:B->A) p`]
        LFS_STABLE_MAT2_COLUMN) THEN
      ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
      SUBGOAL_THEN `ring_mul K ((h:B->A) p) (h y) IN ring_carrier K`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
        RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL_LID; RING_0; RING_1] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        RING_HOMOMORPHISM_MUL)] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `g21 = ring_mul R p (y:B)` SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [ring_monomorphism]) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL];
        REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
        EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `t:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
      `(h:B->A) g11`; `(h:B->A) g12`; `(h:B->A) g21`; `(h:B->A) g22`;
      `(h:B->A) t`; `(h:B->A) p`; `ring_1 K:A`; `ring_0 K:A`]
      LFS_STABLE_MAT2_COLUMN) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
      RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL_LID; RING_0; RING_1] THEN
    ASM_SIMP_TAC[GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        RING_HOMOMORPHISM_MUL);
      GSYM(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] RING_HOMOMORPHISM_ADD);
      RING_MUL; RING_ADD] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_add R (ring_mul R g11 t) g12 =
      ring_add R (ring_mul R t x) (ring_mul R p y) /\
      ring_add R (ring_mul R g21 t) g22 = (x:B)`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ring_monomorphism]) THEN
      DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
      ASM_SIMP_TAC[RING_MUL; RING_ADD];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub R (ring_add R (ring_mul R g11 t) g12)
        (ring_mul R t (ring_add R (ring_mul R g21 t) g22)) =
      ring_mul R p (y:B)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC UOC_NBR_ALG THEN EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
      EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]]);;

let LATTICE_VERTEX_GAL_FIXED_NEIGHBOUR_NOT_STABLE =
  let LFS_GAL_FIXED_NBR_FORM = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (y:(C^2->bool)->bool).
          field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          {standard_lattice_vertex (R',K') h', y} IN
          bruhat_tits_edges (R',K') h' /\
          lattice_vertex_gal_action s y = y
          ==> y = lattice_vertex_action K'
                    (ring_mat2 (ring_1 K') (ring_0 K') (ring_0 K')
                               (h'(j' p)))
                    (standard_lattice_vertex (R',K') h') \/
              ?t0. t0 IN ring_carrier R /\
                   y = lattice_vertex_action K'
                         (ring_mat2 (h'(j' t0)) (h'(j' p))
                                    (ring_1 K') (ring_0 K'))
                         (standard_lattice_vertex (R',K') h')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `lattice_vertex_gal_action (s:C->C) y = y` THEN
    SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h /\
                  ring_homomorphism(R':D ring,K':C ring) h'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
      THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut])
      THEN
    SUBGOAL_THEN `ring_homomorphism(K':C ring,K') s /\
                  ring_homomorphism(R':D ring,R') s'` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN
     `(!u. u IN ring_carrier R' ==> (h':D->C) u IN ring_carrier K') /\
      (!u. u IN ring_carrier R ==> (h:B->A) u IN ring_carrier K) /\
      (!u. u IN ring_carrier R ==> (j':B->D) u IN ring_carrier R') /\
      (!u. u IN ring_carrier R' ==> (s':D->D) u IN ring_carrier R')`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:A->C)(ring_0 K) = ring_0 K' /\ j(ring_1 K) = ring_1 K' /\
      (s:C->C)(ring_0 K') = ring_0 K' /\ s(ring_1 K') = ring_1 K'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]; ALL_TAC] THEN
    SUBGOAL_THEN `(j:A->C)((h:B->A) p) = (h':D->C)((j':B->D) p) /\
                  (s:C->C)(h'(j' p)) = h'(j' p)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(s':D->D)((j':B->D) p) = j' p` ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP
        FIELD_OF_FRACTIONS_IMP_MONOMORPHISM
       (ASSUME `field_of_fractions (R':D ring,K':C ring) h'`))))) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:B->A) p = ring_0 K)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(MATCH_MP
        FIELD_OF_FRACTIONS_IMP_MONOMORPHISM
       (ASSUME `field_of_fractions (R':D ring,K':C ring) h'`))))) THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MP_TAC o SPECL [`(j':B->D) p`; `ring_0 R':D`] o CONJUNCT2) THEN
      ASM_REWRITE_TAC[RING_0] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_of_fractions (R:B ring,K:A ring) h` THEN
      SIMP_TAC[field_of_fractions; FIELD_UNIT] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `ring_mat2 (ring_1 K') (ring_0 K') (ring_0 K') ((h':D->C)((j':B->D) p))`;
      `\t:D. ring_mat2 ((h':D->C) t) (ring_1 K') (ring_1 K') (ring_0 K':C)`]
     BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (MP_TAC o SPEC `y:(C^2->bool)->bool`)
                      (CONJUNCTS_THEN2 (LABEL_TAC "eq") (K ALL_TAC))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `t:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THENL
     [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:D. u IN ring_carrier R'
            ==> ring_matrix_mul K'
                 (ring_mat2 ((h':D->C) u) (ring_1 K') (ring_1 K') (ring_0 K'))
                 (ring_mat2 (ring_1 K') (ring_0 K') (ring_0 K')
                            (h'((j':B->D) p))) =
                ring_mat2 (h' u) (h'(j' p)) (ring_1 K') (ring_0 K')`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MAT2_SHEAR_DIAG]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
      `ring_mat2 ((h':D->C) t) (h'((j':B->D) p)) (ring_1 K') (ring_0 K':C)`;
      `standard_lattice_vertex (R':D ring,K':C ring) h'`]
     LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_0; RING_1;
                   STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`]
      LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_MAT2] THEN
    DISCH_THEN(fun th ->
      SUBGOAL_THEN
       `ring_divides R' ((j':B->D) p) (ring_sub R' ((s':D->D) t) t)`
      ASSUME_TAC THENL
       [REMOVE_THEN "eq" (MP_TAC o SPECL [`(s':D->D) t`; `t:D`]) THEN
        ASM_SIMP_TAC[th];
        ALL_TAC]) THEN
    MP_TAC(SPEC `t:D` (ASSUME
     `!t:D. t IN ring_carrier R' /\
            ring_divides R' ((j':B->D) p) (ring_sub R' ((s':D->D) t) t)
            ==> ?t0:B. t0 IN ring_carrier R /\
                       ring_divides R' (j' p) (ring_sub R' t (j' t0))`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN
     `lattice_vertex_action K'
       (ring_mat2 ((h':D->C) t) (h'((j':B->D) p)) (ring_1 K') (ring_0 K'))
       (standard_lattice_vertex (R',K') h') =
      lattice_vertex_action K'
       (ring_mat2 (h'(j' (t0:B))) (h'(j' p)) (ring_1 K') (ring_0 K'))
       (standard_lattice_vertex (R',K') h')`
    SUBST1_TAC THENL
     [REMOVE_THEN "eq" (MP_TAC o SPECL [`t:D`; `(j':B->D) t0`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISJ2_TAC THEN EXISTS_TAC `t0:B` THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (Z:D^2^2) (Y:C^2->bool).
          field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          ring_matrix R' Z /\
          ~ring_divides R' (j' p) (Z$2$1) /\
          (!t. t IN ring_carrier R
               ==> ~ring_divides R' (j' p)
                     (ring_sub R'
                       (ring_add R' (ring_mul R' (Z$1$1) (j' t)) (Z$1$2))
                       (ring_mul R' (j' t)
                         (ring_add R' (ring_mul R' (Z$2$1) (j' t))
                           (Z$2$2))))) /\
          full_lattice (R',K') h' Y /\
          {standard_lattice_vertex (R',K') h', lattice_vertex (R',K') h' Y} IN
          bruhat_tits_edges (R',K') h' /\
          lattice_vertex_gal_action s (lattice_vertex (R',K') h' Y) =
          lattice_vertex (R',K') h' Y /\
          IMAGE (ring_matrix_vector_mul K' (ring_matrix_map h' Z)) Y SUBSET Y
          ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(R':D ring,K':C ring) h' /\
      ring_monomorphism(R',K') h' /\ field (K':C ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `!u. u IN ring_carrier R' ==> (h':D->C) u IN ring_carrier K'`
    (LABEL_TAC "hK") THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(j':B->D) p IN ring_carrier R' /\ ~(j' p = ring_0 R')`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h':D->C)((j':B->D) p) IN ring_carrier K' /\ ring_unit K' (h'(j' p))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h':D->C)((j':B->D) p) = ring_0 K')` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R' (ring_mat2 ((Z:D^2^2)$1$1) (Z$1$2) (Z$2$1) (Z$2$2))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (h':D->C) (Z:D^2^2) =
      ring_mat2 (h'(Z$1$1)) (h'(Z$1$2)) (h'(Z$2$1)) (h'(Z$2$2))`
    (LABEL_TAC "zmap") THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
      REWRITE_TAC[RING_MATRIX_MAP_MAT2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P:C^2^2.
        P IN group_carrier(general_linear_group (K':C ring)) /\
        lattice_vertex (R',K') (h':D->C) (Y:C^2->bool) =
        lattice_vertex_action K' P (standard_lattice_vertex (R',K') h')
        ==> IMAGE (ring_matrix_vector_mul K' (ring_matrix_map h' (Z:D^2^2)))
              (IMAGE (ring_matrix_vector_mul K' P)
                     (standard_lattice (R',K') h'))
            SUBSET IMAGE (ring_matrix_vector_mul K' P)
                         (standard_lattice (R',K') h')`
    (LABEL_TAC "stab") THENL
     [X_GEN_TAC `P:C^2^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
        LATTICE_VERTEX_EQ_MATRIX_STABLE) THEN
      EXISTS_TAC `Y:C^2->bool` THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
        ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
        ASM_REWRITE_TAC[standard_lattice_vertex] THEN
        MATCH_MP_TAC LATTICE_VERTEX_ACTION_VERTEX THEN
        ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
        USE_THEN "zmap" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[RING_MATRIX_MAT2] THEN
        REPEAT CONJ_TAC THEN USE_THEN "hK" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
      `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
      `lattice_vertex (R':D ring,K':C ring) h' Y`] LFS_GAL_FIXED_NBR_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `(Z:D^2^2)$1$1`; `(Z:D^2^2)$1$2`; `(Z:D^2^2)$2$1`; `(Z:D^2^2)$2$2`]
      LATTICE_NEIGHBOUR_STABLE_DIVIDES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "zmap" (fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC)) THENL
     [SUBGOAL_THEN `ring_divides R' ((j':B->D) p) ((Z:D^2^2)$2$1)` MP_TAC THENL
       [USE_THEN "c1" MATCH_MP_TAC THEN USE_THEN "stab" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                     RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j':B->D) t0 IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_SMT_TAC[lattice_integral_hom; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h':D->C)((j':B->D) t0) IN ring_carrier K'` ASSUME_TAC THENL
     [USE_THEN "hK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "c2" (MP_TAC o SPEC `(j':B->D) t0`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0; RING_1;
                   RING_MUL_RZERO; RING_MUL_RID; RING_SUB_LZERO;
                   RING_NEG_EQ_0; RING_NEG; RING_MUL; RING_SUB];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t0:B`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]);;

let FIXED_VERTEX_SCALAR_ADD_POW_STABLE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (nu:B) (Z:B^2^2) (d:num)
    (M:A^2->bool).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        nu IN ring_carrier R /\ ring_matrix R Z /\
        ring_matrix_add R (ring_matrix_scalar R nu)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Z) IN
        group_carrier(general_linear_group R) /\
        full_lattice (R,K) h M /\
        lattice_vertex (R,K) h M IN
        fixed_vertex_set (R,K) h
          (ring_matrix_map h
            (ring_matrix_add R (ring_matrix_scalar R nu)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Z)))
        ==> IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_mul K
                      (ring_matrix_scalar K (ring_pow K (h p) d))
                      (ring_matrix_map h Z))) M SUBSET M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow R (p:B) d IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ABBREV_TAC
   `W = ring_matrix_add R (ring_matrix_scalar R (nu:B))
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (p:B) d))
             (Z:B^2^2))` THEN
  SUBGOAL_THEN
   `ring_matrix R (W:B^2^2) /\ ring_unit R (ring_matrix_det R W)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(W:B^2^2) IN group_carrier(general_linear_group(R:B ring))` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
    `ring_matrix_map (h:B->A) (W:B^2^2)`; `ring_matrix_det R (W:B^2^2)`;
    `M:A^2->bool`] LATTICE_VERTEX_FIXED_UNIT_DET_STABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (W:B^2^2) =
    ring_matrix_add K (ring_matrix_scalar K (h(nu:B)))
      (ring_matrix_mul K (ring_matrix_scalar K (ring_pow K (h(p:B)) d))
        (ring_matrix_map h (Z:B^2^2)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN
    FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> rhs(concl th) = `W:B^2^2`)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
                   RING_MATRIX_MAP_SCALAR_ADD;
                 RING_MATRIX_MUL; RING_MATRIX_SCALAR];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> a ==> b`) THEN
  MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    LATTICE_IMAGE_SCALAR_ADD_SUBSET) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SMT_TAC[full_lattice];
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    REWRITE_TAC[RING_MATRIX_MUL]]);;

(* Fixed vertices of pencil matrices. *)
let LFS_FIXED_VERTEX_PENCIL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (nu:B) (Z:B^2^2) (d:num)
     (lam:B) (bt:B) (M:A^2->bool).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        nu IN ring_carrier R /\ ring_matrix R Z /\
        ring_matrix_add R (ring_matrix_scalar R nu)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Z) IN
        group_carrier(general_linear_group R) /\
        lam IN ring_carrier R /\ bt IN ring_carrier R /\
        ring_matrix_add R (ring_matrix_scalar R lam)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
             (ring_matrix_mul R (ring_matrix_scalar R bt) Z)) IN
        group_carrier(general_linear_group R) /\
        full_lattice (R,K) h M /\
        lattice_vertex (R,K) h M IN
        fixed_vertex_set (R,K) h
          (ring_matrix_map h
            (ring_matrix_add R (ring_matrix_scalar R nu)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Z)))
        ==> lattice_vertex (R,K) h M IN
            fixed_vertex_set (R,K) h
              (ring_matrix_map h
                (ring_matrix_add R (ring_matrix_scalar R lam)
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
                    (ring_matrix_mul R (ring_matrix_scalar R bt) Z))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `nu:B`;
                 `Z:B^2^2`; `d:num`; `M:A^2->bool`]
    FIXED_VERTEX_SCALAR_ADD_POW_STABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible R (p:B)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule R (lattice_module (R,K) (h:B->A)) M` ASSUME_TAC
  THENL
   [UNDISCH_TAC `full_lattice (R,K) (h:B->A) M` THEN
    SIMP_TAC[full_lattice];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    RING_MATRIX_MAP_HOMOMORPHISM_RULES_2) THEN
  SUBGOAL_THEN `(h:B->A) lam IN ring_carrier K /\ h bt IN ring_carrier K /\
                h p IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `dl = ring_matrix_add R (ring_matrix_scalar R (lam:B))
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
            (ring_matrix_mul R (ring_matrix_scalar R bt) (Z:B^2^2)))` THEN
  SUBGOAL_THEN
   `ring_matrix R (dl:B^2^2) /\ ring_unit R (ring_matrix_det R dl)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(dl:B^2^2) IN group_carrier(general_linear_group R)` THEN
    REWRITE_TAC[el 0 (CONJUNCTS GENERAL_LINEAR_GROUP); IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (dl:B^2^2) IN
    group_carrier(general_linear_group K)` ASSUME_TAC THENL
   [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `ring_matrix_map (h:B->A) (dl:B^2^2)`;
                 `ring_matrix_det R (dl:B^2^2)`;
                 `ring_matrix_trace R (dl:B^2^2)`; `M:A^2->bool`]
    LATTICE_VERTEX_FIXED_EQ_STABLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
                   UOC_MAP_GENERAL_LINEAR;
                 RING_MATRIX_TRACE_CARRIER] THEN
    NO_TAC;
    DISCH_THEN SUBST1_TAC] THEN EXPAND_TAC "dl" THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_SCALAR; RING_POW;
               MATCH_MP RING_HOMOMORPHISM_POW
                 (ASSUME `ring_homomorphism(R,K) (h:B->A)`)] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                 `(h:B->A) lam`] LATTICE_IMAGE_SCALAR_ADD_SUBSET) THEN
  ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[th; RING_MATRIX_MUL]) THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (ring_matrix_scalar K ((h:B->A) bt))
      (ring_matrix_map h (Z:B^2^2)) =
    ring_matrix_mul K (ring_matrix_map h Z) (ring_matrix_scalar K (h bt))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR]; ALL_TAC] THEN
  ABBREV_TAC
   `N = ring_matrix_mul K (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d))
          (ring_matrix_map h (Z:B^2^2))` THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR; RING_POW] THEN
  SUBGOAL_THEN `ring_matrix K (N:A^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_vector K (x:A^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_SUBMODULE_RING_VECTOR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR;
               RING_MATRIX_VECTOR_MUL_SCALAR] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "SUBSET" with Failure _ -> false)) THEN
  FIRST_ASSUM(MATCH_MP_TAC o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [SUBMODULE_LATTICE_MODULE_ALT]) THEN
  ASM_REWRITE_TAC[]);;

let LATTICE_VERTEX_STABLE_FIRST_STEP_EXISTS =
  let LATTICE_FIRST_STEP_STABLE =
    let LFS_SANDWICH = prove
     (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (L:A^2->bool) (M:A^2->bool)
        (X:A^2->bool) (d:num) (e:num).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
            graph_distance (bruhat_tits_edges (R,K) h)
              (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h M) = e /\
            d < e /\
            submodule R (lattice_module (R,K) h) X /\ M SUBSET X /\ X SUBSET L
              /\
            IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_scalar K (ring_pow K (h p) d):A^2^2)) L
            SUBSET X /\
            IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_scalar K (ring_pow K (h p) (e - d - 1)):A^2^2))
                  X
            SUBSET M
            ==> F`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `full_lattice (R,K) (h:B->A) X` ASSUME_TAC THENL
       [MATCH_MP_TAC FULL_LATTICE_BETWEEN THEN
        MAP_EVERY EXISTS_TAC [`p:B`; `L:A^2->bool`; `M:A^2->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!N1 N2. full_lattice (R,K) (h:B->A) N1 /\ full_lattice (R,K) h N2
                ==> graph_reachable (bruhat_tits_edges (R,K) h)
                      (lattice_vertex (R,K) h N1) (lattice_vertex (R,K) h N2)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] BRUHAT_TITS_TREE) THEN
        ASM_REWRITE_TAC[graph_tree; connected_graph] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
        REWRITE_TAC[lattice_vertices; IN_ELIM_THM] THEN ASM_MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`bruhat_tits_edges (R,K) (h:B->A)`;
                     `lattice_vertex (R,K) (h:B->A) L`;
                     `lattice_vertex (R,K) (h:B->A) X`;
                     `lattice_vertex (R,K) (h:B->A) M`]
        GRAPH_DISTANCE_TRIANGLE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                     `X:A^2->bool`; `d:num`]
                       LATTICE_VERTEX_DISTANCE_LE_SANDWICH) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `X:A^2->bool`;
                     `M:A^2->bool`; `(e:num) - (d:num) - 1`]
                       LATTICE_VERTEX_DISTANCE_LE_SANDWICH) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(d:num) < e` THEN ARITH_TAC) in
    let LFS_NOT_SUBSET_P = prove
     (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (L:A^2->bool) (M:A^2->bool)
        (e:num).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
            lattice_within K (h p) e L M /\
            graph_distance (bruhat_tits_edges (R,K) h)
              (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h M) = e /\
            0 < e
            ==> ~(M SUBSET IMAGE (ring_matrix_vector_mul K
                                   (ring_matrix_scalar K (h p))) L)`,
      REPEAT GEN_TAC THEN REWRITE_TAC[lattice_within] THEN STRIP_TAC THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_homomorphism(R:B ring,K:A ring) h /\ field (K:A ring) /\
        ring_monomorphism(R,K) h`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ring_unit K (h p)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT] THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN `submodule R (lattice_module (R,K) (h:B->A)) (L:A^2->bool)`
      ASSUME_TAC THENL [ASM_MESON_TAC[full_lattice]; ALL_TAC] THEN
      SUBGOAL_THEN
       `full_lattice (R,K) (h:B->A)
          (IMAGE (ring_matrix_vector_mul K
                   (ring_matrix_scalar K (h p):A^2^2)) L)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC FULL_LATTICE_BETWEEN THEN
        MAP_EVERY EXISTS_TAC [`p:B`; `L:A^2->bool`; `M:A^2->bool`] THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBMODULE_LATTICE_MODULE_MATRIX_IMAGE THEN
           ASM_SIMP_TAC[RING_MATRIX_SCALAR];
          MATCH_MP_TAC LATTICE_SCALAR_INTEGRAL_SUBSET THEN
          MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `lattice_vertex (R,K) (h:B->A)
          (IMAGE (ring_matrix_vector_mul K
                   (ring_matrix_scalar K (h p):A^2^2)) L) =
        lattice_vertex (R,K) h L`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
          `IMAGE (ring_matrix_vector_mul K
                   (ring_matrix_scalar K ((h:B->A) p):A^2^2)) L`]
          LATTICE_VERTEX_EQ) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
         [EXISTS_TAC `(h:B->A) p` THEN ASM_REWRITE_TAC[];
          DISCH_THEN(ACCEPT_TAC o SYM)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
        `IMAGE (ring_matrix_vector_mul K
                 (ring_matrix_scalar K ((h:B->A) p):A^2^2)) L`;
        `M:A^2->bool`; `(e:num) - 1`] LATTICE_VERTEX_DISTANCE_LE_SANDWICH) THEN
      ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:A^2` THEN
        DISCH_TAC THEN
        SUBGOAL_THEN `ring_vector K (w:A^2)` ASSUME_TAC THENL
         [MATCH_MP_TAC LATTICE_SUBMODULE_RING_VECTOR THEN
          MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`; `L:A^2->bool`] THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; RING_POW; ASSUME
          `(h:B->A) p IN ring_carrier K`;
                 ASSUME `ring_vector K (w:A^2)`] THEN
        SUBGOAL_THEN
         `ring_mul K (ring_pow K ((h:B->A) p) ((e:num) - 1)) (h p) =
          ring_pow K (h p) ((e - 1) + 1)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]; ALL_TAC] THEN
        SUBGOAL_THEN `((e:num) - 1) + 1 = e` SUBST1_TAC THENL
         [UNDISCH_TAC `0 < (e:num)` THEN ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC
         `IMAGE (ring_matrix_vector_mul K
                 (ring_matrix_scalar K (ring_pow K ((h:B->A) p) e):A^2^2)) L
          SUBSET M` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `0 < (e:num)` THEN ARITH_TAC]) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (z:A^2^2) (d:num) (e:num)
        (L:A^2->bool) (M:A^2->bool) (Y:A^2->bool).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            ring_matrix K z /\ full_lattice (R,K) h L /\ full_lattice (R,K) h M
              /\
            IMAGE (ring_matrix_vector_mul K z) L SUBSET L /\
            IMAGE (ring_matrix_vector_mul K
                    (ring_matrix_mul K
                      (ring_matrix_scalar K (ring_pow K (h p) d)) z)) M
            SUBSET M /\
            lattice_within K (h p) e L M /\
            graph_distance (bruhat_tits_edges (R,K) h)
              (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h M) = e /\
            d < e /\
            submodule R (lattice_module (R,K) h) Y /\ M SUBSET Y /\
            IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p))) L
            SUBSET Y /\
            (!x. x IN Y
                 ==> ?u v. u IN M /\
                           v IN IMAGE (ring_matrix_vector_mul K
                                        (ring_matrix_scalar K (h p))) L /\
                           x = (lambda i. ring_add K (u$i) (v$i)):A^2)
            ==> IMAGE (ring_matrix_vector_mul K z) Y SUBSET Y`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(LABEL_TAC "ychar" o check (is_forall o concl)) THEN
      SUBGOAL_THEN
       `ring_homomorphism(R:B ring,K:A ring) h /\ field (K:A ring) /\
        ring_monomorphism(R,K) h`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
      SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ring_unit K (h p)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT] THEN
        ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `submodule R (lattice_module (R,K) (h:B->A)) (L:A^2->bool) /\
        submodule R (lattice_module (R,K) h) (M:A^2->bool)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_within]) THEN
      SUBGOAL_THEN `(h:B->A) p IN IMAGE h (ring_carrier R)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!m n. ring_mul K (ring_pow K ((h:B->A) p) m) (ring_pow K (h p) n) =
              ring_pow K (h p) (m + n)`
      (LABEL_TAC "padd") THENL
       [ASM_SIMP_TAC[RING_POW_ADD]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!m. ring_mul K (ring_pow K ((h:B->A) p) m) (h p) =
            ring_pow K (h p) (m + 1)`
      (LABEL_TAC "padd1") THENL
       [SIMP_TAC[RING_POW_ADD; RING_POW_1; ASSUME `(h:B->A) p IN ring_carrier
         K`];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(!w:A^2. w IN L
                 ==> ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A)
                   p))
                       w IN L) /\
        (!w:A^2. w IN L ==> ring_matrix_vector_mul K z w IN L) /\
        (!k (w:A^2). w IN L
                 ==> ring_matrix_vector_mul K
                       (ring_matrix_scalar K (ring_pow K ((h:B->A) p) k)) w IN
                         L) /\
        (!k (w:A^2). w IN M
                 ==> ring_matrix_vector_mul K
                       (ring_matrix_scalar K (ring_pow K ((h:B->A) p) k)) w IN
                         M) /\
        (!w:A^2. w IN L
                 ==> ring_matrix_vector_mul K
                       (ring_matrix_scalar K (ring_pow K ((h:B->A) p) e)) w IN
                         M)`
      (CONJUNCTS_THEN2 (LABEL_TAC "hpL") (CONJUNCTS_THEN2 (LABEL_TAC "hzL")
        (CONJUNCTS_THEN2 (LABEL_TAC "hpowL") (CONJUNCTS_THEN2 (LABEL_TAC
          "hpowM")
          (LABEL_TAC "heL"))))) THENL
       [REPEAT CONJ_TAC THENL
         [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                         `(h:B->A) p`] LATTICE_SCALAR_INTEGRAL_SUBSET) THEN
          ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
          UNDISCH_TAC `IMAGE (ring_matrix_vector_mul K (z:A^2^2)) L SUBSET L`
            THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
          X_GEN_TAC `k:num` THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                         `p:B`; `k:num`] LATTICE_SCALAR_POW_SUBSET) THEN
          ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
          X_GEN_TAC `k:num` THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                         `p:B`; `k:num`] LATTICE_SCALAR_POW_SUBSET) THEN
          ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
          UNDISCH_TAC
           `IMAGE (ring_matrix_vector_mul K
                   (ring_matrix_scalar K (ring_pow K ((h:B->A) p) e):A^2^2)) L
            SUBSET M` THEN
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
        ALL_TAC] THEN
      SUBGOAL_THEN `!k. ring_pow K ((h:B->A) p) k IN ring_carrier K`
      (LABEL_TAC "powK") THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix K (ring_matrix_scalar K ((h:B->A) p):A^2^2)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(!w:A^2. w IN L ==> ring_vector K w) /\
        (!w:A^2. w IN M ==> ring_vector K w)`
      (CONJUNCTS_THEN2 (LABEL_TAC "rvL") (LABEL_TAC "rvM")) THENL
       [CONJ_TAC THEN X_GEN_TAC `w:A^2` THEN DISCH_TAC THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_RING_VECTOR THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THENL
         [EXISTS_TAC `L:A^2->bool`; EXISTS_TAC `M:A^2->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!w:A^2. w IN M
                ==> ring_matrix_vector_mul K
                      (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d))
                      (ring_matrix_vector_mul K z w) IN M`
      (LABEL_TAC "hdzM") THENL
       [X_GEN_TAC `w:A^2` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ring_vector K (w:A^2)` ASSUME_TAC THENL
         [USE_THEN "rvM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        USE_THEN "powK" (fun th ->
          SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC; RING_MATRIX_SCALAR; th;
                   ASSUME `ring_matrix K (z:A^2^2)`;
                   ASSUME `ring_vector K (w:A^2)`]) THEN
        UNDISCH_TAC
         `IMAGE (ring_matrix_vector_mul K
                  (ring_matrix_mul K
                    (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d))
                    (z:A^2^2))) M SUBSET M` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x:A^2. x IN Y
                ==> ?(a:A^2) (c:A^2). a IN M /\ c IN L /\
                          x = (lambda i. ring_add K (a$i)
                                 ((ring_matrix_vector_mul K
                                    (ring_matrix_scalar K ((h:B->A) p)) c)$i))`
      (LABEL_TAC "ych") THENL
       [X_GEN_TAC `x:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "ychar" (MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(Y:A^2->bool) SUBSET L` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "ych" (MP_TAC o C MATCH_MP th)) THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `c:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
            THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_LAMBDA_ADD THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET L`))
            THEN
          ASM_REWRITE_TAC[];
          USE_THEN "hpL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!v:A^2. v IN L
                ==> ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p))
                      v IN Y`
      (LABEL_TAC "hpY") THENL
       [UNDISCH_TAC
         `IMAGE (ring_matrix_vector_mul K
                  (ring_matrix_scalar K ((h:B->A) p):A^2^2)) L SUBSET Y` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN `IMAGE (ring_matrix_vector_mul K (z:A^2^2)) M SUBSET Y`
      ASSUME_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "ych" (MP_TAC o C MATCH_MP th)) THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `c:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
            THEN
        SUBGOAL_THEN `ring_vector K (a:A^2) /\ ring_vector K (c:A^2)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL [USE_THEN "rvM" MATCH_MP_TAC; USE_THEN "rvL"
           MATCH_MP_TAC]
          THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_vector_mul K z
            (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)) c) =
          ring_matrix_vector_mul K (ring_matrix_scalar K (h p))
            (ring_matrix_vector_mul K (z:A^2^2) (c:A^2))`
        (LABEL_TAC "zcomm") THENL
         [SIMP_TAC[GSYM RING_MATRIX_VECTOR_MUL_ASSOC;
                   ASSUME `ring_matrix K (z:A^2^2)`;
                   ASSUME `ring_matrix K (ring_matrix_scalar K ((h:B->A)
                     p):A^2^2)`;
                   ASSUME `ring_vector K (c:A^2)`] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN
          MATCH_MP_TAC(GSYM RING_MATRIX_SCALAR_CENTRAL) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SIMP_TAC[RING_MATRIX_VECTOR_MUL_LAMBDA_ADD_2;
          RING_VECTOR_MATRIX_VECTOR_MUL;
                 ASSUME `ring_matrix K (z:A^2^2)`; ASSUME `ring_vector K
                   (a:A^2)`] THEN
        USE_THEN "zcomm" (fun th -> REWRITE_TAC[th]) THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_LAMBDA_ADD THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
            (ASSUME `IMAGE (ring_matrix_vector_mul K (z:A^2^2)) M SUBSET Y`))
              THEN
          ASM_REWRITE_TAC[];
          USE_THEN "hpY" MATCH_MP_TAC THEN USE_THEN "hzL" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]]] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `u:A^2` THEN
      DISCH_TAC THEN REFUTE_THEN(LABEL_TAC "zu") THEN
      SUBGOAL_THEN
       `?v:A^2. v IN Y /\
                !w. w IN L
                    ==> ~(v = ring_matrix_vector_mul K
                                (ring_matrix_scalar K ((h:B->A) p)) w)`
      (LABEL_TAC "ynp") THENL
       [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                       `M:A^2->bool`; `e:num`] LFS_NOT_SUBSET_P) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [UNDISCH_TAC `(d:num) < e` THEN ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_IMAGE; NOT_FORALL_THM; NOT_IMP; NOT_EXISTS_THM]
          THEN
        DISCH_THEN(X_CHOOSE_THEN `v:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vnp"))) THEN
        EXISTS_TAC `v:A^2` THEN CONJ_TAC THENL
         [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET Y`))
           THEN
          ASM_REWRITE_TAC[];
          USE_THEN "vnp" MP_TAC THEN MESON_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `Y:A^2->bool`;
                     `IMAGE (ring_matrix_vector_mul K (z:A^2^2)) M`]
        LATTICE_SUBMODULE_SUM_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
         SUBMODULE_LATTICE_MODULE_MATRIX_IMAGE THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `W:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "wchar"))))) THEN
      SUBGOAL_THEN `(W:A^2->bool) SUBSET L` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "wchar" (MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `b:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))))
            THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_LAMBDA_ADD THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(Y:A^2->bool) SUBSET L`))
            THEN
          ASM_REWRITE_TAC[];
          USE_THEN "hzL" MATCH_MP_TAC THEN
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET L`))
            THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_CASES_TAC `W:A^2->bool = L` THENL
       [ALL_TAC;
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                       `Y:A^2->bool`; `W:A^2->bool`]
          FULL_LATTICE_NESTED_SUBMODULES_EQ) THEN
        USE_THEN "hpY" (fun th -> REWRITE_TAC[EQT_INTRO th]) THEN
        USE_THEN "ynp" (fun th -> REWRITE_TAC[EQT_INTRO th]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
        USE_THEN "zu" MP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]
          (ASSUME `IMAGE (ring_matrix_vector_mul K (z:A^2^2)) M SUBSET W`)) THEN
        ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `W:A^2->bool = L`)) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
         `IMAGE (ring_matrix_vector_mul K
            (ring_matrix_scalar K
              (ring_pow K ((h:B->A) p) ((d:num) + 1)):A^2^2)) L`]
        LATTICE_SUBMODULE_SUM_EXISTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
         SUBMODULE_LATTICE_MODULE_MATRIX_IMAGE THEN
        USE_THEN "powK" (fun th -> ASM_SIMP_TAC[RING_MATRIX_SCALAR; th]);
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `X:A^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "xchar"))))) THEN
      SUBGOAL_THEN `(X:A^2->bool) SUBSET L` ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "xchar" (MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `b:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))))
            THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_LAMBDA_ADD THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET L`))
            THEN
          ASM_REWRITE_TAC[];
          USE_THEN "hpowL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (ring_matrix_vector_mul K
          (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d):A^2^2)) L SUBSET X`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "wchar" (MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `b:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))))
            THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        USE_THEN "ych" (MP_TAC o C MATCH_MP (ASSUME `(a:A^2) IN Y`)) THEN
        DISCH_THEN(X_CHOOSE_THEN `a':A^2` (X_CHOOSE_THEN `c':A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (LABEL_TAC "adec"))))) THEN
        SUBGOAL_THEN `ring_vector K (a:A^2)` ASSUME_TAC THENL
         [USE_THEN "rvL" MATCH_MP_TAC THEN
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(Y:A^2->bool) SUBSET L`))
            THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_SCALAR_LAMBDA_ADD THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          USE_THEN "powK" MATCH_ACCEPT_TAC;
          ASM_REWRITE_TAC[];
          REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
          USE_THEN "adec" SUBST1_TAC THEN
          MATCH_MP_TAC LATTICE_SUBMODULE_SCALAR_LAMBDA_ADD THEN
          MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
          REPEAT CONJ_TAC THENL
           [ASM_REWRITE_TAC[];
            USE_THEN "powK" MATCH_ACCEPT_TAC;
            USE_THEN "rvM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
            MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET X`))
              THEN
            USE_THEN "hpowM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            SUBGOAL_THEN `ring_vector K (c':A^2)` ASSUME_TAC THENL
             [USE_THEN "rvL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
            USE_THEN "powK" (fun th ->
              SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; th;
              ASSUME `(h:B->A) p IN ring_carrier K`;
              ASSUME `ring_vector K (c':A^2)`]) THEN
            USE_THEN "padd1" (fun th -> REWRITE_TAC[th]) THEN
            MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
             `IMAGE (ring_matrix_vector_mul K
                (ring_matrix_scalar K
                  (ring_pow K ((h:B->A) p) ((d:num) + 1)):A^2^2)) L SUBSET X`))
                    THEN
            MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
          MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET X`))
            THEN
          USE_THEN "hdzM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `IMAGE (ring_matrix_vector_mul K
          (ring_matrix_scalar K
            (ring_pow K ((h:B->A) p) ((e:num) - (d:num) - 1)):A^2^2)) X SUBSET
              M`
      ASSUME_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN
        DISCH_THEN(fun th -> USE_THEN "xchar" (MP_TAC o C MATCH_MP th)) THEN
        REWRITE_TAC[IN_IMAGE] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `b:A^2`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC))))
            THEN
        DISCH_THEN(X_CHOOSE_THEN `c:A^2`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MATCH_MP_TAC LATTICE_SUBMODULE_SCALAR_LAMBDA_ADD THEN
        MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          USE_THEN "powK" MATCH_ACCEPT_TAC;
          USE_THEN "rvM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
          USE_THEN "hpowM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          SUBGOAL_THEN `ring_vector K (c:A^2)` ASSUME_TAC THENL
           [USE_THEN "rvL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          USE_THEN "powK" (fun th ->
            SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; th;
            ASSUME `ring_vector K (c:A^2)`]) THEN
          USE_THEN "padd" (fun th -> REWRITE_TAC[th]) THEN
          SUBGOAL_THEN `((e:num) - (d:num) - 1) + d + 1 = e` SUBST1_TAC THENL
           [UNDISCH_TAC `(d:num) < e` THEN ARITH_TAC; ALL_TAC] THEN
          USE_THEN "heL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `L:A^2->bool`;
                     `M:A^2->bool`; `X:A^2->bool`; `d:num`; `e:num`]
        LFS_SANDWICH) THEN
      ASM_REWRITE_TAC[]) in
  let LFS_FIRST_STEP = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (e:num)
      (L:A^2->bool) (M:A^2->bool) (Y:A^2->bool).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          full_lattice (R,K) h L /\ full_lattice (R,K) h M /\
          lattice_within K (h p) e L M /\
          graph_distance (bruhat_tits_edges (R,K) h)
            (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h M) = e /\
          0 < e /\
          submodule R (lattice_module (R,K) h) Y /\ M SUBSET Y /\
          IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K (h p))) L
          SUBSET Y /\
          (!x. x IN Y
               ==> ?u v. u IN M /\
                         v IN IMAGE (ring_matrix_vector_mul K
                                      (ring_matrix_scalar K (h p))) L /\
                         x = (lambda i. ring_add K (u$i) (v$i)):A^2)
          ==> full_lattice (R,K) h Y /\
              graph_distance (bruhat_tits_edges (R,K) h)
                (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h Y) = 1 /\
              graph_distance (bruhat_tits_edges (R,K) h)
                (lattice_vertex (R,K) h Y) (lattice_vertex (R,K) h M) = e - 1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(LABEL_TAC "ychar" o check (is_forall o concl)) THEN
    SUBGOAL_THEN
     `ring_homomorphism(R:B ring,K:A ring) h /\ field (K:A ring) /\
      ring_monomorphism(R,K) h`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ring_unit K (h p)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `submodule R (lattice_module (R,K) (h:B->A)) (L:A^2->bool) /\
      submodule R (lattice_module (R,K) h) (M:A^2->bool)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[full_lattice]; ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_within]) THEN
    SUBGOAL_THEN `(h:B->A) p IN IMAGE h (ring_carrier R)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w:A^2. w IN L
               ==> ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p))
                     w IN L) /\
      (!k (w:A^2). w IN M
               ==> ring_matrix_vector_mul K
                     (ring_matrix_scalar K (ring_pow K ((h:B->A) p) k)) w IN M)
                       /\
      (!w:A^2. w IN L
               ==> ring_matrix_vector_mul K
                     (ring_matrix_scalar K (ring_pow K ((h:B->A) p) e)) w IN M)`
    (CONJUNCTS_THEN2 (LABEL_TAC "hpL") (CONJUNCTS_THEN2 (LABEL_TAC "hpowM")
        (LABEL_TAC "heL"))) THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `L:A^2->bool`;
                       `(h:B->A) p`] LATTICE_SCALAR_INTEGRAL_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        X_GEN_TAC `k:num` THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M:A^2->bool`;
                       `p:B`; `k:num`] LATTICE_SCALAR_POW_SUBSET) THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
        UNDISCH_TAC
         `IMAGE (ring_matrix_vector_mul K
                 (ring_matrix_scalar K (ring_pow K ((h:B->A) p) e):A^2^2)) L
          SUBSET M` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!k. ring_pow K ((h:B->A) p) k IN ring_carrier K`
    (LABEL_TAC "powK") THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix K (ring_matrix_scalar K ((h:B->A) p):A^2^2)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!w:A^2. w IN L ==> ring_vector K w) /\
      (!w:A^2. w IN M ==> ring_vector K w)`
    (CONJUNCTS_THEN2 (LABEL_TAC "rvL") (LABEL_TAC "rvM")) THENL
     [CONJ_TAC THEN X_GEN_TAC `w:A^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC LATTICE_SUBMODULE_RING_VECTOR THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THENL
       [EXISTS_TAC `L:A^2->bool`; EXISTS_TAC `M:A^2->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A^2. x IN Y
              ==> ?(a:A^2) (c:A^2). a IN M /\ c IN L /\
                        x = (lambda i. ring_add K (a$i)
                               ((ring_matrix_vector_mul K
                                  (ring_matrix_scalar K ((h:B->A) p)) c)$i))`
    (LABEL_TAC "ych") THENL
     [X_GEN_TAC `x:A^2` THEN
      DISCH_THEN(fun th -> USE_THEN "ychar" (MP_TAC o C MATCH_MP th)) THEN
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Y:A^2->bool) SUBSET L` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A^2` THEN
      DISCH_THEN(fun th -> USE_THEN "ych" (MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `c:A^2`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
          THEN
      MATCH_MP_TAC LATTICE_SUBMODULE_LAMBDA_ADD THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `(M:A^2->bool) SUBSET L`))
          THEN
        ASM_REWRITE_TAC[];
        USE_THEN "hpL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `full_lattice (R,K) (h:B->A) (Y:A^2->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC FULL_LATTICE_BETWEEN THEN
      MAP_EVERY EXISTS_TAC [`p:B`; `L:A^2->bool`; `M:A^2->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
        (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h Y) <= 1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
        `L:A^2->bool`; `Y:A^2->bool`; `1:num`]
          LATTICE_VERTEX_DISTANCE_LE_SANDWICH) THEN
      SIMP_TAC[RING_POW_1; ASSUME `(h:B->A) p IN ring_carrier K`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K
        (ring_matrix_scalar K
          (ring_pow K ((h:B->A) p) ((e:num) - 1)):A^2^2)) Y SUBSET M`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A^2` THEN
      DISCH_THEN(fun th -> USE_THEN "ych" (MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A^2` (X_CHOOSE_THEN `c:A^2`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))
          THEN
      SUBGOAL_THEN `ring_vector K (c:A^2)` ASSUME_TAC THENL
       [USE_THEN "rvL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC LATTICE_SUBMODULE_SCALAR_LAMBDA_ADD THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        USE_THEN "powK" MATCH_ACCEPT_TAC;
        USE_THEN "rvM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL];
        USE_THEN "hpowM" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "powK" (fun th ->
          SIMP_TAC[RING_MATRIX_VECTOR_MUL_SCALAR_SCALAR; th;
          ASSUME `(h:B->A) p IN ring_carrier K`;
          ASSUME `ring_vector K (c:A^2)`]) THEN
        SUBGOAL_THEN
         `ring_mul K (ring_pow K ((h:B->A) p) ((e:num) - 1)) (h p) =
          ring_pow K (h p) e`
        SUBST1_TAC THENL
         [SUBGOAL_THEN `(e:num) = (e - 1) + 1`
           (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
           [UNDISCH_TAC `0 < (e:num)` THEN ARITH_TAC; ALL_TAC] THEN
          SIMP_TAC[RING_POW_ADD; RING_POW_1;
                   ASSUME `(h:B->A) p IN ring_carrier K`];
          ALL_TAC] THEN
        USE_THEN "heL" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
        (lattice_vertex (R,K) h Y) (lattice_vertex (R,K) h M) <= (e:num) - 1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
        `Y:A^2->bool`; `M:A^2->bool`; `(e:num) - 1`]
          LATTICE_VERTEX_DISTANCE_LE_SANDWICH) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`bruhat_tits_edges (R,K) (h:B->A)`;
                   `lattice_vertex (R,K) (h:B->A) L`;
                   `lattice_vertex (R,K) (h:B->A) Y`;
                   `lattice_vertex (R,K) (h:B->A) M`]
      GRAPH_DISTANCE_TRIANGLE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC BRUHAT_TITS_REACHABLE THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC LATTICE_VERTEX_IN_LATTICE_VERTICES THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `0 < (e:num)` THEN
    UNDISCH_TAC
     `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
        (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h Y) <= 1` THEN
    UNDISCH_TAC
     `graph_distance (bruhat_tits_edges (R,K) (h:B->A))
        (lattice_vertex (R,K) h Y) (lattice_vertex (R,K) h M) <= (e:num) - 1`
          THEN
    ARITH_TAC) in
  let LFS_MAP_STANDARD = prove
   (`!(R:B ring) (K:A ring) (h:B->A) (Z:B^2^2).
          ring_homomorphism(R,K) h /\ ring_matrix R Z
          ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_map h Z))
                    (standard_lattice (R,K) h) SUBSET
              standard_lattice (R,K) h`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix R (ring_mat2 ((Z:B^2^2)$1$1) (Z$1$2) (Z$2$1) (Z$2$2))`
    MP_TAC THENL
     [REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (h:B->A) (Z:B^2^2) =
      ring_mat2 (h(Z$1$1)) (h(Z$1$2)) (h(Z$2$1)) (h(Z$2$2))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
      REWRITE_TAC[RING_MATRIX_MAP_MAT2];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
      `(h:B->A)((Z:B^2^2)$1$1)`; `(h:B->A)((Z:B^2^2)$1$2)`;
      `(h:B->A)((Z:B^2^2)$2$1)`; `(h:B->A)((Z:B^2^2)$2$2)`]
      IMAGE_MAT2_STANDARD_LATTICE_SUBSET) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Z:B^2^2) (d:num) (M:A^2->bool).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          ring_matrix R Z /\ full_lattice (R,K) h M /\
          IMAGE (ring_matrix_vector_mul K
                  (ring_matrix_mul K
                    (ring_matrix_scalar K (ring_pow K (h p) d))
                    (ring_matrix_map h Z))) M SUBSET M /\
          d < graph_distance (bruhat_tits_edges (R,K) h)
                (standard_lattice_vertex (R,K) h) (lattice_vertex (R,K) h M)
          ==> ?Y. full_lattice (R,K) h Y /\
                  graph_distance (bruhat_tits_edges (R,K) h)
                    (standard_lattice_vertex (R,K) h)
                    (lattice_vertex (R,K) h Y) = 1 /\
                  graph_distance (bruhat_tits_edges (R,K) h)
                    (lattice_vertex (R,K) h Y) (lattice_vertex (R,K) h M) =
                  graph_distance (bruhat_tits_edges (R,K) h)
                    (standard_lattice_vertex (R,K) h)
                    (lattice_vertex (R,K) h M) - 1 /\
                  {standard_lattice_vertex (R,K) h, lattice_vertex (R,K) h Y} IN
                  bruhat_tits_edges (R,K) h /\
                  IMAGE (ring_matrix_vector_mul K (ring_matrix_map h Z)) Y
                  SUBSET Y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix K (ring_matrix_map (h:B->A) (Z:B^2^2))`
    ASSUME_TAC THENL [ASM_MESON_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h)
         (standard_lattice_vertex (R,K) h) (lattice_vertex (R,K) h M)`;
      `standard_lattice_vertex (R:B ring,K:A ring) h`;
      `lattice_vertex (R:B ring,K:A ring) h M`]
      LATTICE_VERTEX_DISTANCE_IMP_WITHIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                   LATTICE_VERTEX_IN_LATTICE_VERTICES; LE_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[lattice_vertex_within] THEN
    DISCH_THEN(X_CHOOSE_THEN `L:A^2->bool`
     (X_CHOOSE_THEN `M1:A^2->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A) (Z:B^2^2)))
        (L:A^2->bool) SUBSET L`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        LATTICE_VERTEX_EQ_MATRIX_STABLE) THEN
      EXISTS_TAC `standard_lattice (R:B ring,K:A ring) h` THEN
      ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE; LFS_MAP_STANDARD] THEN
      REWRITE_TAC[GSYM standard_lattice_vertex] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (ring_matrix_vector_mul K
             (ring_matrix_mul K
               (ring_matrix_scalar K (ring_pow K ((h:B->A) p) d))
               (ring_matrix_map h (Z:B^2^2)))) (M1:A^2->bool) SUBSET M1`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
        LATTICE_VERTEX_EQ_MATRIX_STABLE) THEN
      EXISTS_TAC `M:A^2->bool` THEN ASM_REWRITE_TAC[RING_MATRIX_MUL];
      ALL_TAC] THEN
    UNDISCH_TAC `standard_lattice_vertex (R:B ring,K:A ring) (h:B->A) =
                 lattice_vertex (R,K) h (L:A^2->bool)` THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `lattice_vertex (R:B ring,K:A ring) (h:B->A) M =
                 lattice_vertex (R,K) h (M1:A^2->bool)` THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    ABBREV_TAC
     `e = graph_distance (bruhat_tits_edges (R:B ring,K:A ring) (h:B->A))
            (lattice_vertex (R,K) h L) (lattice_vertex (R,K) h M1)` THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `M1:A^2->bool`;
      `IMAGE (ring_matrix_vector_mul K (ring_matrix_scalar K ((h:B->A) p)))
         (L:A^2->bool)`] LATTICE_SUBMODULE_SUM_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[full_lattice];
        MATCH_MP_TAC SUBMODULE_LATTICE_MODULE_MATRIX_IMAGE THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR] THEN ASM_SMT_TAC[full_lattice]];
      DISCH_THEN(X_CHOOSE_THEN `Y:A^2->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `ring_matrix_map (h:B->A) (Z:B^2^2)`; `d:num`; `e:num`; `L:A^2->bool`;
      `M1:A^2->bool`; `Y:A^2->bool`] LATTICE_FIRST_STEP_STABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `e:num`;
      `L:A^2->bool`; `M1:A^2->bool`; `Y:A^2->bool`] LFS_FIRST_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(d:num) < e` THEN ARITH_TAC;
      STRIP_TAC] THEN
    EXISTS_TAC `Y:A^2->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GRAPH_DISTANCE_EQ_1 THEN
    ASM_SIMP_TAC[BRUHAT_TITS_REACHABLE; LATTICE_VERTEX_IN_LATTICE_VERTICES]);;

let LFS_TWISTED_FIXED_GAL = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (d:A^2^2) x.
        ring_homomorphism(R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        x IN lattice_vertices (R,K) h /\
        lattice_vertex_twisted_action K d f x = x /\
        lattice_vertex_action K d x = x
        ==> lattice_vertex_gal_action f x = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lattice_vertex_twisted_action] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_action (general_linear_group K:(A^2^2)group)
      (lattice_vertices (R,K) (h:B->A)) (lattice_vertex_action K)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ACTION_LATTICE_VERTEX_ACTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_vertex_gal_action (f:A->A) x IN
    lattice_vertices (R:B ring,K:A ring) h`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group (K:A ring):(A^2^2)group`;
                 `lattice_vertices (R:B ring,K:A ring) h`;
                 `lattice_vertex_action (K:A ring)`; `d:A^2^2`;
                 `lattice_vertex_gal_action (f:A->A) x`] GROUP_ACTION_LINV)
                   THEN
  MP_TAC(ISPECL [`general_linear_group (K:A ring):(A^2^2)group`;
                 `lattice_vertices (R:B ring,K:A ring) h`;
                 `lattice_vertex_action (K:A ring)`; `d:A^2^2`;
                 `x:(A^2->bool)->bool`] GROUP_ACTION_LINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]);;

let LATTICE_VERTEX_WITHIN_OF_TWISTED_FIXED_DESCENT =
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num) (n:num)
      (dl:D^2^2) (lam:D) (Yd:D^2^2) (nu:D) (Z:D^2^2).
          field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < d /\
          dl IN group_carrier(general_linear_group R') /\ ring_unit R' lam /\
          ring_matrix R' Yd /\
          dl = ring_matrix_add R' (ring_matrix_scalar R' lam)
                 (ring_matrix_mul R'
                   (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Yd) /\
          nu IN ring_carrier R' /\ ring_matrix R' Z /\
          ring_matrix_add R' (ring_matrix_scalar R' nu)
            (ring_matrix_mul R'
              (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Z) IN
          group_carrier(general_linear_group R') /\
          sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n
            (ring_matrix_map h' dl) =
          ring_matrix_map h'
            (ring_matrix_add R' (ring_matrix_scalar R' nu)
              (ring_matrix_mul R'
                (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Z)) /\
          ~ring_divides R' (j' p) (Z$2$1) /\
          (!t. t IN ring_carrier R
               ==> ~ring_divides R' (j' p)
                     (ring_sub R'
                       (ring_add R' (ring_mul R' (Z$1$1) (j' t)) (Z$1$2))
                       (ring_mul R' (j' t)
                         (ring_add R' (ring_mul R' (Z$2$1) (j' t))
                           (Z$2$2)))))
          ==> !v. v IN twisted_fixed_vertex_set (R',K') h'
                         (ring_matrix_map h' dl) s
                  ==> lattice_vertex_within (R',K') h' (h'(j' p)) d
                        (standard_lattice_vertex (R',K') h') v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x. lattice_vertex_within (R',K') (h':D->C) (h'((j':B->D) p)) d
            (standard_lattice_vertex (R',K') h') x
          ==> x IN fixed_vertex_set (R',K') h'
                     (ring_matrix_map h' (dl:D^2^2))`
    (LABEL_TAC "b1") THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC LATTICE_VERTEX_WITHIN_STANDARD_FIXED THEN
      MAP_EVERY EXISTS_TAC [`(j':B->D) p`; `lam:D`; `Yd:D^2^2`; `d:num`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o
      check (fun th -> lhs(concl th) = `dl:D^2^2`)) THEN
    SUBGOAL_THEN `ring_homomorphism(R':D ring,K':C ring) h'` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut])
      THEN
    SUBGOAL_THEN `ring_homomorphism(K':C ring,K') s` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(j':B->D) p IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R' (dl:D^2^2) /\ ring_unit R' (ring_matrix_det R' dl)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(dl:D^2^2) IN group_carrier(general_linear_group(R':D ring))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (h':D->C) (dl:D^2^2) IN
      group_carrier(general_linear_group (K':C ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R':D ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix K' (ring_matrix_map (h':D->C) (dl:D^2^2))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `lattice_vertex_twisted_action K' (ring_matrix_map (h':D->C) (dl:D^2^2))
        s (standard_lattice_vertex (R',K') h') =
      standard_lattice_vertex (R',K') h'`
    ASSUME_TAC THENL
     [REWRITE_TAC[lattice_vertex_twisted_action] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
        `s':D->D`] LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "b1" (MP_TAC o
        SPEC `standard_lattice_vertex (R':D ring,K':C ring) h'`) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC LATTICE_VERTEX_WITHIN_REFL THEN
        ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES];
        REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `v:(C^2->bool)->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `v IN fixed_vertex_set (R',K') (h':D->C)
        (ring_matrix_map h'
          (ring_matrix_add R' (ring_matrix_scalar R' (nu:D))
            (ring_matrix_mul R'
              (ring_matrix_scalar R' (ring_pow R' ((j':B->D) p) d))
              (Z:D^2^2))))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
        `ring_matrix_map (h':D->C) (dl:D^2^2)`; `s:C->C`; `n:num`]
        TWISTED_FIXED_SUBSET_FIXED) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `v IN lattice_vertices (R',K') (h':D->C) /\
      lattice_vertex_twisted_action K' (ring_matrix_map h' (dl:D^2^2)) s v = v`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `v IN twisted_fixed_vertex_set (R',K') (h':D->C)
                         (ring_matrix_map h' (dl:D^2^2)) s` THEN
      REWRITE_TAC[twisted_fixed_vertex_set; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]) THEN
    DISCH_THEN(X_CHOOSE_THEN `M:C^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `nu:D`; `Z:D^2^2`; `d:num`; `M:C^2->bool`]
        FIXED_VERTEX_SCALAR_ADD_POW_STABLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `d:num`; `standard_lattice_vertex (R':D ring,K':C ring) h'`;
      `lattice_vertex (R':D ring,K':C ring) h' M`]
      LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                   LATTICE_VERTEX_IN_LATTICE_VERTICES];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `Z:D^2^2`; `d:num`; `M:C^2->bool`]
        LATTICE_VERTEX_STABLE_FIRST_STEP_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Y:C^2->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`lattice_vertices (R':D ring,K':C ring) h'`;
      `bruhat_tits_edges (R':D ring,K':C ring) h'`;
      `lattice_vertex_twisted_action K' (ring_matrix_map (h':D->C) (dl:D^2^2))
         (s:C->C)`;
      `standard_lattice_vertex (R':D ring,K':C ring) h'`;
      `lattice_vertex (R':D ring,K':C ring) h' Y`;
      `lattice_vertex (R':D ring,K':C ring) h' M`;
      `graph_distance (bruhat_tits_edges (R':D ring,K':C ring) h')
         (standard_lattice_vertex (R',K') h') (lattice_vertex (R',K') h' M)`]
     GRAPH_TREE_ISOMETRY_FIXED_FIRST_STEP) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[BRUHAT_TITS_TREE; BRUHAT_TITS_REACHABLE;
        STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
        LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
        EXISTS_TAC `s':D->D` THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE THEN
        EXISTS_TAC `s':D->D` THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `(d:num) < graph_distance (bruhat_tits_edges (R':D ring,K':C ring) h')
            (standard_lattice_vertex (R',K') h') (lattice_vertex (R',K') h' M)`
        THEN ARITH_TAC];
      DISCH_TAC] THEN
    USE_THEN "b1" (MP_TAC o SPEC `lattice_vertex (R':D ring,K':C ring) h' Y`)
      THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_DISTANCE_IMP_WITHIN THEN
      ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                   LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
      UNDISCH_TAC `0 < (d:num)` THEN ARITH_TAC;
      DISCH_THEN(STRIP_ASSUME_TAC o
        REWRITE_RULE[fixed_vertex_set; IN_ELIM_THM])] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
      `ring_matrix_map (h':D->C) (dl:D^2^2)`;
      `lattice_vertex (R':D ring,K':C ring) h' Y`] LFS_TWISTED_FIXED_GAL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LATTICE_VERTEX_IN_LATTICE_VERTICES]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
      `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
      `Z:D^2^2`; `Y:C^2->bool`] LATTICE_VERTEX_GAL_FIXED_NEIGHBOUR_NOT_STABLE)
        THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;

let SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (s:A->A) (s':B->B) (n:num) (x:B^N^N).
        ring_homomorphism(R,K) h /\
        lattice_integral_aut ((R,K),h) (s,s') /\
        x IN group_carrier(general_linear_group R)
        ==> sigma_norm_pow (general_linear_group R) (ring_matrix_map s') n x
            IN group_carrier(general_linear_group R) /\
            ring_matrix_map h
              (sigma_norm_pow (general_linear_group R) (ring_matrix_map s')
                 n x) =
            sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n
              (ring_matrix_map h x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
  SUBGOAL_THEN
   `ring_homomorphism(K:A ring,K) s /\ ring_homomorphism(R:B ring,R) s'`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (general_linear_group R:(B^N^N)group,
                        general_linear_group R) (ring_matrix_map s') /\
    group_homomorphism (general_linear_group R:(B^N^N)group,
                        general_linear_group (K:A ring))
                       (ring_matrix_map (h:B->A))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B^N^N. y IN group_carrier(general_linear_group R)
              ==> ring_matrix_map s' y IN group_carrier(general_linear_group R)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (general_linear_group R:(B^N^N)group,
                          general_linear_group R) (ring_matrix_map s')` THEN
    SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SIGMA_NORM_POW_HOM THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `y:B^N^N` THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_map (\z:B. (s:A->A)((h:B->A) z)) (y:B^N^N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN ASM_SIMP_TAC[]]);;

(* Galois-fixed vertex sets under base change, via the twisted norm. *)
let TWISTED_FIXED_VERTEX_SET_EQ_IMAGE_BASE_CHANGE_NORM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
     (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:B^2^2)
     (dl:D^2^2).
        DVR R /\ field_of_fractions (R,K) h /\
        DVR R' /\ field_of_fractions (R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        lattice_integral_aut ((R',K'),h') (s,s') /\
        (!x. x IN ring_carrier K ==> s(j x) = j x) /\
        (!y. y IN ring_carrier K' ==> ITER n s y = y) /\
        p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
        (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
             ==> x IN IMAGE h (ring_carrier R)) /\
        (!z. ring_unit K' z
             ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                       z = ring_mul K' (j w) (h' u)) /\
        (!t. t IN ring_carrier R' /\
             ring_divides R' (j' p) (ring_sub R' (s' t) t)
             ==> ?t0. t0 IN ring_carrier R /\
                      ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
        c IN group_carrier(general_linear_group R) /\
        dl IN group_carrier(general_linear_group R') /\
        sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n dl =
        ring_matrix_map j' c /\
        fixed_vertex_set (R',K') h' (ring_matrix_map h' (ring_matrix_map j' c))
        SUBSET fixed_vertex_set (R',K') h' (ring_matrix_map h' dl)
        ==> twisted_fixed_vertex_set (R',K') h' (ring_matrix_map h' dl) s =
            IMAGE (vertex_base_change (R',K') h' j)
                  (fixed_vertex_set (R,K) h (ring_matrix_map h c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "sub" o
    REWRITE_RULE[SUBSET; fixed_vertex_set; IN_ELIM_THM] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "SUBSET" with Failure _ -> false)) THEN
  SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h /\
                ring_homomorphism(R':D ring,K':C ring) h'`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
  THEN
  SUBGOAL_THEN `ring_homomorphism(K',K') (s:C->C) /\
                ring_homomorphism(R',R') (s':D->D)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `lattice_integral_aut ((R',K'),(h':D->C)) ((s:C->C),(s':D->D))` THEN
    SIMP_TAC[lattice_integral_aut; ring_automorphism;
             RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R (c:B^2^2) /\ ring_unit R (ring_matrix_det R c) /\
    ring_matrix R' (dl:D^2^2) /\ ring_unit R' (ring_matrix_det R' dl)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:B^2^2) IN group_carrier(general_linear_group R)` THEN
    UNDISCH_TAC `(dl:D^2^2) IN group_carrier(general_linear_group R')` THEN
    REWRITE_TAC[el 0 (CONJUNCTS GENERAL_LINEAR_GROUP); IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (c:B^2^2) IN
    group_carrier(general_linear_group K) /\
    ring_matrix_map (h':D->C) (dl:D^2^2) IN
    group_carrier(general_linear_group K')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THENL
     [EXISTS_TAC `R:B ring`; EXISTS_TAC `R':D ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (c:B^2^2)) =
    ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) c)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_matrix_map (\x. (h':D->C) ((j':B->D) x)) (c:B^2^2)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group K') (ring_matrix_map (s:C->C)) n
      (ring_matrix_map (h':D->C) (dl:D^2^2)) =
    ring_matrix_map h' (ring_matrix_map (j':B->D) (c:B^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
                   `s':D->D`; `n:num`; `dl:D^2^2`]
      SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM o CONJUNCT2);
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `v:(C^2->bool)->bool` THEN
  REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET; IN_IMAGE; fixed_vertex_set;
              IN_ELIM_THM] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                   `ring_matrix_map (h':D->C) (dl:D^2^2)`; `s:C->C`;
                   `n:num`] TWISTED_FIXED_SUBSET_FIXED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_TWISTED_FIXED_VERTEX_SET; fixed_vertex_set;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `v:(C^2->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPEC `v:(C^2->bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
                   `s':D->D`; `ring_matrix_map (h':D->C) (dl:D^2^2)`;
                   `v:(C^2->bool)->bool`] LFS_TWISTED_FIXED_GAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`;
                   `s':D->D`; `p:B`; `v:(C^2->bool)->bool`]
      LATTICE_VERTEX_GAL_FIXED_DESCENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:(A^2->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    EXISTS_TAC `w:(A^2->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
                   `lattice_vertex_action K (ring_matrix_map (h:B->A)
                      (c:B^2^2)) (w:(A^2->bool)->bool)`;
                   `w:(A^2->bool)->bool`] VERTEX_BASE_CHANGE_INJECTIVE) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
                   `ring_matrix_map (h:B->A) (c:B^2^2)`;
                   `w:(A^2->bool)->bool`] VERTEX_BASE_CHANGE_ACTION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `w:(A^2->bool)->bool`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
                   `w:(A^2->bool)->bool`]
      VERTEX_BASE_CHANGE_IN_LATTICE_VERTICES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[lattice_vertex_twisted_action] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`;
                   `s':D->D`; `w:(A^2->bool)->bool`]
      LATTICE_VERTEX_GAL_ACTION_BASE_CHANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `lattice_vertex_action K'
        (ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (c:B^2^2)))
        (vertex_base_change (R',K') h' (j:A->C) (w:(A^2->bool)->bool)) =
      vertex_base_change (R',K') h' j w`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                     `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
                     `ring_matrix_map (h:B->A) (c:B^2^2)`;
                     `w:(A^2->bool)->bool`] VERTEX_BASE_CHANGE_ACTION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    USE_THEN "sub" (MP_TAC o SPEC
      `vertex_base_change (R',K') (h':D->C) (j:A->C)
         (w:(A^2->bool)->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Twisted counts under base change and sigma-conjugation.                   *)
(* ------------------------------------------------------------------------- *)

let TWISTED_UNIT_ORBITAL_COUNT_SIGMA_CONJ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (P:A^2^2) (d:A^2^2).
        ring_homomorphism(R,K) h /\ lattice_integral_aut ((R,K),h) (f,g) /\
        P IN group_carrier(general_linear_group K) /\
        d IN group_carrier(general_linear_group K)
        ==> twisted_unit_orbital_count (R,K) h
              (ring_matrix_mul K (ring_matrix_mul K (ring_matrix_inv K P) d)
                (ring_matrix_map f P)) f =
            twisted_unit_orbital_count (R,K) h d f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(K,K) (f:A->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A))
                   (f:A->A,g:B->B)` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv K (P:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix_inv K (P:A^2^2) =
                  group_inv (general_linear_group K) P` SUBST1_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP];
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:A->A) (P:A^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP
     (INST_TYPE [`:2`,`:N`] GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP)
     (ASSUME `ring_homomorphism(K,K) (f:A->A)`)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix K (P:A^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul K (ring_matrix_inv K (P:A^2^2)) (d:A^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_action (general_linear_group K:(A^2^2)group)
      (lattice_vertices (R:B ring,K:A ring) (h:B->A))
      (lattice_vertex_action K)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_ACTION_LATTICE_VERTEX_ACTION THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R:B ring,K:A ring) (h:B->A)
        ==> lattice_vertex_action K (ring_matrix_inv K (P:A^2^2))
              (lattice_vertex_action K P x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (K:A ring):(A^2^2)group`;
                   `lattice_vertices (R:B ring,K:A ring) (h:B->A)`;
                   `lattice_vertex_action (K:A ring)`; `P:A^2^2`;
                   `x:(A^2->bool)->bool`] GROUP_ACTION_LINV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R:B ring,K:A ring) (h:B->A)
        ==> lattice_vertex_action K (P:A^2^2)
              (lattice_vertex_action K (ring_matrix_inv K P) x) = x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`general_linear_group (K:A ring):(A^2^2)group`;
                   `lattice_vertices (R:B ring,K:A ring) (h:B->A)`;
                   `lattice_vertex_action (K:A ring)`; `P:A^2^2`;
                   `x:(A^2->bool)->bool`] GROUP_ACTION_RINV) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R:B ring,K:A ring) (h:B->A)
        ==> lattice_vertex_gal_action (f:A->A) x IN lattice_vertices (R,K) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R:B ring,K:A ring) (h:B->A)
        ==> lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x IN
            lattice_vertices (R,K) h`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R:B ring,K:A ring) (h:B->A)
        ==> (lattice_vertex_twisted_action K
              (ring_matrix_mul K
                (ring_matrix_mul K (ring_matrix_inv K (P:A^2^2)) (d:A^2^2))
                (ring_matrix_map (f:A->A) P)) f x = x <=>
             lattice_vertex_twisted_action K d f (lattice_vertex_action K P x) =
             lattice_vertex_action K P x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `lattice_vertex_gal_action (f:A->A) x IN
      lattice_vertices (R:B ring,K:A ring) (h:B->A)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `lattice_vertex_action (K:A ring) (P:A^2^2) x IN
      lattice_vertices (R:B ring,K) (h:B->A)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `lattice_vertex_twisted_action K
        (ring_matrix_mul K
          (ring_matrix_mul K (ring_matrix_inv K (P:A^2^2)) (d:A^2^2))
          (ring_matrix_map (f:A->A) P)) f x =
      lattice_vertex_action K (ring_matrix_inv K P)
        (lattice_vertex_twisted_action K d f (lattice_vertex_action K P x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[lattice_vertex_twisted_action] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`;
                     `P:A^2^2`; `x:(A^2->bool)->bool`]
               LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                     `ring_matrix_mul K (ring_matrix_inv K (P:A^2^2))
                        (d:A^2^2)`;
                     `ring_matrix_map (f:A->A) (P:A^2^2)`;
                     `lattice_vertex_gal_action (f:A->A)
                        (x:(A^2->bool)->bool)`]
               LATTICE_VERTEX_ACTION_MUL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC LATTICE_VERTEX_ACTION_MUL THEN
      MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `lattice_vertex_action (K:A ring)
                                     (P:A^2^2)`) THEN
      ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES];
      DISCH_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN twisted_fixed_vertex_set (R:B ring,K:A ring) (h:B->A)
                 (ring_matrix_mul K
                   (ring_matrix_mul K (ring_matrix_inv K (P:A^2^2))
                     (d:A^2^2)) (ring_matrix_map (f:A->A) P)) f /\
          y IN twisted_fixed_vertex_set (R,K) h
                 (ring_matrix_mul K
                   (ring_matrix_mul K (ring_matrix_inv K P) d)
                   (ring_matrix_map f P)) f /\
          lattice_vertex_action K P x = lattice_vertex_action K P y
          ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[twisted_fixed_vertex_set; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `lattice_vertex_action (K:A ring)
                                      (ring_matrix_inv K (P:A^2^2))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[twisted_unit_orbital_count] THEN
  SUBGOAL_THEN
   `twisted_fixed_vertex_set (R:B ring,K:A ring) (h:B->A) (d:A^2^2)
      (f:A->A) =
    IMAGE (lattice_vertex_action K (P:A^2^2))
      (twisted_fixed_vertex_set (R,K) h
        (ring_matrix_mul K (ring_matrix_mul K (ring_matrix_inv K P) d)
          (ring_matrix_map f P)) f)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_IMAGE; twisted_fixed_vertex_set; IN_ELIM_THM] THEN
    GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      EXISTS_TAC `lattice_vertex_action (K:A ring)
                    (ring_matrix_inv K (P:A^2^2)) x` THEN
      ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES];
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_comb o lhs o concl)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (is_var o lhs o concl)) THEN
      ASM_SIMP_TAC[LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[REWRITE_RULE[ETA_AX] (MATCH_MP FINITE_IMAGE_INJ_EQ th)]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let TWISTED_UNIT_ORBITAL_COUNT_MAP_SIGMA_CONJ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (P0:B^2^2) (d0:B^2^2).
        ring_homomorphism(R,K) h /\ lattice_integral_aut ((R,K),h) (f,g) /\
        P0 IN group_carrier(general_linear_group R) /\
        d0 IN group_carrier(general_linear_group R)
        ==> twisted_unit_orbital_count (R,K) h
              (ring_matrix_map h
                (ring_matrix_mul R
                  (ring_matrix_mul R (ring_matrix_inv R P0) d0)
                  (ring_matrix_map g P0))) f =
            twisted_unit_orbital_count (R,K) h (ring_matrix_map h d0) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,R) (g:B->B) /\
    (!r. r IN ring_carrier R ==> (f:A->A)((h:B->A) r) = h(g r))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),(h:B->A))
                   (f:A->A,g:B->B)` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv R (P0:B^2^2) IN group_carrier(general_linear_group R)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_matrix_inv R (P0:B^2^2) =
                  group_inv (general_linear_group R) P0` SUBST1_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP];
      MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (P0:B^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (d0:B^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (ring_matrix_inv R (P0:B^2^2))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (ring_matrix_map (g:B->B) (P0:B^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `P0:B^2^2`]
    RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `d0:B^2^2`]
    RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (ring_matrix_map (g:B->B) (P0:B^2^2)) =
    ring_matrix_map (f:A->A) (ring_matrix_map h P0)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_matrix_map (\x:B. (h:B->A)((g:B->B) x)) (P0:B^2^2)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `ring_matrix_mul R (ring_matrix_inv R P0) (d0:B^2^2)`;
                 `ring_matrix_map (g:B->B) (P0:B^2^2)`]
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `ring_matrix_inv R (P0:B^2^2)`; `d0:B^2^2`]
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`;
                       `ring_matrix_map (h:B->A) (P0:B^2^2)`;
                       `ring_matrix_map (h:B->A) (d0:B^2^2)`]
    TWISTED_UNIT_ORBITAL_COUNT_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[]);;

let SIGMA_NORM_POW_SIGMA_CONJ_SCALAR_ADD = prove
 (`!(R:B ring) (s:B->B) (n:num) (dl:B^N^N) (P:B^N^N) (nu:B) (c:B)
    (Y:B^N^N).
        ring_homomorphism(R,R) s /\
        (!x. x IN ring_carrier R ==> ITER n s x = x) /\
        dl IN group_carrier(general_linear_group R) /\
        P IN group_carrier(general_linear_group R) /\
        nu IN ring_carrier R /\ c IN ring_carrier R /\ ring_matrix R Y /\
        sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n dl =
        ring_matrix_add R (ring_matrix_scalar R nu)
          (ring_matrix_mul R (ring_matrix_scalar R c) Y)
        ==> sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n
              (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) dl)
                (ring_matrix_map s P)) =
            ring_matrix_add R (ring_matrix_scalar R nu)
              (ring_matrix_mul R (ring_matrix_scalar R c)
                (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) Y)
                  P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix R (P:B^N^N) /\ ring_matrix R (dl:B^N^N) /\
                ring_unit R (ring_matrix_det R (P:B^N^N))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(P:B^N^N) IN group_carrier(general_linear_group R)` THEN
    UNDISCH_TAC `(dl:B^N^N) IN group_carrier(general_linear_group R)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (ring_matrix_map (s:B->B) (P:B^N^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ITER k (ring_matrix_map (s:B->B)) (P:B^N^N) =
        ring_matrix_map (ITER k s) P`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    REWRITE_TAC[ring_matrix_map; ITER] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN `ITER n (ring_matrix_map (s:B->B)) (P:B^N^N) = P`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_matrix_map] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
    UNDISCH_TAC `ring_matrix R (P:B^N^N)` THEN
    UNDISCH_TAC `!x. x IN ring_carrier R ==> ITER n (s:B->B) x = x` THEN
    REWRITE_TAC[ring_matrix] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) dl)
      (ring_matrix_map s P) =
    ring_matrix_mul R (ring_matrix_inv R (P:B^N^N))
      (ring_matrix_mul R (dl:B^N^N) (ring_matrix_map (s:B->B) P))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group R:(B^N^N)group`;
                 `ring_matrix_map (s:B->B):B^N^N->B^N^N`;
                 `n:num`; `P:B^N^N`; `dl:B^N^N`] SIGMA_NORM_POW_SIGMA_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
              CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ADD; RING_MATRIX_MUL; RING_MATRIX_SCALAR;
               RING_MATRIX_INV] THEN
  BINOP_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `nu:B`; `P:B^N^N`]
      RING_MATRIX_SCALAR_CENTRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_SCALAR;
                 RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID];
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_SCALAR;
                 RING_MATRIX_MUL] THEN
    MP_TAC(ISPECL [`R:B ring`; `c:B`; `ring_matrix_inv R (P:B^N^N)`]
      RING_MATRIX_SCALAR_CENTRAL) THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;

let RING_MATRIX_MAP_SIGMA_CONJ_SCALAR = prove
 (`!(R:B ring) (L:C ring) (kap:B->C) (s:B->B) (f:C->C) (dl:B^N^N)
    (P:B^N^N) (l:C).
        ring_homomorphism(R,L) kap /\ ring_homomorphism(R,R) s /\
        (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
        ring_matrix R dl /\ P IN group_carrier(general_linear_group R) /\
        l IN ring_carrier L /\
        ring_matrix_mul L (ring_matrix_map kap dl)
          (ring_matrix_map f (ring_matrix_map kap P)) =
        ring_matrix_mul L (ring_matrix_scalar L l) (ring_matrix_map kap P)
        ==> ring_matrix_map kap
              (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) dl)
                (ring_matrix_map s P)) =
            ring_matrix_scalar L l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix R (P:B^N^N)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (ring_matrix_map (s:B->B) (P:B^N^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix L (ring_matrix_map (kap:B->C) (dl:B^N^N))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `kap:B->C`; `P:B^N^N`]
    RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix L (ring_matrix_map (kap:B->C) (P:B^N^N)) /\
    ring_unit L (ring_matrix_det L (ring_matrix_map kap P))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix_map (kap:B->C) (P:B^N^N) IN
                 group_carrier(general_linear_group L)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (kap:B->C) (ring_matrix_map (s:B->B) (P:B^N^N)) =
    ring_matrix_map (f:C->C) (ring_matrix_map kap P)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_matrix_map (\x:B. (kap:B->C)((s:B->B) x)) (P:B^N^N)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN BETA_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `kap:B->C`;
                 `ring_matrix_mul R (ring_matrix_inv R P) (dl:B^N^N)`;
                 `ring_matrix_map (s:B->B) (P:B^N^N)`]
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `L:C ring`; `kap:B->C`;
                 `ring_matrix_inv R (P:B^N^N)`; `dl:B^N^N`]
    RING_MATRIX_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_INV]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix L (ring_matrix_map (f:C->C)
                    (ring_matrix_map (kap:B->C) (P:B^N^N)))`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `ring_matrix_map (kap:B->C) (ring_matrix_map (s:B->B) (P:B^N^N)) =
      ring_matrix_map (f:C->C) (ring_matrix_map kap P)`)) THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV] THEN
  MP_TAC(ISPECL [`L:C ring`; `l:C`; `ring_matrix_map (kap:B->C) (P:B^N^N)`]
    RING_MATRIX_SCALAR_CENTRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_SCALAR;
               RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert 90 for the twisted norm.                                          *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR = prove
 (`!(L:C ring) (f:C->C) (n:num) (c1:C) (c2:C) (u:num->C) (w:num->C).
        field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
        (!i j. i < n /\ j < n /\
               (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
               ==> i = j) /\
        c1 IN ring_carrier L /\ c2 IN ring_carrier L /\
        (!i. u i IN ring_carrier L) /\ (!i. w i IN ring_carrier L) /\
        (!x. x IN ring_carrier L
             ==> ring_add L
                  (ring_mul L c1
                    (ring_sum L {i | i < n}
                      (\i. ring_mul L (u i) (ITER i f x))))
                  (ring_mul L c2
                    (ring_sum L {i | i < n}
                      (\i. ring_mul L (w i) (ITER i f x)))) = ring_0 L)
        ==> ring_add L (ring_mul L c1 (u 0)) (ring_mul L c2 (w 0)) =
            ring_0 L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ring_homomorphism(L,L) (ITER i (f:C->C))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN `ITER 0 (f:C->C) = I` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM];
        REWRITE_TAC[RING_HOMOMORPHISM_I]];
      SUBGOAL_THEN `ITER (SUC i) (f:C->C) = f o ITER i f` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `L:C ring` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN ring_carrier L ==> ITER i (f:C->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC `i:num`
     (ASSUME `!i. ring_homomorphism(L,L) (ITER i (f:C->C))`)) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ ~(ITER i (f:C->C) = ITER j f)
          ==> ?x. x IN ring_carrier L /\ ~(ITER i f x = ITER j f x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REFUTE_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    SUBGOAL_THEN `i:num = j` SUBST_ALL_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\ ITER i (f:C->C) = ITER j f ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < n ==> (@i. i < n /\ ITER i (f:C->C) = ITER k f) = k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `j:num` THEN BETA_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = \i. ring_add L (ring_mul L c1 ((u:num->C) i))
                       (ring_mul L c2 ((w:num->C) i))` THEN
  SUBGOAL_THEN `!i. (a:num->C) i IN ring_carrier L` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier L
        ==> ring_sum L {i | i < n}
              (\i. ring_mul L ((a:num->C) i) (ITER i (f:C->C) x)) =
            ring_0 L`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i. ring_mul L ((u:num->C) i) (ITER i (f:C->C) x) IN ring_carrier L /\
          ring_mul L ((w:num->C) i) (ITER i f x) IN ring_carrier L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "a" THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL;
                 RING_SUM_ADD; RING_SUM_LMUL; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier L
        ==> ring_sum L (IMAGE (\i. ITER i (f:C->C)) {i | i < n})
              (\kf. ring_mul L ((a:num->C) (@i. i < n /\ ITER i f = kf))
                               (kf x)) =
            ring_0 L`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:C ring`; `\i. ITER i (f:C->C)`;
      `\kf. ring_mul L ((a:num->C) (@i. i < n /\ ITER i (f:C->C) = kf))
                       (kf x)`;
      `{i:num | i < n}`] RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum L {i | i < n}
        (\i. ring_mul L ((a:num->C) i) (ITER i (f:C->C) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      BETA_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`L:C ring`; `L:C ring`; `IMAGE (\i. ITER i (f:C->C)) {i | i < n}`;
    `\kf:C->C. (a:num->C) (@i. i < n /\ ITER i f = kf)`]
   RING_HOMOMORPHISMS_INDEPENDENT_SET)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                IN_ELIM_THM] THEN
    BETA_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ITER 0 (f:C->C)`) THEN ANTS_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN BETA_TAC THEN
    EXISTS_TAC `0:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "a" THEN BETA_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

let HILBERT_90_SIGMA_NORM_POW =
  let LFS_H90_COLUMN = prove
   (`!(L:C ring) (f:C->C) (n:num) (z:C) (a:C) (b:C)
      (t:num->C) (u:num->C) (w:num->C).
          ring_homomorphism(L,L) f /\
          (!x. x IN ring_carrier L ==> ITER n f x = x) /\
          z IN ring_carrier L /\ a IN ring_carrier L /\ b IN ring_carrier L /\
          (!i. t i IN ring_carrier L) /\ (!i. u i IN ring_carrier L) /\
          (!i. w i IN ring_carrier L) /\
          (!i. t(SUC i) =
               ring_add L (ring_mul L a (f(u i))) (ring_mul L b (f(w i)))) /\
          t n = t 0
          ==> ring_add L
               (ring_mul L a
                 (f(ring_sum L {i | i < n}
                      (\i. ring_mul L (u i) (ITER i f z)))))
               (ring_mul L b
                 (f(ring_sum L {i | i < n}
                      (\i. ring_mul L (w i) (ITER i f z))))) =
              ring_sum L {i | i < n} (\i. ring_mul L (t i) (ITER i f z))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y. y IN ring_carrier L ==> (f:C->C) y IN ring_carrier L`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(L,L) (f:C->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. ITER i (f:C->C) z IN ring_carrier L` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. (f:C->C)((u:num->C) i) IN ring_carrier L /\
          f((w:num->C) i) IN ring_carrier L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. ring_mul L ((f:C->C)(u i)) (ITER (SUC i) f z) IN ring_carrier L /\
          ring_mul L (f(w i)) (ITER (SUC i) f z) IN ring_carrier L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!v:num->C. (!i. v i IN ring_carrier L)
         ==> (f:C->C)(ring_sum L {i | i < n}
                       (\i. ring_mul L (v i) (ITER i f z))) =
             ring_sum L {i | i < n}
               (\i. ring_mul L (f(v i)) (ITER (SUC i) f z))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM
                    (ASSUME `ring_homomorphism(L,L) (f:C->C)`);
                   RING_MUL; FINITE_NUMSEG_LT] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(L,L) (f:C->C)`); ITER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:C ring`;
                   `\i. ring_mul L ((t:num->C) i) (ITER i (f:C->C) z)`;
                   `n:num`] RING_SUM_LT_ROTATE) THEN
    ANTS_TAC THENL [BETA_TAC THEN ASM_SIMP_TAC[RING_MUL; ITER]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN BETA_TAC THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; GSYM RING_MUL_ASSOC; RING_MUL;
                 RING_SUM_ADD; RING_SUM_LMUL; FINITE_NUMSEG_LT]) in
  prove
   (`!(L:C ring) (f:C->C) (n:num) (D:C^2^2).
          field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
          (!x. x IN ring_carrier L ==> ITER n f x = x) /\
          (!i j. i < n /\ j < n /\
                 (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
                 ==> i = j) /\
          ring_matrix L D /\
          sigma_norm_pow (general_linear_group L) (ring_matrix_map f) n D =
          ring_matrix_1 L
          ==> ?M. M IN group_carrier(general_linear_group L) /\
                  ring_matrix_mul L D (ring_matrix_map f M) = M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y. y IN ring_carrier L ==> (f:C->C) y IN ring_carrier L`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(L,L) (f:C->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m:C^2^2. ring_matrix L m
                ==> m$1$1 IN ring_carrier L /\ m$1$2 IN ring_carrier L /\
                    m$2$1 IN ring_carrier L /\ m$2$2 IN ring_carrier L`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN(fun th -> REPEAT CONJ_TAC THEN MATCH_MP_TAC th THEN
                           ARITH_TAC);
      ALL_TAC] THEN
    ABBREV_TAC
     `Ps = \i. sigma_norm_pow (general_linear_group L)
                 (ring_matrix_map (f:C->C)) i (D:C^2^2)` THEN
    SUBGOAL_THEN
     `(Ps:num->C^2^2) 0 = ring_matrix_1 L /\ Ps n = ring_matrix_1 L /\
      (!i. Ps(SUC i) = ring_matrix_mul L D (ring_matrix_map f (Ps i)))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "Ps" THEN BETA_TAC THEN
      ASM_REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. ring_matrix L ((Ps:num->C^2^2) i)` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[RING_MATRIX_1; RING_MATRIX_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(D:C^2^2)$1$1 IN ring_carrier L /\ D$1$2 IN ring_carrier L /\
      D$2$1 IN ring_carrier L /\ D$2$2 IN ring_carrier L`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!i. ((Ps:num->C^2^2) i)$1$1 IN ring_carrier L) /\
      (!i. ((Ps:num->C^2^2) i)$1$2 IN ring_carrier L) /\
      (!i. ((Ps:num->C^2^2) i)$2$1 IN ring_carrier L) /\
      (!i. ((Ps:num->C^2^2) i)$2$2 IN ring_carrier L)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!i. ((Ps:num->C^2^2) (SUC i))$1$1 =
           ring_add L (ring_mul L ((D:C^2^2)$1$1) ((f:C->C)((Ps i)$1$1)))
                      (ring_mul L (D$1$2) (f((Ps i)$2$1)))) /\
      (!i. ((Ps:num->C^2^2) (SUC i))$1$2 =
           ring_add L (ring_mul L ((D:C^2^2)$1$1) ((f:C->C)((Ps i)$1$2)))
                      (ring_mul L (D$1$2) (f((Ps i)$2$2)))) /\
      (!i. ((Ps:num->C^2^2) (SUC i))$2$1 =
           ring_add L (ring_mul L ((D:C^2^2)$2$1) ((f:C->C)((Ps i)$1$1)))
                      (ring_mul L (D$2$2) (f((Ps i)$2$1)))) /\
      (!i. ((Ps:num->C^2^2) (SUC i))$2$2 =
           ring_add L (ring_mul L ((D:C^2^2)$2$1) ((f:C->C)((Ps i)$1$2)))
                      (ring_mul L (D$2$2) (f((Ps i)$2$2))))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`L:C ring`; `D:C^2^2`;
                     `ring_matrix_map (f:C->C) ((Ps:num->C^2^2) i)`]
                    RING_MATRIX_MUL_2) THEN
      (ANTS_TAC THENL
        [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
         EXISTS_TAC `L:C ring` THEN ASM_REWRITE_TAC[];
         DISCH_THEN(fun th -> REWRITE_TAC[th])]) THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?x. x IN ring_carrier L /\
          ~(ring_sum L {i | i < n}
             (\i. ring_mul L (((Ps:num->C^2^2) i)$1$1) (ITER i (f:C->C) x)) =
            ring_0 L)`
    STRIP_ASSUME_TAC THENL
     [REFUTE_THEN(ASSUME_TAC o
        REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
      MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; `ring_1 (L:C ring)`;
                     `ring_0 (L:C ring)`; `\i. ((Ps:num->C^2^2) i)$1$1`;
                     `\i. ((Ps:num->C^2^2) i)$2$1`]
                       RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR) THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[RING_1; RING_0; RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO;
                   RING_SUM; RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH;
                   FIELD_NONTRIVIAL] THEN
      ASM_SMT_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    ABBREV_TAC
     `q11 = ring_sum L {i | i < n}
             (\i. ring_mul L (((Ps:num->C^2^2) i)$1$1) (ITER i (f:C->C) x))`
               THEN
    ABBREV_TAC
     `q21 = ring_sum L {i | i < n}
             (\i. ring_mul L (((Ps:num->C^2^2) i)$2$1) (ITER i (f:C->C) x))`
               THEN
    SUBGOAL_THEN `(q11:C) IN ring_carrier L /\ (q21:C) IN ring_carrier L`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["q11"; "q21"] THEN REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?y. y IN ring_carrier L /\
          ~(ring_add L
             (ring_mul L q11
               (ring_sum L {i | i < n}
                 (\i. ring_mul L (((Ps:num->C^2^2) i)$2$2)
                                 (ITER i (f:C->C) y))))
             (ring_mul L (ring_neg L q21)
               (ring_sum L {i | i < n}
                 (\i. ring_mul L ((Ps i)$1$2) (ITER i f y)))) =
            ring_0 L)`
    STRIP_ASSUME_TAC THENL
     [REFUTE_THEN(ASSUME_TAC o
        REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
      MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; `q11:C`;
                     `ring_neg (L:C ring) q21`; `\i. ((Ps:num->C^2^2) i)$2$2`;
                     `\i. ((Ps:num->C^2^2) i)$1$2`]
                       RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR) THEN
      BETA_TAC THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL_RID; RING_MUL_RZERO; RING_ADD_RZERO;
                   RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `q12 = ring_sum L {i | i < n}
             (\i. ring_mul L (((Ps:num->C^2^2) i)$1$2) (ITER i (f:C->C) y))`
               THEN
    ABBREV_TAC
     `q22 = ring_sum L {i | i < n}
             (\i. ring_mul L (((Ps:num->C^2^2) i)$2$2) (ITER i (f:C->C) y))`
               THEN
    SUBGOAL_THEN `(q12:C) IN ring_carrier L /\ (q22:C) IN ring_carrier L`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["q12"; "q22"] THEN REWRITE_TAC[RING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add L (ring_mul L ((D:C^2^2)$1$1) ((f:C->C) q11))
                 (ring_mul L (D$1$2) (f q21)) = q11 /\
      ring_add L (ring_mul L (D$1$1) (f q12)) (ring_mul L (D$1$2) (f q22)) =
      q12 /\
      ring_add L (ring_mul L (D$2$1) (f q11)) (ring_mul L (D$2$2) (f q21)) =
      q21 /\
      ring_add L (ring_mul L (D$2$1) (f q12)) (ring_mul L (D$2$2) (f q22)) =
      q22`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["q11"; "q12"; "q21"; "q22"] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL
         [`L:C ring`; `f:C->C`; `n:num`; `x:C`; `(D:C^2^2)$1$1`;
          `(D:C^2^2)$1$2`; `\i. ((Ps:num->C^2^2) i)$1$1`;
          `\i. ((Ps:num->C^2^2) i)$1$1`; `\i. ((Ps:num->C^2^2) i)$2$1`]
         LFS_H90_COLUMN));
       MATCH_MP_TAC(BETA_RULE(ISPECL
         [`L:C ring`; `f:C->C`; `n:num`; `y:C`; `(D:C^2^2)$1$1`;
          `(D:C^2^2)$1$2`; `\i. ((Ps:num->C^2^2) i)$1$2`;
          `\i. ((Ps:num->C^2^2) i)$1$2`; `\i. ((Ps:num->C^2^2) i)$2$2`]
         LFS_H90_COLUMN));
       MATCH_MP_TAC(BETA_RULE(ISPECL
         [`L:C ring`; `f:C->C`; `n:num`; `x:C`; `(D:C^2^2)$2$1`;
          `(D:C^2^2)$2$2`; `\i. ((Ps:num->C^2^2) i)$2$1`;
          `\i. ((Ps:num->C^2^2) i)$1$1`; `\i. ((Ps:num->C^2^2) i)$2$1`]
         LFS_H90_COLUMN));
       MATCH_MP_TAC(BETA_RULE(ISPECL
         [`L:C ring`; `f:C->C`; `n:num`; `y:C`; `(D:C^2^2)$2$1`;
          `(D:C^2^2)$2$2`; `\i. ((Ps:num->C^2^2) i)$2$2`;
          `\i. ((Ps:num->C^2^2) i)$1$2`; `\i. ((Ps:num->C^2^2) i)$2$2`]
         LFS_H90_COLUMN))] THEN
      REPEAT CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    EXISTS_TAC `ring_mat2 (q11:C) q12 q21 q22` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL] THEN
      SUBGOAL_THEN
       `ring_sub (L:C ring) (ring_mul L (q11:C) q22) (ring_mul L q12 q21) =
        ring_add L (ring_mul L q11 q22) (ring_mul L (ring_neg L q21) q12)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[ring_sub; RING_MUL_LNEG] THEN
        AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:C->C) q11 IN ring_carrier L /\ f q12 IN ring_carrier L /\
      f q21 IN ring_carrier L /\ f q22 IN ring_carrier L`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!a b c d:C. (ring_mat2 a b c d)$1$1 = a /\ (ring_mat2 a b c d)$1$2 = b /\
                  (ring_mat2 a b c d)$2$1 = c /\ (ring_mat2 a b c d)$2$2 = d`
    ASSUME_TAC THENL
     [SIMP_TAC[ring_mat2; LAMBDA_BETA; DIMINDEX_2; ARITH]; ALL_TAC] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MATRIX_MAT2]);;

let HILBERT_90_SIGMA_NORM_POW_SCALAR =
  let LFS_PRODUCT_LT_SHIFT = prove
   (`!(r:C ring) (u:num->C) (i:num).
          (!k. u k IN ring_carrier r)
          ==> ring_product r {k | k < SUC i} u =
              ring_mul r (u 0) (ring_product r {k | k < i} (\k. u(SUC k)))`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`i:num`,`i:num`) THEN
    INDUCT_TAC THENL
     [ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; FINITE_EMPTY;
                   NOT_IN_EMPTY];
      ONCE_REWRITE_TAC[CONJUNCT2 NUMSEG_CLAUSES_LT] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
                   LT_REFL] THEN
      MATCH_MP_TAC(el 2 (CONJUNCTS(ISPEC `r:C ring` RING_MUL_AC))) THEN
      ASM_REWRITE_TAC[RING_PRODUCT]]) in
  prove
   (`!(L:C ring) (f:C->C) (n:num) (D:C^2^2) (l:C).
          field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
          (!x. x IN ring_carrier L ==> ITER n f x = x) /\
          (!i j. i < n /\ j < n /\
                 (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
                 ==> i = j) /\
          ring_matrix L D /\ l IN ring_carrier L /\ ~(l = ring_0 L) /\
          sigma_norm_pow (general_linear_group L) (ring_matrix_map f) n D =
          ring_matrix_scalar L (ring_product L {i | i < n} (\i. ITER i f l))
          ==> ?M:C^2^2. M IN group_carrier(general_linear_group L) /\
                        ring_matrix_mul L D (ring_matrix_map f M) =
                        ring_matrix_mul L (ring_matrix_scalar L l) M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!y. y IN ring_carrier L ==> (f:C->C) y IN ring_carrier L`
    ASSUME_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(L,L) (f:C->C)`) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k y. y IN ring_carrier L ==> ITER k (f:C->C) y IN ring_carrier L`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit L (l:C)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    ABBREV_TAC `l' = ring_inv L (l:C)` THEN
    SUBGOAL_THEN
     `(l':C) IN ring_carrier L /\ ring_mul L l' l = ring_1 L /\
      ring_mul L l l' = ring_1 L`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "l'" THEN
      ASM_SIMP_TAC[RING_INV; RING_MUL_LINV; RING_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. ring_mul L (ITER k (f:C->C) l') (ITER k f l) = ring_1 L`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
      TRANS_TAC EQ_TRANS
       `(f:C->C) (ring_mul L (ITER k f l') (ITER k f l))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(L,L) (f:C->C)`)) THEN
        ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. ring_matrix L (sigma_norm_pow (general_linear_group L)
                          (ring_matrix_map (f:C->C)) i (D:C^2^2))`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN
      REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1;
                  RING_MATRIX_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. ring_matrix L (ring_matrix_map (f:C->C)
            (sigma_norm_pow (general_linear_group L) (ring_matrix_map f) i
              (D:C^2^2)))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `L:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul L (ring_product L {k | k < n} (\k. ITER k (f:C->C) l'))
                 (ring_product L {i | i < n} (\i. ITER i f l)) = ring_1 L`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_PRODUCT_MUL; FINITE_NUMSEG_LT; RING_PRODUCT_1];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow (general_linear_group L) (ring_matrix_map (f:C->C)) n
        (ring_matrix_mul L (ring_matrix_scalar L l') (D:C^2^2)) =
      ring_matrix_1 L`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!i. sigma_norm_pow (general_linear_group L) (ring_matrix_map (f:C->C))
              i (ring_matrix_mul L (ring_matrix_scalar L l') (D:C^2^2)) =
            ring_matrix_mul L
             (ring_matrix_scalar L
               (ring_product L {k | k < i} (\k. ITER k f l')))
             (sigma_norm_pow (general_linear_group L) (ring_matrix_map f) i D)`
      (fun th -> REWRITE_TAC[th]) THENL
       [INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP] THENL
         [REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES;
                      RING_MATRIX_SCALAR_1] THEN
          SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_1];
          ALL_TAC] THEN
        FIRST_X_ASSUM SUBST1_TAC THEN
        SUBGOAL_THEN
         `ring_product L {k | k < SUC i} (\k. ITER k (f:C->C) l') =
          ring_mul L l' (f (ring_product L {k | k < i} (\k. ITER k f l')))`
        SUBST1_TAC THENL
         [TRANS_TAC EQ_TRANS
           `ring_mul L (ITER 0 (f:C->C) l')
              (ring_product L {k | k < i} (\k. ITER (SUC k) f l'))` THEN
          CONJ_TAC THENL
           [MP_TAC(ISPECL [`L:C ring`; `\k. ITER k (f:C->C) l'`; `i:num`]
              LFS_PRODUCT_LT_SHIFT) THEN
            BETA_TAC THEN ANTS_TAC THENL
             [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
            REWRITE_TAC[ITER] THEN AP_TERM_TAC THEN
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_PRODUCT
                           (ASSUME `ring_homomorphism(L,L) (f:C->C)`);
                         FINITE_NUMSEG_LT; o_DEF]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(f:C->C) (ring_product L {k | k < i} (\k. ITER k f l')) IN
          ring_carrier L`
        ASSUME_TAC THENL [ASM_SIMP_TAC[RING_PRODUCT]; ALL_TAC] THEN
        ASM_SIMP_TAC[ISPECL [`L:C ring`; `L:C ring`; `f:C->C`]
                       RING_MATRIX_MAP_MUL;
                     ISPECL [`L:C ring`; `L:C ring`; `f:C->C`]
                       RING_MATRIX_MAP_SCALAR;
                     RING_MATRIX_SCALAR; RING_PRODUCT;
                     GSYM RING_MATRIX_SCALAR_MUL] THEN
        ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                     RING_MATRIX_MUL] THEN
        AP_TERM_TAC THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_PRODUCT;
                     RING_MATRIX_SCALAR_1]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`;
                   `ring_matrix_mul L (ring_matrix_scalar L l') (D:C^2^2)`]
                  HILBERT_90_SIGMA_NORM_POW) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:C^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `M:C^2^2` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix L (ring_matrix_map (f:C->C) (M:C^2^2))` ASSUME_TAC
      THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `L:C ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(M:C^2^2) IN group_carrier(general_linear_group L)` THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `D:C^2^2 = ring_matrix_mul L (ring_matrix_scalar L l)
                  (ring_matrix_mul L (ring_matrix_scalar L l') D)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                   RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR_1;
                   RING_MATRIX_MUL_LID];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_matrix_mul L (ring_matrix_scalar L l)
        (ring_matrix_mul L
           (ring_matrix_mul L (ring_matrix_scalar L l') (D:C^2^2))
           (ring_matrix_map (f:C->C) (M:C^2^2)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Residue cocycles and the positive-depth count.                            *)
(* ------------------------------------------------------------------------- *)

let LATTICE_RESIDUE_ANISOTROPIC_LIFT =
  let LFS_FIXED_CONJ_ANIS = prove
   (`!(k:A ring) (L:C ring) (e:A->C) (f:C->C) (Y0:A^2^2) (M:C^2^2)
      (Z:C^2^2) (a:C) (v:A^2) (w:C^2).
          field k /\ field L /\
          ring_homomorphism(k,L) e /\ ring_homomorphism(L,L) f /\
          (!x. x IN ring_carrier k ==> f(e x) = e x) /\
          (!y. y IN ring_carrier L /\ f y = y
               ==> ?x. x IN ring_carrier k /\ e x = y) /\
          ring_matrix k Y0 /\
          (!t u. t IN ring_carrier k /\ ring_vector k u /\
                 ring_matrix_vector_mul k Y0 u = (lambda i. ring_mul k t (u$i))
                 ==> u = lambda i. ring_0 k) /\
          M IN group_carrier(general_linear_group L) /\
          Z = ring_matrix_mul L
                (ring_matrix_mul L (ring_matrix_inv L M) (ring_matrix_map e Y0))
                M /\
          ring_matrix_map f Z = Z /\
          a IN ring_carrier L /\ ring_vector k v /\
          (!i. 1 <= i /\ i <= dimindex(:2) ==> w$i = e(v$i)) /\
          ring_matrix_vector_mul L Z w = (lambda i. ring_mul L a (w$i))
          ==> v = lambda i. ring_0 k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier k ==> (e:A->C) x IN ring_carrier L) /\
      (!y. y IN ring_carrier L ==> (f:C->C) y IN ring_carrier L)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(k:A ring,L:C ring) e`;
        UNDISCH_TAC `ring_homomorphism(L:C ring,L) f`] THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier k ==> ((e:A->C) x = ring_0 L <=> x = ring_0 k)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
      ASM_SIMP_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM;
                   FIELD_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_vector] o check
      (fun th -> concl th = `ring_vector (k:A ring) (v:A^2)`)) THEN
    SUBGOAL_THEN `ring_matrix L (M:C^2^2) /\ ring_unit L (ring_matrix_det L M)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(M:C^2^2) IN group_carrier(general_linear_group L)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix L (ring_matrix_map (e:A->C) Y0:C^2^2)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix L (Z:C^2^2) /\
      ring_matrix_mul L (M:C^2^2) Z =
      ring_matrix_mul L (ring_matrix_map (e:A->C) (Y0:A^2^2)) M`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> lhs(concl th) = `Z:C^2^2`))
       THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV; RING_MATRIX_MUL_ASSOC;
                   RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_LID];
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) = `Z:C^2^2`))]
        THEN
    SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
            ==> (f:C->C)((Z:C^2^2)$i$j) = Z$i$j /\ Z$i$j IN ring_carrier L`
    (LABEL_TAC "zf") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`f:C->C`; `Z:C^2^2`; `i:num`; `j:num`]
          RING_MATRIX_MAP_COMPONENT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
        ASM_SMT_TAC[ring_matrix]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:C^2. ring_vector L x /\
              (!j. 1 <= j /\ j <= dimindex(:2) ==> (f:C->C)(x$j) = x$j)
              ==> !i. 1 <= i /\ i <= dimindex(:2)
                      ==> f((ring_matrix_vector_mul L (Z:C^2^2) x)$i) =
                          (ring_matrix_vector_mul L Z x)$i`
    (LABEL_TAC "fx") THENL
     [GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_vector] o check
        (fun th -> concl th = `ring_vector L (x:C^2)`)) THEN
      SUBGOAL_THEN
       `!j. j IN 1..dimindex(:2)
            ==> ring_mul L ((Z:C^2^2)$i$j) ((x:C^2)$j) IN ring_carrier L`
      ASSUME_TAC THENL
       [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
      MP_TAC(ISPECL
       [`\j. ring_mul L ((Z:C^2^2)$i$j) ((x:C^2)$j)`; `1..dimindex(:2)`]
       (MATCH_MP RING_HOMOMORPHISM_SUM
         (ASSUME `ring_homomorphism(L:C ring,L) (f:C->C)`))) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG; o_DEF] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism(L:C ring,L) (f:C->C)`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_vector L (w:C^2) /\
                  (!j. 1 <= j /\ j <= dimindex(:2) ==> (f:C->C)(w$j) = w$j)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ring_vector] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN X_GEN_TAC `i0:num` THEN STRIP_TAC THEN
    REFUTE_THEN ASSUME_TAC THEN
    SUBGOAL_THEN `~((e:A->C)((v:A^2)$i0) = ring_0 L)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:C->C) a = a` ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
      MAP_EVERY EXISTS_TAC [`L:C ring`; `(e:A->C)((v:A^2)$i0)`] THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
      REMOVE_THEN "fx" (MP_TAC o SPEC `w:C^2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `i0:num`) THEN
      ASM_SIMP_TAC[LAMBDA_BETA; MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism(L:C ring,L) (f:C->C)`)];
      ALL_TAC] THEN
    UNDISCH_TAC `!y. y IN ring_carrier L /\ (f:C->C) y = y
                     ==> ?x. x IN ring_carrier k /\ (e:A->C) x = y` THEN
    DISCH_THEN(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_neg k (a0:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix k (ring_matrix_add k (ring_matrix_scalar k (ring_neg k a0))
                       (Y0:A^2^2))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det L
        (ring_matrix_add L (ring_matrix_scalar L (ring_neg L a))
           (ring_matrix_map (e:A->C) Y0):C^2^2) = ring_0 L`
    MP_TAC THENL
     [MP_TAC(ISPECL [`L:C ring`; `ring_matrix_map (e:A->C) Y0:C^2^2`; `a:C`]
        RING_MATRIX_EIGENVALUE_DET) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `ring_matrix_vector_mul L (M:C^2^2) w` THEN
      REWRITE_TAC[RING_VECTOR_MATRIX_VECTOR_MUL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_VECTOR_MUL_NONZERO THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
        DISCH_THEN(MP_TAC o SPEC `i0:num`) THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`L:C ring`; `M:C^2^2`; `a:C`; `w:C^2`]
          RING_MATRIX_VECTOR_MUL_LMUL) THEN
        MP_TAC(ISPECL [`L:C ring`; `M:C^2^2`; `Z:C^2^2`; `w:C^2`]
          RING_MATRIX_VECTOR_MUL_ASSOC) THEN
        MP_TAC(ISPECL [`L:C ring`; `ring_matrix_map (e:A->C) Y0:C^2^2`;
                       `M:C^2^2`; `w:C^2`] RING_MATRIX_VECTOR_MUL_ASSOC) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `e:A->C`; `ring_neg k (a0:A)`;
                   `Y0:A^2^2`] RING_MATRIX_MAP_SCALAR_ADD) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
      (ASSUME `ring_homomorphism(k:A ring,L:C ring) e`)] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `e:A->C`;
      `ring_matrix_add k (ring_matrix_scalar k (ring_neg k a0)) (Y0:A^2^2)`]
      RING_MATRIX_DET_MAP) THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET] THEN
    MP_TAC(ISPECL [`k:A ring`; `Y0:A^2^2`; `a0:A`] RING_MATRIX_EIGENVALUE_DET)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:A^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a0:A`; `w0:A^2`]) THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B)
      (e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool))
      (Yg:B^2^2) (Bm:(D->bool)^2^2) (Z:D^2^2).
          PID R /\ PID R' /\ ring_irreducible R p /\
          ring_irreducible R' (j' p) /\
          ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          ring_homomorphism(quotient_ring R (ideal_generated R {p}),
                            quotient_ring R' (ideal_generated R' {j' p})) e /\
          (!r. r IN ring_carrier R
               ==> e(ring_coset R (ideal_generated R {p}) r) =
                   ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
          ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
                            quotient_ring R' (ideal_generated R' {j' p})) f /\
          (!r. r IN ring_carrier R'
               ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                   ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
          ring_matrix R Yg /\
          (!(t:B->bool) (v:(B->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
              ring_vector (quotient_ring R (ideal_generated R {p})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {p}))) /\
          Bm IN group_carrier(general_linear_group
                   (quotient_ring R' (ideal_generated R' {j' p}))) /\
          ring_matrix R' Z /\
          ring_matrix_map (ring_coset R' (ideal_generated R' {j' p})) Z =
          ring_matrix_mul (quotient_ring R' (ideal_generated R' {j' p}))
            (ring_matrix_mul (quotient_ring R' (ideal_generated R' {j' p}))
              (ring_matrix_inv (quotient_ring R' (ideal_generated R' {j' p}))
                 Bm)
              (ring_matrix_map e
                 (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg)))
            Bm /\
          ring_matrix_map f
            (ring_matrix_map (ring_coset R' (ideal_generated R' {j' p})) Z) =
          ring_matrix_map (ring_coset R' (ideal_generated R' {j' p})) Z
          ==> ~ring_divides R' (j' p) (Z$2$1) /\
              (!t. t IN ring_carrier R
                   ==> ~ring_divides R' (j' p)
                         (ring_sub R'
                           (ring_add R' (ring_mul R' (Z$1$1) (j' t)) (Z$1$2))
                           (ring_mul R' (j' t)
                             (ring_add R' (ring_mul R' (Z$2$1) (j' t))
                               (Z$2$2)))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`] RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`]
      RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_ideal R (ideal_generated R {p:B}) /\
      ring_ideal R' (ideal_generated R' {(j':B->D) p})`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `field(quotient_ring R (ideal_generated R {p:B})) /\
      field(quotient_ring R' (ideal_generated R' {(j':B->D) p}))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_homomorphism(R,quotient_ring R (ideal_generated R {p}))
        (ring_coset R (ideal_generated R {p:B})) /\
      ring_homomorphism(R',quotient_ring R' (ideal_generated R' {j' p}))
        (ring_coset R' (ideal_generated R' {(j':B->D) p}))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x. x IN ring_carrier R ==> (j':B->D) x IN ring_carrier R') /\
      (!x. x IN ring_carrier R' ==> (s':D->D) x IN ring_carrier R') /\
      (!x. x IN ring_carrier R
           ==> ring_coset R (ideal_generated R {p:B}) x IN
               ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
      (!x. x IN ring_carrier R'
           ==> ring_coset R' (ideal_generated R' {(j':B->D) p}) x IN
               ring_carrier(quotient_ring R' (ideal_generated R' {j' p})))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(R:B ring,R':D ring) j'`;
        UNDISCH_TAC `ring_homomorphism(R':D ring,R') s'`;
        UNDISCH_TAC
         `ring_homomorphism(R,quotient_ring R (ideal_generated R {p}))
            (ring_coset R (ideal_generated R {p:B}))`;
        UNDISCH_TAC
         `ring_homomorphism(R',quotient_ring R' (ideal_generated R' {j' p}))
            (ring_coset R' (ideal_generated R' {(j':B->D) p}))`] THEN
      SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y. x IN ring_carrier R' /\ y IN ring_carrier R'
            ==> (ring_coset R' (ideal_generated R' {(j':B->D) p}) x =
                 ring_coset R' (ideal_generated R' {j' p}) y <=>
                 ring_divides R' (j' p) (ring_sub R' x y))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_COSET_IDEAL_GENERATED_SING_EQ THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(quotient_ring R (ideal_generated R {p:B}))
          ==> ?a. a IN ring_carrier R /\
                  y = ring_coset R (ideal_generated R {p}) a`
    (LABEL_TAC "sk") THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier
                 (quotient_ring R' (ideal_generated R' {(j':B->D) p}))
          ==> ?a. a IN ring_carrier R' /\
                  y = ring_coset R' (ideal_generated R' {j' p}) a`
    (LABEL_TAC "sL") THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~ring_unit R' ((j':B->D) p)` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible R' ((j':B->D) p)` THEN
      MESON_TAC[ring_irreducible];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(quotient_ring R (ideal_generated R {p:B}))
          ==> (f:(D->bool)->(D->bool)) ((e:(B->bool)->(D->bool)) x) = e x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN
      USE_THEN "sk" (MP_TAC o SPEC `x:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier
                 (quotient_ring R' (ideal_generated R' {(j':B->D) p})) /\
          (f:(D->bool)->(D->bool)) y = y
          ==> ?x. x IN ring_carrier(quotient_ring R (ideal_generated R {p:B}))
            /\
                  (e:(B->bool)->(D->bool)) x = y`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:D->bool` THEN STRIP_TAC THEN
      USE_THEN "sL" (MP_TAC o SPEC `y:D->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:D` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check
        (fun th -> lhs(concl th) = `y:D->bool`)) THEN
      SUBGOAL_THEN
       `ring_divides R' ((j':B->D) p) (ring_sub R' ((s':D->D) t) t)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(f:(D->bool)->(D->bool))
            (ring_coset R' (ideal_generated R' {(j':B->D) p}) t) =
          ring_coset R' (ideal_generated R' {j' p}) t` THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `!t. t IN ring_carrier R' /\
            ring_divides R' ((j':B->D) p) (ring_sub R' ((s':D->D) t) t)
            ==> ?t0. t0 IN ring_carrier R /\
                     ring_divides R' (j' p) (ring_sub R' t (j' t0))` THEN
      DISCH_THEN(MP_TAC o SPEC `t:D`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_coset R (ideal_generated R {p:B}) t0` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (quotient_ring R (ideal_generated R {p:B}))
        (ring_matrix_map (ring_coset R (ideal_generated R {p})) (Yg:B^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!(a:D->bool) (v:(B->bool)^2) (w:(D->bool)^2).
        a IN ring_carrier
               (quotient_ring R' (ideal_generated R' {(j':B->D) p})) /\
        ring_vector (quotient_ring R (ideal_generated R {p:B})) v /\
        (!i. 1 <= i /\ i <= dimindex(:2)
             ==> w$i = (e:(B->bool)->(D->bool))(v$i)) /\
        ring_matrix_vector_mul (quotient_ring R' (ideal_generated R' {j' p}))
          (ring_matrix_map (ring_coset R' (ideal_generated R' {j' p}))
             (Z:D^2^2)) w =
        (lambda i. ring_mul (quotient_ring R' (ideal_generated R' {j' p})) a
                     (w$i))
        ==> v = lambda i. ring_0 (quotient_ring R (ideal_generated R {p}))`
    (LABEL_TAC "za") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC(INST_TYPE [`:D->bool`,`:C`] LFS_FIXED_CONJ_ANIS) THEN
      MAP_EVERY EXISTS_TAC
       [`quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
        `e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`;
        `ring_matrix_map (ring_coset R (ideal_generated R {p:B})) (Yg:B^2^2)`;
        `Bm:(D->bool)^2^2`;
        `ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D) p}))
           (Z:D^2^2)`;
        `a:D->bool`; `w:(D->bool)^2`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) =
     `ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D) p}))
        (Z:D^2^2)`)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) =
     `ring_matrix_map (f:(D->bool)->(D->bool))
        (ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D) p}))
           (Z:D^2^2))`)) THEN
    SUBGOAL_THEN
     `!r. r IN ring_carrier R /\
          ring_coset R (ideal_generated R {p:B}) r =
          ring_0(quotient_ring R (ideal_generated R {p}))
          ==> ring_divides R' ((j':B->D) p) (j' r)`
    (LABEL_TAC "z0") THENL
     [X_GEN_TAC `r:B` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o AP_TERM `e:(B->bool)->(D->bool)` o check
       (fun th -> lhs(concl th) = `ring_coset R (ideal_generated R {p:B}) r`))
      THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism(quotient_ring R (ideal_generated R {p}),
          quotient_ring R' (ideal_generated R' {(j':B->D) p}))
          (e:(B->bool)->(D->bool))`)] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism(R',quotient_ring R' (ideal_generated R' {j' p}))
          (ring_coset R' (ideal_generated R' {(j':B->D) p}))`)) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[RING_0; RING_SUB_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!r1 r2 lam.
        r1 IN ring_carrier R /\ r2 IN ring_carrier R /\
        lam IN ring_carrier R' /\
        ring_divides R' ((j':B->D) p)
         (ring_sub R'
           (ring_add R' (ring_mul R' ((Z:D^2^2)$1$1) (j' r1))
                        (ring_mul R' (Z$1$2) (j' r2)))
           (ring_mul R' (j' r1) lam)) /\
        ring_divides R' (j' p)
         (ring_sub R'
           (ring_add R' (ring_mul R' (Z$2$1) (j' r1))
                        (ring_mul R' (Z$2$2) (j' r2)))
           (ring_mul R' (j' r2) lam))
        ==> ring_divides R' (j' p) (j' r1) /\ ring_divides R' (j' p) (j' r2)`
    (LABEL_TAC "ev") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`; `Z:D^2^2`; `(j':B->D) r1`;
                     `(j':B->D) r2`; `lam:D`] UOC_RESIDUE_EIGEN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
      USE_THEN "za" (MP_TAC o SPECL
       [`ring_coset R' (ideal_generated R' {(j':B->D) p}) lam`;
        `(lambda i. if i = 1 then ring_coset R (ideal_generated R {p:B}) r1
                    else ring_coset R (ideal_generated R {p}) r2):(B->bool)^2`;
        `(lambda i. if i = 1
                    then ring_coset R' (ideal_generated R' {(j':B->D) p})
                           (j' r1)
                    else ring_coset R' (ideal_generated R' {j' p}) (j' r2))
         :(D->bool)^2`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          ASM_SIMP_TAC[RING_VECTOR_2_LAMBDA_COND];
          X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA] THEN
          COND_CASES_TAC THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0];
          FIRST_ASSUM ACCEPT_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[RING_VECTOR_2_EQ; LAMBDA_2_COMPONENTS; ARITH] THEN
      STRIP_TAC THEN CONJ_TAC THEN
      USE_THEN "z0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]
      o
      check (fun th -> concl th = `ring_matrix R' (Z:D^2^2)`)) THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "ev" (MP_TAC o SPECL
       [`ring_1 R:B`; `ring_0 R:B`; `(Z:D^2^2)$1$1`]) THEN
      ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LID; RING_MUL_RZERO;
                   RING_MUL_LZERO; RING_ADD_RZERO; RING_SUB_RZERO;
                     RING_SUB_REFL;
                   RING_DIVIDES_0; RING_DIVIDES_ONE;
                   MATCH_MP RING_HOMOMORPHISM_0
                     (ASSUME `ring_homomorphism(R:B ring,R':D ring) j'`);
                   MATCH_MP RING_HOMOMORPHISM_1
                     (ASSUME `ring_homomorphism(R:B ring,R':D ring) j'`)];
      X_GEN_TAC `t:B` THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `(j':B->D) t IN ring_carrier R'` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "ev" (MP_TAC o SPECL
       [`t:B`; `ring_1 R:B`;
        `ring_add R' (ring_mul R' ((Z:D^2^2)$2$1) ((j':B->D) t)) (Z$2$2)`]) THEN
      ASM_SIMP_TAC[RING_1; RING_ADD; RING_MUL; RING_MUL_RID; RING_MUL_LID;
                   RING_SUB_REFL; RING_DIVIDES_0; RING_DIVIDES_ONE;
                   MATCH_MP RING_HOMOMORPHISM_1
                     (ASSUME `ring_homomorphism(R:B ring,R':D ring) j'`)]]);;

let RING_HOMOMORPHISM_ITER_SUM_STEP = prove
 (`!(L:C ring) (f:C->C) (v:C) (m:num).
        ring_homomorphism(L,L) f /\ v IN ring_carrier L
        ==> f(ring_sum L {k | k < m} (\k. ITER k f v)) =
            ring_sub L (ring_sum L {k | k < SUC m} (\k. ITER k f v)) v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b w:C. a IN ring_carrier L /\ b IN ring_carrier L /\
              w IN ring_carrier L
              ==> ring_add L a (ring_sub L b w) =
                  ring_sub L (ring_add L a b) w`
  (LABEL_TAC "asub") THENL
   [REPEAT STRIP_TAC THEN RING_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier L ==> (f:C->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(L,L) (f:C->C)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. x IN ring_carrier L ==> ITER k (f:C->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; FINITE_EMPTY;
                 NOT_IN_EMPTY; ITER; RING_ADD_RZERO; RING_SUB_REFL;
                 MATCH_MP RING_HOMOMORPHISM_0
                   (ASSUME `ring_homomorphism(L,L) (f:C->C)`)];
    ONCE_REWRITE_TAC[CONJUNCT2 NUMSEG_CLAUSES_LT] THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
                 ITER; RING_SUM;
                 MATCH_MP RING_HOMOMORPHISM_ADD
                   (ASSUME `ring_homomorphism(L,L) (f:C->C)`)] THEN
    USE_THEN "asub" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUM]]);;

let SIGMA_NORM_POW_PENCIL_COMMUTE =
  let LFS_MATRIX_ADD_SCALAR_LCANCEL = prove
   (`!(r:A ring) (c:A) (a:A^N^N) (x:A^N^N) (y:A^N^N).
          integral_domain r /\ c IN ring_carrier r /\ ~(c = ring_0 r) /\
          ring_matrix r a /\ ring_matrix r x /\ ring_matrix r y /\
          ring_matrix_add r a (ring_matrix_mul r (ring_matrix_scalar r c) x) =
          ring_matrix_add r a (ring_matrix_mul r (ring_matrix_scalar r c) y)
          ==> x = y`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:A^N^N)$i$k IN ring_carrier r /\ (x:A^N^N)$i$k IN ring_carrier r /\
      (y:A^N^N)$i$k IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\m:A^N^N. m$i$k`) THEN
    ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_SCALAR;
                 LAMBDA_BETA; RING_ADD_LCANCEL; RING_MUL] THEN
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `c:A`] THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(R:D ring) (s:D->D) (n:num) (d0:D^N^N) (nu:D) (c:D) (W:D^N^N).
          integral_domain R /\ ring_homomorphism(R,R) s /\
          (!x. x IN ring_carrier R ==> ITER n s x = x) /\
          d0 IN group_carrier(general_linear_group R) /\
          nu IN ring_carrier R /\ c IN ring_carrier R /\ ~(c = ring_0 R) /\
          ring_matrix R W /\
          ring_matrix_map s
            (sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n d0) =
          sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n d0 /\
          sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n d0 =
          ring_matrix_add R (ring_matrix_scalar R nu)
            (ring_matrix_mul R (ring_matrix_scalar R c) W)
          ==> ring_matrix_mul R d0 W = ring_matrix_mul R W d0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix R (d0:D^N^N)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ITER n (ring_matrix_map (s:D->D)) (d0:D^N^N) = d0`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `!k. ITER k (ring_matrix_map (s:D->D)) (d0:D^N^N) =
            ring_matrix_map (ITER k s) d0`
      (fun th -> REWRITE_TAC[th]) THENL
       [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
        REWRITE_TAC[ring_matrix_map; ITER] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA];
        ALL_TAC] THEN
      REWRITE_TAC[ring_matrix_map] THEN SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
      UNDISCH_TAC `ring_matrix R (d0:D^N^N)` THEN
      UNDISCH_TAC `!x. x IN ring_carrier R ==> ITER n (s:D->D) x = x` THEN
      REWRITE_TAC[ring_matrix] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`general_linear_group R:(D^N^N)group`;
                   `ring_matrix_map (s:D->D):D^N^N->D^N^N`;
                   `n:num`; `d0:D^N^N`] SIGMA_NORM_POW_COMMUTE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL] THEN
    MP_TAC(ISPECL [`R:D ring`; `nu:D`; `d0:D^N^N`]
      RING_MATRIX_SCALAR_CENTRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix_mul R (d0:D^N^N)
        (ring_matrix_mul R (ring_matrix_scalar R c) W) =
      ring_matrix_mul R (ring_matrix_scalar R (c:D))
        (ring_matrix_mul R d0 (W:D^N^N))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul R (ring_matrix_mul R (ring_matrix_scalar R c) W)
        (d0:D^N^N) =
      ring_matrix_mul R (ring_matrix_scalar R (c:D))
        (ring_matrix_mul R (W:D^N^N) d0)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC LFS_MATRIX_ADD_SCALAR_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`R:D ring`; `c:D`;
      `ring_matrix_mul R (ring_matrix_scalar R nu) (d0:D^N^N)`] THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL]);;

let PID_IRREDUCIBLE_RESIDUE_FIELD = prove
 (`!(R:D ring) (q:D).
        PID R /\ ring_irreducible R q /\
        (!x. x IN ring_carrier R /\
             ~(ring_coset R (ideal_generated R {q}) x =
               ring_0 (quotient_ring R (ideal_generated R {q})))
             ==> ring_unit R x)
        ==> integral_domain R /\ q IN ring_carrier R /\ ~(q = ring_0 R) /\
            field(quotient_ring R (ideal_generated R {q})) /\
            ring_homomorphism(R,quotient_ring R (ideal_generated R {q}))
              (ring_coset R (ideal_generated R {q})) /\
            ring_coset R (ideal_generated R {q}) q =
            ring_0 (quotient_ring R (ideal_generated R {q})) /\
            (!x. x IN ring_carrier R /\
                 ring_coset R (ideal_generated R {q}) x =
                 ring_0 (quotient_ring R (ideal_generated R {q}))
                 ==> ring_divides R q x) /\
            (!y. y IN ring_carrier(quotient_ring R (ideal_generated R {q}))
                 ==> ?x. x IN ring_carrier R /\
                         ring_coset R (ideal_generated R {q}) x = y) /\
            IMAGE (ring_coset R (ideal_generated R {q})) (ring_carrier R) =
            ring_carrier(quotient_ring R (ideal_generated R {q})) /\
            (!x. x IN ring_carrier R /\
                 ring_unit (quotient_ring R (ideal_generated R {q}))
                   (ring_coset R (ideal_generated R {q}) x)
                 ==> ring_unit R x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hu"))) THEN
  MP_TAC(ISPECL [`R:D ring`; `q:D`] RING_IRREDUCIBLE_EQ_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal R (ideal_generated R {q:D})` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring R (ideal_generated R {q:D}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,quotient_ring R (ideal_generated R {q}))
      (ring_coset R (ideal_generated R {q:D}))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier R
        ==> (ring_coset R (ideal_generated R {q:D}) x =
             ring_0 (quotient_ring R (ideal_generated R {q})) <=>
             ring_divides R q x)`
  (LABEL_TAC "z0") THENL
   [X_GEN_TAC `x:D` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING; RING_COSET_IDEAL_GENERATED_SING_EQ; RING_0;
                 RING_SUB_RZERO];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    USE_THEN "z0" (fun th -> REWRITE_TAC[MP (SPEC `q:D` th)
      (ASSUME `(q:D) IN ring_carrier R`)]) THEN
    ASM_REWRITE_TAC[RING_DIVIDES_REFL];
    X_GEN_TAC `x:D` THEN STRIP_TAC THEN
    USE_THEN "z0" (fun th -> MP_TAC(MP (SPEC `x:D` th)
      (ASSUME `(x:D) IN ring_carrier R`))) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SIMPLE_IMAGE; ETA_AX];
    X_GEN_TAC `x:D` THEN STRIP_TAC THEN USE_THEN "hu" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_unit (quotient_ring R (ideal_generated R {q}))
        (ring_coset R (ideal_generated R {q:D}) x)` THEN
    ASM_SIMP_TAC[FIELD_UNIT]]);;

let LFS_TRACE_ONE = prove
 (`!(L:C ring) (f:C->C) (n:num).
        field L /\ ring_homomorphism(L,L) f /\ 0 < n /\
        (!x. x IN ring_carrier L ==> ITER n f x = x) /\
        (!i j. i < n /\ j < n /\
               (!x. x IN ring_carrier L ==> ITER i f x = ITER j f x)
               ==> i = j)
        ==> ?t. t IN ring_carrier L /\
                ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ring_homomorphism(L,L) (ITER i (f:C->C))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN `ITER 0 (f:C->C) = I` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM];
        REWRITE_TAC[RING_HOMOMORPHISM_I]];
      SUBGOAL_THEN `ITER (SUC i) (f:C->C) = f o ITER i f` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM];
        MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `L:C ring` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN ring_carrier L ==> ITER i (f:C->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(SPEC `i:num`
     (ASSUME `!i. ring_homomorphism(L,L) (ITER i (f:C->C))`)) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?x:C. x IN ring_carrier L /\
          ~(ring_sum L {i | i < n} (\i. ITER i (f:C->C) x) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`L:C ring`; `f:C->C`; `n:num`; `ring_1 L:C`; `ring_0 L:C`;
      `\i:num. ring_1 L:C`; `\i:num. ring_1 L:C`]
        RING_HOMOMORPHISM_ITER_INDEPENDENT_PAIR)) THEN
    ASM_REWRITE_TAC[RING_1; RING_0] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_SUM;
                 RING_0; RING_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:C->C) (ring_sum L {i | i < n} (\i. ITER i f x)) =
    ring_sum L {i | i < n} (\i. ITER i f x)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum L {i | i < n} (\i. ITER (SUC i) (f:C->C) x)` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\i:num. ITER i (f:C->C) x`; `{i:num | i < n}`]
        (MATCH_MP RING_HOMOMORPHISM_SUM
          (ASSUME `ring_homomorphism(L,L) (f:C->C)`))) THEN
      ANTS_TAC THENL
       [SIMP_TAC[FINITE_NUMSEG_LT] THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF; ITER]];
      MATCH_MP_TAC(BETA_RULE(ISPECL
       [`L:C ring`; `\i:num. ITER i (f:C->C) x`; `n:num`]
       RING_SUM_LT_ROTATE)) THEN
      ASM_SIMP_TAC[ITER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier L /\ (f:C->C) c = c
        ==> !i y. y IN ring_carrier L
                  ==> ITER i f (ring_mul L c y) = ring_mul L c (ITER i f y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ITER] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(L,L) (f:C->C)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum L {i | i < n} (\i. ITER i (f:C->C) x) IN ring_carrier L`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:C->C) (ring_inv L (ring_sum L {i | i < n} (\i. ITER i f x))) =
    ring_inv L (ring_sum L {i | i < n} (\i. ITER i f x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:C ring`; `L:C ring`; `f:C->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul L (ring_inv L (ring_sum L {i | i < n} (\i. ITER i (f:C->C) x)))
      x` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_SUM_LMUL; FINITE_NUMSEG_LT;
               FIELD_MUL_LINV]);;

let LFS_COCYCLE_SOLVE =
  let LFS_COCYCLE_STEP =
    let LFS_COCYCLE_SEQ = prove
     (`!(L:C ring) (f:C->C) (a:num->C) (s:num->C) (c:num->C) (u:num->C)
       (v:C).
            ring_homomorphism(L,L) f /\ v IN ring_carrier L /\
            (!r. a r IN ring_carrier L /\ s r IN ring_carrier L /\
                 c r IN ring_carrier L /\ u r IN ring_carrier L) /\
            c 0 = ring_0 L /\ u 0 = ring_0 L /\ s 0 = ring_0 L /\
            (!r. c(SUC r) = ring_add L (ring_mul L (a r) (s r)) (c r))
              /\
            (!r. u(SUC r) = ring_add L (a(SUC r)) (u r)) /\
            (!r. f(s r) = ring_sub L (s(SUC r)) v) /\
            (!r. f(a r) = a(SUC r))
            ==> !m. ring_sub L (c m) (f(c m)) =
                    ring_sub L (ring_mul L (u m) v) (ring_mul L (a m) (s
                      m))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x. x IN ring_carrier L ==> (f:C->C) x IN
        ring_carrier L`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(L,L) (f:C->C)` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          SIMP_TAC[];
        ALL_TAC] THEN
      INDUCT_TAC THENL
       [ASM_SIMP_TAC[RING_0; RING_SUB_REFL; RING_MUL_LZERO;
         RING_MUL_RZERO;
                     MATCH_MP RING_HOMOMORPHISM_0
                       (ASSUME `ring_homomorphism(L,L) (f:C->C)`)];
        SUBGOAL_THEN `(f:C->C) (c(m:num)) IN ring_carrier L` ASSUME_TAC
          THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL;
                     MATCH_MP RING_HOMOMORPHISM_ADD
                       (ASSUME `ring_homomorphism(L,L) (f:C->C)`);
                     MATCH_MP RING_HOMOMORPHISM_MUL
                       (ASSUME `ring_homomorphism(L,L) (f:C->C)`)] THEN
        RING_TAC]) in
    prove
     (`!(L:C ring) (f:C->C) (t:C) (v:C) (m:num).
            ring_homomorphism(L,L) f /\ t IN ring_carrier L /\
            v IN ring_carrier L
            ==> ring_sub L
                 (ring_sum L {r | r < m}
                   (\r. ring_mul L (ITER r f t)
                          (ring_sum L {k | k < r} (\k. ITER k f v))))
                 (f (ring_sum L {r | r < m}
                      (\r. ring_mul L (ITER r f t)
                             (ring_sum L {k | k < r} (\k. ITER k f
                               v))))) =
                ring_sub L
                 (ring_mul L (ring_sum L {r | r < m} (\r. ITER (SUC r) f
                   t)) v)
                 (ring_mul L (ITER m f t)
                   (ring_sum L {k | k < m} (\k. ITER k f v)))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x. x IN ring_carrier L ==> (f:C->C) x IN
        ring_carrier L`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(L,L) (f:C->C)` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!k x. x IN ring_carrier L ==> ITER k (f:C->C) x IN ring_carrier
         L`
      ASSUME_TAC THENL
       [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!r. ITER r (f:C->C) t IN ring_carrier L /\ ITER r f v IN
         ring_carrier L`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!(w:num->C) n. w n IN ring_carrier L
              ==> ring_sum L {i | i < SUC n} w =
                  ring_add L (w n) (ring_sum L {i | i < n} w)`
      (LABEL_TAC "sucs") THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[CONJUNCT2 NUMSEG_CLAUSES_LT]
         THEN
        ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
          LT_REFL];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`L:C ring`; `f:C->C`; `\r. ITER r (f:C->C) t`;
        `\r. ring_sum L {k | k < r} (\k. ITER k (f:C->C) v)`;
        `\m. ring_sum L {r | r < m}
              (\r. ring_mul L (ITER r (f:C->C) t)
                     (ring_sum L {k | k < r} (\k. ITER k f v)))`;
        `\m. ring_sum L {r | r < m} (\r. ITER (SUC r) (f:C->C) t)`;
          `v:C`]
       LFS_COCYCLE_SEQ) THEN
      BETA_TAC THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_SUM];
          REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES];
          REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES];
          REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES];
          GEN_TAC THEN USE_THEN "sucs" (fun th -> ASM_SIMP_TAC[th;
            RING_MUL;
                                                             RING_SUM]);
          GEN_TAC THEN USE_THEN "sucs" (fun th -> ASM_SIMP_TAC[th]);
          GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_ITER_SUM_STEP THEN
            ASM_REWRITE_TAC[];
          REWRITE_TAC[ITER]];
        DISCH_THEN(ACCEPT_TAC o SPEC `m:num`)]) in
  let LFS_COCYCLE_SOLVE_ID = prove
   (`!(L:C ring) c fc y l w t d il u e t1.
          c IN ring_carrier L /\ fc IN ring_carrier L /\ y IN
            ring_carrier L /\
          l IN ring_carrier L /\ w IN ring_carrier L /\ t IN
            ring_carrier L /\
          d IN ring_carrier L /\ il IN ring_carrier L /\ u IN
            ring_carrier L /\
          e IN ring_carrier L /\ t1 IN ring_carrier L /\
          ring_mul L l il = ring_1 L /\ u = ring_1 L /\ t1 = t /\
          e = ring_mul L w d /\
          ring_sub L c fc =
          ring_sub L (ring_mul L u (ring_mul L il y)) (ring_mul L t1 e)
          ==> ring_add L
               (ring_sub L y (ring_mul L (ring_mul L l (ring_mul L w t))
                 d))
               (ring_mul L l (ring_sub L fc c)) = ring_0 L`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  prove
   (`!(L:C ring) (f:C->C) (n:num) (t:C) (l:C) (w:C) (d:C) (y:C).
          field L /\ ring_homomorphism(L,L) f /\
          (!x. x IN ring_carrier L ==> ITER n f x = x) /\
          t IN ring_carrier L /\
          ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
          l IN ring_carrier L /\ ~(l = ring_0 L) /\ w IN ring_carrier L
            /\
          d IN ring_carrier L /\ y IN ring_carrier L /\
          ring_sum L {k | k < n} (\k. ITER k f (ring_mul L (ring_inv L
            l) y)) =
          ring_mul L w d
          ==> ?c. c IN ring_carrier L /\
                  ring_add L
                   (ring_sub L y (ring_mul L (ring_mul L l (ring_mul L w
                     t)) d))
                   (ring_mul L l (ring_sub L (f c) c)) = ring_0 L`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN ring_carrier L ==> (f:C->C) x IN ring_carrier
      L`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(L,L) (f:C->C)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k x. x IN ring_carrier L ==> ITER k (f:C->C) x IN ring_carrier L`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul L (ring_inv L l) (y:C) IN ring_carrier L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum L {r | r < n} (\r. ITER (SUC r) (f:C->C) t) = ring_1 L`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_sum L {i | i < n} (\i. ITER i (f:C->C)
       t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(BETA_RULE(ISPECL
         [`L:C ring`; `\i:num. ITER i (f:C->C) t`; `n:num`]
         RING_SUM_LT_ROTATE)) THEN
        ASM_SIMP_TAC[ITER];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `t:C`;
                   `ring_mul L (ring_inv L l) (y:C)`; `n:num`]
           LFS_COCYCLE_STEP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    EXISTS_TAC
     `ring_sum L {r | r < n}
       (\r. ring_mul L (ITER r (f:C->C) t)
              (ring_sum L {k | k < r}
                (\k. ITER k f (ring_mul L (ring_inv L l) y))))` THEN
    REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC LFS_COCYCLE_SOLVE_ID THEN
    MAP_EVERY EXISTS_TAC
     [`ring_inv L (l:C)`;
      `ring_sum L {r | r < n} (\r. ITER (SUC r) (f:C->C) t)`;
      `ring_sum L {k | k < n}
        (\k. ITER k (f:C->C) (ring_mul L (ring_inv L l) y))`;
      `ITER n (f:C->C) t`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[RING_SUM; RING_INV; FIELD_MUL_RINV]);;

let LFS_FOM_SEQ = prove
 (`!(L:C ring) (f:C->C) (l:C) (il:C) (y:C) (p:num->C) (q:num->C)
    (s:num->C).
        ring_homomorphism(L,L) f /\ l IN ring_carrier L /\
        il IN ring_carrier L /\ y IN ring_carrier L /\
        ring_mul L l il = ring_1 L /\
        (!r. p r IN ring_carrier L /\ q r IN ring_carrier L /\
             s r IN ring_carrier L) /\
        q 0 = ring_0 L /\ s 0 = ring_0 L /\
        (!r. p(SUC r) = ring_mul L l (f(p r))) /\
        (!r. q(SUC r) =
             ring_add L (ring_mul L l (f(q r))) (ring_mul L (f(p r))
               y)) /\
        (!r. f(s r) = ring_sub L (s(SUC r)) (ring_mul L il y))
        ==> !r. q r = ring_mul L (p r) (s r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN ring_carrier L ==> (f:C->C) x IN ring_carrier
    L`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(L,L) (f:C->C)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO];
    SUBGOAL_THEN `(f:C->C) (p(r:num)) IN ring_carrier L` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL;
                 MATCH_MP RING_HOMOMORPHISM_MUL
                   (ASSUME `ring_homomorphism(L,L) (f:C->C)`)] THEN
    RING_TAC]);;

let LFS_SPN_NONZERO = prove
 (`!(L:C ring) (f:C->C) (l:C) (p:num->C).
        field L /\ ring_homomorphism(L,L) f /\ l IN ring_carrier L /\
        ~(l = ring_0 L) /\ p 0 = ring_1 L /\ (!r. p r IN ring_carrier
          L) /\
        (!r. p(SUC r) = ring_mul L l (f(p r)))
        ==> !r. ~(p r = ring_0 L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(L,L) (f:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier L ==> ((f:C->C) x = ring_0 L <=> x = ring_0
     L)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier L ==> (f:C->C) x IN ring_carrier
    L`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(L,L) (f:C->C)` THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0;
      FIELD_IMP_INTEGRAL_DOMAIN]]);;

let LFS_CENTRAL_RESIDUE_SOLVE =
  let LFS_NORM_EXPAND =
    let ne_tA = `ring_matrix_add R (ring_matrix_scalar R l)
                  (ring_matrix_mul R (ring_matrix_scalar R P) (W:A^2^2))`
                    in
    let ne_tH = `ring_homomorphism(R:A ring,R) s` in
    let ne_tRM = `ring_matrix (R:A ring):A^2^2->bool` in
    let ne_tMS = `ring_matrix_map (s:A->A):A^2^2->A^2^2` in
    let ne_tN = mk_comb(`sigma_norm_pow (general_linear_group
      R:(A^2^2)group)
                          (ring_matrix_map (s:A->A)) r`, ne_tA) in
    prove
     (`!(R:A ring) (s:A->A) (l:A) (P:A) (W:A^2^2) (p:num->A)
       (M:num->A^2^2).
            ring_homomorphism(R,R) s /\ l IN ring_carrier R /\
            P IN ring_carrier R /\ s P = P /\ ring_matrix R W /\
            p 0 = ring_1 R /\ (!r. p(SUC r) = ring_mul R l (s(p r))) /\
            M 0 = (lambda i j. ring_0 R) /\
            (!r. M(SUC r) =
                 lambda i j. ring_add R (ring_mul R l (s((M r)$i$j)))
                                        (ring_mul R (s(p r)) (W$i$j)))
            ==> !r. p r IN ring_carrier R /\ ring_matrix R (M r) /\
                    ?E:A^2^2.
                      ring_matrix R E /\
                      sigma_norm_pow (general_linear_group R)
                        (ring_matrix_map s) r
                        (ring_matrix_add R (ring_matrix_scalar R l)
                          (ring_matrix_mul R (ring_matrix_scalar R P) W))
                            =
                      lambda i j. ring_add R (if i = j then p r else
                        ring_0 R)
                                    (ring_mul R P
                                      (ring_add R ((M r)$i$j)
                                         (ring_mul R P (E$i$j))))`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `!x. x IN ring_carrier R ==> (s:A->A) x IN ring_carrier
        R`
      ASSUME_TAC THENL
       [UNDISCH_TAC ne_tH THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME ne_tH)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME ne_tH)) THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME ne_tH)) THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       `!c x y. c IN ring_carrier R /\ x IN ring_carrier R /\
                y IN ring_carrier R
                ==> (s:A->A)(ring_add R c (ring_mul R P
                       (ring_add R x (ring_mul R P y)))) =
                    ring_add R (s c) (ring_mul R P
                       (ring_add R (s x) (ring_mul R P (s y))))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_mul (R:A ring) P (y:A) IN ring_carrier R /\
          ring_add R (x:A) (ring_mul R P y) IN ring_carrier R /\
          ring_mul R P (ring_add R x (ring_mul R P y)) IN ring_carrier R`
        STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> (W:A^2^2)$i$j IN ring_carrier R`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_matrix R (W:A^2^2)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN (mk_comb(ne_tRM, ne_tA)) ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR;
         RING_MATRIX_MUL];
        ALL_TAC] THEN
      SUBGOAL_THEN (mk_forall(`r:num`, mk_comb(ne_tRM, ne_tN)))
      ASSUME_TAC THENL
       [INDUCT_TAC THEN
        REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1;
                    RING_MATRIX_MUL];
        ALL_TAC] THEN
      INDUCT_TAC THENL
       [ASM_REWRITE_TAC[RING_1; sigma_norm_pow; GENERAL_LINEAR_GROUP] THEN
        CONJ_TAC THENL [SIMP_TAC[ring_matrix; LAMBDA_BETA; RING_0];
          ALL_TAC] THEN
        EXISTS_TAC `(lambda i j. ring_0 R):A^2^2` THEN
        CONJ_TAC THENL [SIMP_TAC[ring_matrix; LAMBDA_BETA; RING_0];
          ALL_TAC] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1] THEN
        REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
                     RING_0; RING_1];
        ALL_TAC] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `E:A^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "ih"))))) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        lhs(concl th) = `(M:num->A^2^2) 0`)) THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
        lhs(concl th) = `(p:num->A) 0`)) THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> ((M:num->A^2^2) r)$i$j IN ring_carrier R`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_matrix R ((M:num->A^2^2) r)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
              ==> (E:A^2^2)$i$j IN ring_carrier R`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_matrix R (E:A^2^2)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(W:A^2^2)$1$1 IN ring_carrier R /\ W$1$2 IN ring_carrier R /\
        W$2$1 IN ring_carrier R /\ W$2$2 IN ring_carrier R /\
        (s:A->A)((p:num->A) r) IN ring_carrier R /\
        s(((M:num->A^2^2) r)$1$1) IN ring_carrier R /\
        s((M r)$1$2) IN ring_carrier R /\ s((M r)$2$1) IN ring_carrier R
          /\
        s((M r)$2$2) IN ring_carrier R /\
        s((E:A^2^2)$1$1) IN ring_carrier R /\ s(E$1$2) IN ring_carrier R
          /\
        s(E$2$1) IN ring_carrier R /\ s(E$2$2) IN ring_carrier R`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN
         ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
        MATCH_MP_TAC RING_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL
          THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC
       `(lambda i j. ring_add R (ring_mul R l ((s:A->A)((E:A^2^2)$i$j)))
          (ring_add R
            (ring_mul R ((W:A^2^2)$i$1)
              (ring_add R (s(((M:num->A^2^2) r)$1$j)) (ring_mul R P
                (s(E$1$j)))))
            (ring_mul R (W$i$2)
              (ring_add R (s((M r)$2$j)) (ring_mul R P
                (s(E$2$j))))))):A^2^2` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
        SUBGOAL_THEN
         `(W:A^2^2)$i$1 IN ring_carrier R /\ W$i$2 IN ring_carrier R /\
          (s:A->A)((E:A^2^2)$i$j) IN ring_carrier R /\
          s(((M:num->A^2^2) r)$1$j) IN ring_carrier R /\
          s((M r)$2$j) IN ring_carrier R /\
          s(E$1$j) IN ring_carrier R /\ s(E$2$j) IN ring_carrier R`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
        RING_CARRIER_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN (mk_comb(ne_tRM,
                     mk_comb(ne_tMS, ne_tN)))
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       (mk_eq(ne_tA, `(lambda i j. ring_add R (if i = j then l else ring_0
         R)
                      (ring_mul R P ((W:A^2^2)$i$j))):A^2^2`))
      (LABEL_TAC "al") THENL
       [ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
        SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_add;
          ring_matrix_scalar];
        ALL_TAC] THEN
      REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
      MP_TAC(ISPECL [`R:A ring`; ne_tA; mk_comb(ne_tMS, ne_tN)]
                    RING_MATRIX_MUL_2) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      REMOVE_THEN "ih" (fun th -> REWRITE_TAC[th]) THEN
      REMOVE_THEN "al" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
      ASM_SIMP_TAC[RING_0; ARITH] THEN
      REPEAT CONJ_TAC THEN RING_TAC THEN ASM_SIMP_TAC[RING_0; RING_1]) in
  let LFS_CENTRAL_RESIDUE_DIAG = prove
   (`!(R:D ring) (L:C ring) (kap:D->C) (P:D) (c:D) (u:D) (m:D)
      (M:D^2^2) (Ex:D^2^2) (Zz:D^2^2).
          integral_domain R /\ ring_homomorphism(R,L) kap /\
          P IN ring_carrier R /\ ~(P = ring_0 R) /\ kap P = ring_0 L /\
          c IN ring_carrier R /\ kap c = ring_0 L /\
          u IN ring_carrier R /\ m IN ring_carrier R /\
          ring_matrix R M /\ ring_matrix R Ex /\ ring_matrix R Zz /\
          (lambda i j. ring_add R (if i = j then u else ring_0 R)
                        (ring_mul R P (ring_add R (M$i$j)
                                         (ring_mul R P (Ex$i$j))))):D^2^2
                                           =
          ring_matrix_add R (ring_matrix_scalar R m)
            (ring_matrix_mul R (ring_matrix_scalar R (ring_mul R P c)) Zz)
          ==> ?e. e IN ring_carrier L /\
                  !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                        ==> kap(M$i$j) =
                            ring_mul L e (if i = j then ring_1 L else
                              ring_0 L)`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `!a b x1 y1 z1 x2 y2 z2 p0 c0:D.
          integral_domain R /\
          a IN ring_carrier R /\ b IN ring_carrier R /\
          x1 IN ring_carrier R /\ y1 IN ring_carrier R /\
          z1 IN ring_carrier R /\ x2 IN ring_carrier R /\
          y2 IN ring_carrier R /\ z2 IN ring_carrier R /\
          p0 IN ring_carrier R /\ ~(p0 = ring_0 R) /\ c0 IN ring_carrier R
            /\
          ring_add R a (ring_mul R p0 (ring_add R x1 (ring_mul R p0 y1)))
            =
          ring_add R b (ring_mul R (ring_mul R p0 c0) z1) /\
          ring_add R a (ring_mul R p0 (ring_add R x2 (ring_mul R p0 y2)))
            =
          ring_add R b (ring_mul R (ring_mul R p0 c0) z2)
          ==> ring_sub R (ring_add R x1 (ring_mul R p0 y1))
                         (ring_mul R c0 z1) =
              ring_sub R (ring_add R x2 (ring_mul R p0 y2))
                         (ring_mul R c0 z2)`
    (LABEL_TAC "lin2") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`R:D ring`; `p0:D`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x1 y1 z1 p0 c0:D.
          integral_domain R /\
          x1 IN ring_carrier R /\ y1 IN ring_carrier R /\
          z1 IN ring_carrier R /\ p0 IN ring_carrier R /\
          ~(p0 = ring_0 R) /\ c0 IN ring_carrier R /\
          ring_add R (ring_0 R)
            (ring_mul R p0 (ring_add R x1 (ring_mul R p0 y1))) =
          ring_add R (ring_0 R) (ring_mul R (ring_mul R p0 c0) z1)
          ==> ring_sub R (ring_add R x1 (ring_mul R p0 y1))
                         (ring_mul R c0 z1) = ring_0 R`
    (LABEL_TAC "lin0") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`R:D ring`; `p0:D`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [RING_CARRIER_TAC; RING_CARRIER_TAC; RING_TAC];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN ring_carrier R ==> (kap:D->C) x IN ring_carrier
      L`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(R:D ring,L:C ring) kap` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o
        check (fun th -> concl th = t)))
     [`ring_matrix (R:D ring) (M:D^2^2)`; `ring_matrix (R:D ring)
       (Ex:D^2^2)`;
      `ring_matrix (R:D ring) (Zz:D^2^2)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      type_of(lhs(concl th)) = `:D^2^2`)) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_MUL] THEN
    REWRITE_TAC[ring_matrix_add; ring_matrix_scalar; CART_EQ; DIMINDEX_2;
                FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!x y z. x IN ring_carrier R /\ y IN ring_carrier R /\
              z IN ring_carrier R
              ==> (kap:D->C)(ring_sub R (ring_add R x (ring_mul R P y))
                                        (ring_mul R c z)) = kap x`
    (LABEL_TAC "kw") THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL;
        MATCH_MP RING_HOMOMORPHISM_SUB
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
        MATCH_MP RING_HOMOMORPHISM_ADD
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
        MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
        RING_MUL_LZERO; RING_ADD_RZERO; RING_SUB_RZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(kap:D->C)((M:D^2^2)$1$2) = ring_0 L /\ kap(M$2$1) = ring_0 L`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub R (ring_add R ((M:D^2^2)$1$2)
          (ring_mul R P ((Ex:D^2^2)$1$2)))
          (ring_mul R c ((Zz:D^2^2)$1$2)) = ring_0 R /\
        ring_sub R (ring_add R ((M:D^2^2)$2$1)
          (ring_mul R P ((Ex:D^2^2)$2$1)))
          (ring_mul R c ((Zz:D^2^2)$2$1)) = ring_0 R`
       (CONJUNCTS_THEN (MP_TAC o AP_TERM `kap:D->C`)) THENL
       [CONJ_TAC THEN USE_THEN "lin0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REMOVE_THEN "lin0" (K ALL_TAC) THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kap:D->C)((M:D^2^2)$2$2) = kap(M$1$1)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub R (ring_add R ((M:D^2^2)$1$1)
          (ring_mul R P ((Ex:D^2^2)$1$1)))
          (ring_mul R c ((Zz:D^2^2)$1$1)) =
        ring_sub R (ring_add R ((M:D^2^2)$2$2)
          (ring_mul R P ((Ex:D^2^2)$2$2)))
          (ring_mul R c ((Zz:D^2^2)$2$2))`
       (MP_TAC o AP_TERM `kap:D->C`) THENL
       [REMOVE_THEN "lin2" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`u:D`; `m:D`] THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `(kap:D->C)((M:D^2^2)$1$1)` THEN
    SUBGOAL_THEN `(kap:D->C)((M:D^2^2)$1$1) IN ring_carrier L` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[FORALL_1_2_2; ARITH] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO]) in
  let LFS_CENTRAL_RESIDUE_TRACE =
    let LFS_FIELD_INV_MUL_SOLVE = prove
     (`!(L:C ring) (a:C) (x:C) (e0:C) (d:C).
            field L /\ a IN ring_carrier L /\ x IN ring_carrier L /\
            e0 IN ring_carrier L /\ d IN ring_carrier L /\ ~(a = ring_0 L)
              /\
            ring_mul L a x = ring_mul L e0 d
            ==> x = ring_mul L (ring_mul L (ring_inv L a) e0) d`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_inv L (a:C) IN ring_carrier L /\
                    ring_mul L (ring_inv L a) a = ring_1 L`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
      RING_TAC) in
    prove
     (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (lam:D)
       (W:D^2^2)
        (p:num->D) (M:num->D^2^2) (n:num) (e:C).
            field L /\ ring_homomorphism(R,R) s /\ ring_homomorphism(R,L)
              kap /\
            ring_homomorphism(L,L) f /\
            (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
            lam IN ring_carrier R /\ ~(kap lam = ring_0 L) /\ ring_matrix
              R W /\
            (!r. p r IN ring_carrier R) /\ (!r. ring_matrix R (M r)) /\
            p 0 = ring_1 R /\ (!r. p(SUC r) = ring_mul R lam (s(p r))) /\
            M 0 = (lambda i j. ring_0 R) /\
            (!r. M(SUC r) =
                 lambda i j. ring_add R (ring_mul R lam (s((M r)$i$j)))
                                        (ring_mul R (s(p r)) (W$i$j))) /\
            e IN ring_carrier L /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> kap((M n)$i$j) =
                       ring_mul L e (if i = j then ring_1 L else ring_0
                         L))
            ==> ?w. w IN ring_carrier L /\
                    !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                          ==> ring_sum L {k | k < n}
                                (\k. ITER k f (ring_mul L (ring_inv L (kap
                                  lam))
                                                          (kap(W$i$j)))) =
                              ring_mul L w (if i = j then ring_1 L else
                                ring_0 L)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `!x. x IN ring_carrier R ==> (kap:D->C) x IN
        ring_carrier L`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(R:D ring,L:C ring) kap` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier R ==> (s:D->D) x IN ring_carrier
        R`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(R:D ring,R) s` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!r. (s:D->D)((p:num->D) r) IN ring_carrier R`
        ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(kap:D->C) lam IN ring_carrier L /\
                    (kap:D->C)((p:num->D) n) IN ring_carrier L`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv L ((kap:D->C) lam) IN ring_carrier L /\
                    ring_mul L (kap lam) (ring_inv L (kap lam)) = ring_1
                      L`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((kap:D->C)((p:num->D) n) = ring_0 L)` ASSUME_TAC
        THENL
       [MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `(kap:D->C) lam`;
                       `\r. (kap:D->C)((p:num->D) r)`] LFS_SPN_NONZERO)
                         THEN
        BETA_TAC THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY
           GEN_TAC THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1
                         (ASSUME `ring_homomorphism(R:D ring,L:C ring)
                           kap`);
                       MATCH_MP RING_HOMOMORPHISM_MUL
                         (ASSUME `ring_homomorphism(R:D ring,L:C ring)
                           kap`)];
          DISCH_THEN(ACCEPT_TAC o SPEC `n:num`)];
        ALL_TAC] THEN
      SUBGOAL_THEN `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                          ==> (W:D^2^2)$i$j IN ring_carrier R`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_matrix (R:D ring) (W:D^2^2)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `!r i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                            ==> ((M:num->D^2^2) r)$i$j IN ring_carrier R`
      ASSUME_TAC THENL
       [UNDISCH_TAC `!r. ring_matrix (R:D ring) ((M:num->D^2^2) r)` THEN
        REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN MESON_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `ring_mul L (ring_inv L ((kap:D->C)((p:num->D) n)))
        (e:C)` THEN
      CONJ_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN
      MAP_EVERY (fun t -> SUBGOAL_THEN t ASSUME_TAC THENL
                           [ASM_SIMP_TAC[RING_MUL]; ALL_TAC])
       [`(W:D^2^2)$i$j IN ring_carrier R`;
        `(kap:D->C)((W:D^2^2)$i$j) IN ring_carrier L`;
        `!r. ((M:num->D^2^2) r)$i$j IN ring_carrier R`;
        `!r. (kap:D->C)(((M:num->D^2^2) r)$i$j) IN ring_carrier L`;
        `!r. (s:D->D)(((M:num->D^2^2) r)$i$j) IN ring_carrier R`;
        `!r. ring_mul R lam ((s:D->D)(((M:num->D^2^2) r)$i$j))
             IN ring_carrier R`;
        `!r. ring_mul R ((s:D->D)((p:num->D) r)) ((W:D^2^2)$i$j)
             IN ring_carrier R`] THEN
      SUBGOAL_THEN
       `(kap:D->C)(((M:num->D^2^2) n)$i$j) =
        ring_mul L (kap((p:num->D) n))
         (ring_sum L {k | k < n}
            (\k. ITER k (f:C->C) (ring_mul L (ring_inv L (kap lam))
                                             (kap((W:D^2^2)$i$j)))))`
      (LABEL_TAC "fm") THENL
       [MP_TAC(ISPECL
         [`L:C ring`; `f:C->C`; `(kap:D->C) lam`; `ring_inv L ((kap:D->C)
           lam)`;
          `(kap:D->C)((W:D^2^2)$i$j)`; `\r. (kap:D->C)((p:num->D) r)`;
          `\r. (kap:D->C)(((M:num->D^2^2) r)$i$j)`;
          `\r. ring_sum (L:C ring) {k | k < r}
                 (\k. ITER k (f:C->C) (ring_mul L (ring_inv L ((kap:D->C)
                   lam))
                                                  (kap((W:D^2^2)$i$j))))`]
         LFS_FOM_SEQ) THEN
        BETA_TAC THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM ACCEPT_TAC;
            GEN_TAC THEN ASM_SIMP_TAC[RING_SUM];
            ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2;
              MATCH_MP RING_HOMOMORPHISM_0
                (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
            REWRITE_TAC[NUMSEG_CLAUSES_LT; CONJUNCT1 RING_SUM_CLAUSES];
            GEN_TAC THEN
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                           (ASSUME `ring_homomorphism(R:D ring,L:C ring)
                             kap`)];
            GEN_TAC THEN
            ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2;
              MATCH_MP RING_HOMOMORPHISM_ADD
                (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
              MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
            GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_ITER_SUM_STEP THEN
            ASM_SIMP_TAC[RING_MUL]];
          DISCH_THEN(ACCEPT_TAC o SPEC `n:num`)];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(kap:D->C)(((M:num->D^2^2) n)$i$j) =
        ring_mul L e (if i = j then ring_1 L else ring_0 L)`
      (LABEL_TAC "fe") THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && free_in `e:C` (concl th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC LFS_FIELD_INV_MUL_SOLVE THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [REWRITE_TAC[RING_SUM];
        COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
        REMOVE_THEN "fm" (SUBST1_TAC o SYM) THEN REMOVE_THEN "fe"
          ACCEPT_TAC]) in
  let LFS_RESIDUE_STEP_LIFT = prove
   (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (lam:D)
      (x0:D) (z0:D) (c0:D).
          ring_homomorphism(R,R) s /\ ring_homomorphism(R,L) kap /\
          (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
          (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R
            q x) /\
          lam IN ring_carrier R /\ x0 IN ring_carrier R /\
          z0 IN ring_carrier R /\ c0 IN ring_carrier R /\
          ring_add L (ring_sub L (kap x0) (kap z0))
            (ring_mul L (kap lam) (ring_sub L (f(kap c0)) (kap c0))) =
          ring_0 L
          ==> ?y. y IN ring_carrier R /\
                  ring_add R (ring_sub R x0 z0)
                    (ring_mul R lam (ring_sub R (s c0) c0)) =
                  ring_mul R q y`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(s:D->D) c0 IN ring_carrier R` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(R:D ring,R) s` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub R (x0:D) z0 IN ring_carrier R /\
      ring_sub R ((s:D->D) c0) c0 IN ring_carrier R /\
      ring_mul R (lam:D) (ring_sub R (s c0) c0) IN ring_carrier R /\
      ring_add R (ring_sub R x0 z0) (ring_mul R lam (ring_sub R (s c0)
        c0))
        IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_divides R (q:D)
        (ring_add R (ring_sub R x0 z0)
           (ring_mul R lam (ring_sub R ((s:D->D) c0) c0)))`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
        (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
       MATCH_MP RING_HOMOMORPHISM_SUB
        (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
       MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
      REWRITE_TAC[ring_divides] THEN MESON_TAC[]]) in
  prove
   (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (lam:D)
     (m:D)
      (W:D^2^2) (Zz:D^2^2) (t:C) (n:num) (k:num) (d:num).
          integral_domain R /\ field L /\
          q IN ring_carrier R /\ ~(q = ring_0 R) /\
          ring_homomorphism(R,R) s /\ s q = q /\
          ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
          (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R
            q x) /\
          (!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ kap x =
            y) /\
          ring_homomorphism(L,L) f /\
          (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
          (!x. x IN ring_carrier L ==> ITER n f x = x) /\
          t IN ring_carrier L /\
          ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
          1 <= k /\ k + 1 <= d /\
          m IN ring_carrier R /\ lam IN ring_carrier R /\
          ~(kap lam = ring_0 L) /\ ring_matrix R W /\ ring_matrix R Zz /\
          sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n
            (ring_matrix_add R (ring_matrix_scalar R lam)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
                W)) =
          ring_matrix_add R (ring_matrix_scalar R m)
            (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Zz)
          ==> ?Cm s0 Qm.
                ring_matrix R (Cm:D^2^2) /\ s0 IN ring_carrier R /\
                ring_matrix R (Qm:D^2^2) /\
                !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> ring_add R
                            (ring_sub R (W$i$j) (if i = j then s0 else
                              ring_0 R))
                            (ring_mul R lam
                               (ring_sub R (s(Cm$i$j)) (Cm$i$j))) =
                          ring_mul R q (Qm$i$j)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x. x IN ring_carrier R ==> (kap:D->C) x IN ring_carrier
      L`
    (LABEL_TAC "kL") THENL
     [UNDISCH_TAC `ring_homomorphism(R:D ring,L:C ring) kap` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
            ==> (W:D^2^2)$i$j IN ring_carrier R`
    (LABEL_TAC "Wij") THENL
     [UNDISCH_TAC `ring_matrix (R:D ring) (W:D^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kap:D->C) lam IN ring_carrier L` ASSUME_TAC THENL
     [USE_THEN "kL" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
       THEN
    (* (a) P = ring_pow R q k and q^d = P (q q^a) *)
    SUBGOAL_THEN `~((k:num) = 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `1 <= (k:num)` THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow R (q:D) k IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:D->D)(ring_pow R q k) = ring_pow R q k` ASSUME_TAC
      THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(R:D ring,R) s`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kap:D->C)(ring_pow R q k) = ring_0 L` ASSUME_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
          RING_POW_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_pow R (q:D) k = ring_0 R)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?a. ring_pow R (q:D) d =
          ring_mul R (ring_pow R q k) (ring_mul R q (ring_pow R q a))`
    (X_CHOOSE_THEN `a:num` (LABEL_TAC "pw")) THENL
     [EXISTS_TAC `(d:num) - (k + 1)` THEN
      SUBGOAL_THEN `(d:num) = k + SUC(d - (k + 1))`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [UNDISCH_TAC `(k:num) + 1 <= d` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD; ring_pow];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow R (q:D) a IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul R (q:D) (ring_pow R q a) IN ring_carrier R /\
      (kap:D->C)(ring_mul R q (ring_pow R q a)) = ring_0 L`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
          RING_MUL_LZERO];
      ALL_TAC] THEN
    (* (b) the sequences p, M and the expansion y7 *)
    MP_TAC(BETA_RULE(ISPECL
     [`ring_1 (R:D ring)`; `\(x:D) (r:num). ring_mul R lam ((s:D->D) x)`]
     num_RECURSION)) THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num->D` STRIP_ASSUME_TAC) THEN
    MP_TAC(BETA_RULE(ISPECL
     [`(lambda i j. ring_0 R):D^2^2`;
      `\(x:D^2^2) (r:num).
        (lambda i j. ring_add R (ring_mul R lam ((s:D->D)(x$i$j)))
                       (ring_mul R (s((p:num->D) r))
                         ((W:D^2^2)$i$j))):D^2^2`]
     num_RECURSION)) THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num->D^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R:D ring`; `s:D->D`; `lam:D`; `ring_pow R (q:D) k`;
                   `W:D^2^2`; `p:num->D`; `M:num->D^2^2`] LFS_NORM_EXPAND)
                     THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
      THEN
    DISCH_THEN(fun th ->
      ASSUME_TAC(GEN `r:num` (CONJUNCT1(SPEC `r:num` th))) THEN
      ASSUME_TAC(GEN `r:num` (CONJUNCT1(CONJUNCT2(SPEC `r:num` th)))) THEN
      MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `n:num` th)))) THEN
    DISCH_THEN(X_CHOOSE_THEN `Ex:D^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "n1"))) THEN
    REMOVE_THEN "n1" (fun th1 ->
      FIRST_X_ASSUM(LABEL_TAC "nq" o TRANS (SYM th1))) THEN
    USE_THEN "pw" (fun pw ->
      REMOVE_THEN "nq" (ASSUME_TAC o PURE_REWRITE_RULE[pw])) THEN
    (* (c) y8: the residue of M n is e I *)
    MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `ring_pow R (q:D)
      k`;
                   `ring_mul R (q:D) (ring_pow R q a)`; `(p:num->D) n`;
                     `m:D`;
                   `(M:num->D^2^2) n`; `Ex:D^2^2`; `Zz:D^2^2`]
           LFS_CENTRAL_RESIDUE_DIAG) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
       ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `e:C` STRIP_ASSUME_TAC)] THEN
    (* (d) y9: the residue trace of lam^-1 W is w I *)
    MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`; `f:C->C`;
                   `lam:D`; `W:D^2^2`; `p:num->D`; `M:num->D^2^2`;
                     `n:num`;
                   `e:C`] LFS_CENTRAL_RESIDUE_TRACE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC)] THEN
    (* (e) y4 entrywise: residue solutions cl, their lifts Cl, and s0 *)
    SUBGOAL_THEN
     `!i j. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
            ==> ?c. c IN ring_carrier L /\
                    ring_add L
                     (ring_sub L ((kap:D->C)((W:D^2^2)$i$j))
                       (ring_mul L (ring_mul L (kap lam) (ring_mul L w t))
                          (if i = j then ring_1 L else ring_0 L)))
                     (ring_mul L (kap lam) (ring_sub L ((f:C->C) c) c)) =
                    ring_0 L`
    (X_CHOOSE_THEN `cl:num->num->C` (LABEL_TAC "cl") o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; `t:C`; `(kap:D->C)
        lam`;
                     `w:C`; `if (i:num) = j then ring_1 L else ring_0 (L:C
                       ring)`;
                     `(kap:D->C)((W:D^2^2)$i$j)`] LFS_COCYCLE_SOLVE) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
         [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
          USE_THEN "kL" MATCH_MP_TAC THEN USE_THEN "Wij" MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            free_in `w:C` (concl th))) THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
            ==> ?x. x IN ring_carrier R /\
                    (kap:D->C) x = (cl:num->num->C) i j`
    (X_CHOOSE_THEN `Cl:num->num->D` (LABEL_TAC "Cl") o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      USE_THEN "cl" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul L ((kap:D->C) lam) (ring_mul L w t) IN
      ring_carrier L`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?s0. s0 IN ring_carrier R /\
           (kap:D->C) s0 = ring_mul L (kap lam) (ring_mul L w t)`
    (X_CHOOSE_THEN `s0:D` STRIP_ASSUME_TAC) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    (* (g) the quotients Qf *)
    SUBGOAL_THEN
     `!i j. 1 <= (i:num) /\ i <= 2 /\ 1 <= (j:num) /\ j <= 2
            ==> ?y. y IN ring_carrier R /\
                    ring_add R (ring_sub R ((W:D^2^2)$i$j)
                                  (if i = j then (s0:D) else ring_0 R))
                      (ring_mul R lam
                         (ring_sub R ((s:D->D)((Cl:num->num->D) i j))
                            (Cl i j))) =
                    ring_mul R q y`
    (X_CHOOSE_THEN `Qf:num->num->D` (LABEL_TAC "Qf") o
     REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [REPEAT STRIP_TAC THEN
      USE_THEN "cl" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "Cl" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `(W:D^2^2)$i$j IN ring_carrier R` ASSUME_TAC THENL
       [USE_THEN "Wij" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(if (i:num) = j then (s0:D) else ring_0 R) IN
        ring_carrier R`
      ASSUME_TAC THENL
       [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(kap:D->C)(if (i:num) = j then s0 else ring_0 R) =
        ring_mul L (ring_mul L (kap lam) (ring_mul L w t))
          (if i = j then ring_1 L else ring_0 L)`
      ASSUME_TAC THENL
       [COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_RZERO; MATCH_MP
          RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
        ALL_TAC] THEN
      MATCH_MP_TAC LFS_RESIDUE_STEP_LIFT THEN
      MAP_EVERY EXISTS_TAC [`L:C ring`; `kap:D->C`; `f:C->C`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(lambda i j. (Cl:num->num->D) i j):D^2^2`; `s0:D`;
      `(lambda i j. (Qf:num->num->D) i j):D^2^2`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      USE_THEN "Cl" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      USE_THEN "Qf" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
      USE_THEN "Qf" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

let TWISTED_UNIT_ORBITAL_COUNT_POSITIVE_DEPTH =
  let LFS_TWISTED_COUNT_CORE =
    let LFS_BASE_BALL_RESIDUE =
      let LFS_BASE_BALL =
        let LFS_BASE_NBR_ANIS = prove
         (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (Z:B^2^2) (Y:A^2->bool).
                DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
                ring_matrix R Z /\
                ~ring_divides R p (Z$2$1) /\
                (!t. t IN ring_carrier R
                     ==> ~ring_divides R p
                           (ring_sub R
                             (ring_add R (ring_mul R (Z$1$1) t) (Z$1$2))
                             (ring_mul R t
                               (ring_add R (ring_mul R (Z$2$1) t) (Z$2$2))))) /\
                full_lattice (R,K) h Y /\
                {standard_lattice_vertex (R,K) h, lattice_vertex (R,K) h Y} IN
                bruhat_tits_edges (R,K) h /\
                IMAGE (ring_matrix_vector_mul K (ring_matrix_map h Z)) Y SUBSET
                  Y
                ==> F`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          FIRST_X_ASSUM(LABEL_TAC "hanis" o check (is_forall o concl)) THEN
          SUBGOAL_THEN
           `ring_homomorphism(R:B ring,K:A ring) h /\
            ring_monomorphism(R,K) h /\ field (K:A ring)`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[field_of_fractions;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
            ALL_TAC] THEN
          SUBGOAL_THEN `!u. u IN ring_carrier R ==> (h:B->A) u IN ring_carrier
            K`
          (LABEL_TAC "hK") THENL
           [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
          SUBGOAL_THEN
           `(h:B->A) p IN ring_carrier K /\ ring_unit K (h p)`
          STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[FIELD_UNIT] THEN
            ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
            ALL_TAC] THEN
          SUBGOAL_THEN `~((h:B->A) p = ring_0 K)` ASSUME_TAC THENL
           [ASM_MESON_TAC[FIELD_UNIT]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix R (ring_mat2 ((Z:B^2^2)$1$1) (Z$1$2) (Z$2$1) (Z$2$2))`
          MP_TAC THENL
           [REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
            REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_map (h:B->A) (Z:B^2^2) =
            ring_mat2 (h(Z$1$1)) (h(Z$1$2)) (h(Z$2$1)) (h(Z$2$2))`
          (LABEL_TAC "zmap") THENL
           [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
            REWRITE_TAC[RING_MATRIX_MAP_MAT2];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!P:A^2^2.
              P IN group_carrier(general_linear_group (K:A ring)) /\
              lattice_vertex (R,K) (h:B->A) (Y:A^2->bool) =
              lattice_vertex_action K P (standard_lattice_vertex (R,K) h)
              ==> IMAGE (ring_matrix_vector_mul K (ring_matrix_map h (Z:B^2^2)))
                    (IMAGE (ring_matrix_vector_mul K P)
                           (standard_lattice (R,K) h))
                  SUBSET IMAGE (ring_matrix_vector_mul K P)
                               (standard_lattice (R,K) h)`
          (LABEL_TAC "stab") THENL
           [X_GEN_TAC `P:A^2^2` THEN STRIP_TAC THEN
            MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
              LATTICE_VERTEX_EQ_MATRIX_STABLE) THEN
            EXISTS_TAC `Y:A^2->bool` THEN
            REPEAT CONJ_TAC THENL
             [ASM_REWRITE_TAC[];
              MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
              ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
              ASM_REWRITE_TAC[standard_lattice_vertex] THEN
              MATCH_MP_TAC LATTICE_VERTEX_ACTION_VERTEX THEN
              ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
              USE_THEN "zmap" (fun th -> REWRITE_TAC[th]) THEN
              REWRITE_TAC[RING_MATRIX_MAT2] THEN
              REPEAT CONJ_TAC THEN USE_THEN "hK" MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[];
              ASM_REWRITE_TAC[]];
            ALL_TAC] THEN
          MP_TAC(ISPECL
           [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
            `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) p)`;
            `\t:B. ring_mat2 ((h:B->A) t) (ring_1 K) (ring_1 K) (ring_0 K:A)`]
           BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
          ANTS_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          BETA_TAC THEN
          DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2
             (MP_TAC o SPEC
               `lattice_vertex (R:B ring,K:A ring) (h:B->A) (Y:A^2->bool)`)
             (K ALL_TAC)))) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
            `(Z:B^2^2)$1$1`; `(Z:B^2^2)$1$2`; `(Z:B^2^2)$2$1`; `(Z:B^2^2)$2$2`]
            LATTICE_NEIGHBOUR_STABLE_DIVIDES) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          USE_THEN "zmap" (fun th -> REWRITE_TAC[GSYM th]) THEN
          DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")) THEN
          DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
            (X_CHOOSE_THEN `t0:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THENL
           [SUBGOAL_THEN `ring_divides R (p:B) ((Z:B^2^2)$2$1)` MP_TAC THENL
             [USE_THEN "c1" MATCH_MP_TAC THEN USE_THEN "stab" MATCH_MP_TAC THEN
              ASM_REWRITE_TAC[] THEN
              ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
                           RING_MUL_LID; RING_MUL_LZERO; RING_SUB_RZERO];
              ASM_REWRITE_TAC[]];
            ALL_TAC] THEN
          SUBGOAL_THEN `(h:B->A) t0 IN ring_carrier K` ASSUME_TAC THENL
           [USE_THEN "hK" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_mul K
              (ring_mat2 ((h:B->A) t0) (ring_1 K) (ring_1 K) (ring_0 K))
              (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) =
            ring_mat2 (h t0) (h p) (ring_1 K) (ring_0 K)`
          SUBST1_TAC THENL
           [MATCH_MP_TAC RING_MAT2_SHEAR_DIAG THEN ASM_REWRITE_TAC[];
            DISCH_TAC] THEN
          USE_THEN "c2" (MP_TAC o SPEC `t0:B`) THEN
          ANTS_TAC THENL
           [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
            USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0;
              RING_1;
                         RING_MUL_RZERO; RING_MUL_RID; RING_SUB_LZERO;
                         RING_NEG_EQ_0; RING_NEG; RING_MUL; RING_SUB];
            ALL_TAC] THEN
          REMOVE_THEN "hanis" (MP_TAC o SPEC `t0:B`) THEN ASM_REWRITE_TAC[] THEN
          MESON_TAC[]) in
        prove
         (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (nu:B) (Z:B^2^2) (d:num).
                DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
                nu IN ring_carrier R /\ ring_matrix R Z /\
                ring_matrix_add R (ring_matrix_scalar R nu)
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Z)
                    IN
                group_carrier(general_linear_group R) /\
                ~ring_divides R p (Z$2$1) /\
                (!t. t IN ring_carrier R
                     ==> ~ring_divides R p
                           (ring_sub R
                             (ring_add R (ring_mul R (Z$1$1) t) (Z$1$2))
                             (ring_mul R t
                               (ring_add R (ring_mul R (Z$2$1) t) (Z$2$2)))))
                ==> !v. v IN fixed_vertex_set (R,K) h
                               (ring_matrix_map h
                                 (ring_matrix_add R (ring_matrix_scalar R nu)
                                   (ring_matrix_mul R
                                     (ring_matrix_scalar R (ring_pow R p d))
                                       Z)))
                        ==> lattice_vertex_within (R,K) h (h p) d
                              (standard_lattice_vertex (R,K) h) v`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `ring_homomorphism(R:B ring,K:A ring) h` ASSUME_TAC THENL
           [ASM_SMT_TAC[field_of_fractions;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
            ALL_TAC] THEN
          X_GEN_TAC `v:(A^2->bool)->bool` THEN DISCH_TAC THEN
          SUBGOAL_THEN `v IN lattice_vertices (R,K) (h:B->A)` ASSUME_TAC THENL
           [UNDISCH_TAC
             `v IN fixed_vertex_set (R,K) (h:B->A)
                (ring_matrix_map h
                  (ring_matrix_add R (ring_matrix_scalar R (nu:B))
                    (ring_matrix_mul R
                      (ring_matrix_scalar R (ring_pow R (p:B) d)) (Z:B^2^2))))`
                        THEN
            REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN SIMP_TAC[];
            ALL_TAC] THEN
          FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]) THEN
          DISCH_THEN(X_CHOOSE_THEN `M:A^2->bool`
            (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
            `nu:B`; `Z:B^2^2`; `d:num`; `M:A^2->bool`]
              FIXED_VERTEX_SCALAR_ADD_POW_STABLE) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
            `d:num`; `standard_lattice_vertex (R:B ring,K:A ring) (h:B->A)`;
            `lattice_vertex (R:B ring,K:A ring) (h:B->A) (M:A^2->bool)`]
            LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
          ANTS_TAC THENL
           [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                         LATTICE_VERTEX_IN_LATTICE_VERTICES];
            DISCH_THEN SUBST1_TAC] THEN
          REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
            `Z:B^2^2`; `d:num`; `M:A^2->bool`]
              LATTICE_VERTEX_STABLE_FIRST_STEP_EXISTS) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `Y:A^2->bool` STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
            `Z:B^2^2`; `Y:A^2->bool`] LFS_BASE_NBR_ANIS) THEN
          ASM_REWRITE_TAC[]) in
      prove
       (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (Y:B^2^2) (d:num)
          (c:B^2^2).
              DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
              c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
              ring_matrix R Y /\
              c = ring_matrix_add R (ring_matrix_scalar R u)
                    (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
                      Y) /\
              (!(t:B->bool) (v:(B->bool)^2).
                  t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                  ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                  ring_matrix_vector_mul (quotient_ring R (ideal_generated R
                    {p}))
                    (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v
                      =
                  (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
                    t
                               (v$i))
                  ==> v = lambda i.
                            ring_0 (quotient_ring R (ideal_generated R {p})))
              ==> !v. v IN fixed_vertex_set (R,K) h (ring_matrix_map h c)
                      ==> lattice_vertex_within (R,K) h (h p) d
                            (standard_lattice_vertex (R,K) h) v`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o
          check (fun th -> lhs(concl th) = `c:B^2^2`)) THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible])
          THEN
        SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
         [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC]
           THEN
        MP_TAC(ISPECL [`R:B ring`; `p:B`; `Y:B^2^2`] UOC_ANISO_NO_EIGENLINE)
          THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MATCH_MP_TAC LFS_BASE_BALL THEN ASM_REWRITE_TAC[]) in
    let LFS_TWISTED_BALL_NORM = prove
     (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
        (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num) (n:num)
        (dl:D^2^2) (lam:D) (Yd:D^2^2) (nu:D) (Z:D^2^2).
            field_of_fractions (R,K) h /\
            DVR R' /\ field_of_fractions (R',K') h' /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            lattice_integral_aut ((R',K'),h') (s,s') /\
            (!x. x IN ring_carrier K ==> s(j x) = j x) /\
            p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
            (!t. t IN ring_carrier R' /\
                 ring_divides R' (j' p) (ring_sub R' (s' t) t)
                 ==> ?t0. t0 IN ring_carrier R /\
                          ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
            (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < d /\
            dl IN group_carrier(general_linear_group R') /\ ring_unit R' lam /\
            ring_matrix R' Yd /\
            dl = ring_matrix_add R' (ring_matrix_scalar R' lam)
                   (ring_matrix_mul R'
                     (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Yd) /\
            nu IN ring_carrier R' /\ ring_matrix R' Z /\
            sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n dl =
            ring_matrix_add R' (ring_matrix_scalar R' nu)
              (ring_matrix_mul R'
                (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Z) /\
            ~ring_divides R' (j' p) (Z$2$1) /\
            (!t. t IN ring_carrier R
                 ==> ~ring_divides R' (j' p)
                       (ring_sub R'
                         (ring_add R' (ring_mul R' (Z$1$1) (j' t)) (Z$1$2))
                         (ring_mul R' (j' t)
                           (ring_add R' (ring_mul R' (Z$2$1) (j' t))
                             (Z$2$2)))))
            ==> !v. v IN twisted_fixed_vertex_set (R',K') h'
                           (ring_matrix_map h' dl) s
                    ==> lattice_vertex_within (R',K') h' (h'(j' p)) d
                          (standard_lattice_vertex (R',K') h') v`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(R':D ring,K':C ring) h'` ASSUME_TAC THENL
       [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
        `n:num`; `dl:D^2^2`] SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) &&
           (try fst(dest_const(fst(strip_comb(lhs(concl th))))) =
                "sigma_norm_pow" with Failure _ -> false)
        then REWRITE_TAC[th] else failwith "norm") THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
        `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `d:num`;
        `n:num`; `dl:D^2^2`; `lam:D`; `Yd:D^2^2`; `nu:D`; `Z:D^2^2`]
        LATTICE_VERTEX_WITHIN_OF_TWISTED_FIXED_DESCENT) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN ACCEPT_TAC) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
        (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num) (n:num)
        (dl:D^2^2) (lam:D) (Yd:D^2^2) (gm:B^2^2) (ug:B) (Yg:B^2^2)
        (nu:D) (Z:D^2^2).
            DVR R /\ field_of_fractions (R,K) h /\
            DVR R' /\ field_of_fractions (R',K') h' /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            lattice_integral_aut ((R',K'),h') (s,s') /\
            ring_irreducible R p /\ ring_irreducible R' (j' p) /\
            (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
            (!x. x IN ring_carrier K ==> s(j x) = j x) /\
            (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
                 ==> x IN IMAGE h (ring_carrier R)) /\
            (!z. ring_unit K' z
                 ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                           z = ring_mul K' (j w) (h' u)) /\
            (!t. t IN ring_carrier R' /\
                 ring_divides R' (j' p) (ring_sub R' (s' t) t)
                 ==> ?t0. t0 IN ring_carrier R /\
                          ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
            (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < d /\
            dl IN group_carrier(general_linear_group R') /\ ring_unit R' lam /\
            ring_matrix R' Yd /\
            dl = ring_matrix_add R' (ring_matrix_scalar R' lam)
                   (ring_matrix_mul R'
                     (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Yd) /\
            gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
            ring_matrix R Yg /\
            gm = ring_matrix_add R (ring_matrix_scalar R ug)
                   (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
                     Yg) /\
            nu IN ring_carrier R' /\ ring_matrix R' Z /\
            sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n dl =
            ring_matrix_add R' (ring_matrix_scalar R' nu)
              (ring_matrix_mul R'
                (ring_matrix_scalar R' (ring_pow R' (j' p) d)) Z) /\
            ~ring_divides R' (j' p) (Z$2$1) /\
            (!t. t IN ring_carrier R
                 ==> ~ring_divides R' (j' p)
                       (ring_sub R'
                         (ring_add R' (ring_mul R' (Z$1$1) (j' t)) (Z$1$2))
                         (ring_mul R' (j' t)
                           (ring_add R' (ring_mul R' (Z$2$1) (j' t))
                             (Z$2$2))))) /\
            (!(t:B->bool) (v:(B->bool)^2).
                t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                  (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg) v
                    =
                (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                             (v$i))
                ==> v = lambda i.
                          ring_0 (quotient_ring R (ideal_generated R {p})))
            ==> twisted_unit_orbital_count (R',K') h' (ring_matrix_map h' dl) s
              =
                unit_orbital_count (R,K) h (ring_matrix_map h gm)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(R',K') (h':D->C)` ASSUME_TAC THENL
       [UNDISCH_TAC `field_of_fractions (R',K') (h':D->C)` THEN
        MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_irreducible R (p:B)` THEN
        MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN `(s':D->D)((j':B->D) p) = j' p` ASSUME_TAC THENL
       [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                     `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`;
                     `p:B`; `d:num`; `n:num`; `dl:D^2^2`; `lam:D`;
                     `Yd:D^2^2`; `nu:D`; `Z:D^2^2`] LFS_TWISTED_BALL_NORM) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]
        THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `ug:B`;
                     `Yg:B^2^2`; `d:num`; `gm:B^2^2`] LFS_BASE_BALL_RESIDUE)
                       THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]
        THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                     `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`;
                     `p:B`; `d:num`; `dl:D^2^2`; `lam:D`; `Yd:D^2^2`;
                     `gm:B^2^2`; `ug:B`; `Yg:B^2^2`]
             TWISTED_FIXED_VERTEX_SET_EQ_IMAGE_BASE_CHANGE) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]
        THEN
      MATCH_MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                           `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`;
                           `ring_matrix_map (h':D->C) (dl:D^2^2)`; `s:C->C`;
                           `ring_matrix_map (h:B->A) (gm:B^2^2)`]
                   TWISTED_UNIT_ORBITAL_COUNT_EQ_OF_IMAGE_BASE_CHANGE) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let LFS_CENTRAL_LIFT =
    let LFS_CENTRAL_STEP =
      let LFS_CENTRAL_STEP_MATRIX =
        let LFS_SCALAR_ADD_SCALAR_MUL_MAT2 = prove
         (`!(r:A ring) (c:A) (p0:A) (Am:A^2^2).
                c IN ring_carrier r /\ p0 IN ring_carrier r /\ ring_matrix r Am
                ==> ring_matrix_add r (ring_matrix_scalar r c)
                      (ring_matrix_mul r (ring_matrix_scalar r p0) Am) =
                    ring_mat2 (ring_add r c (ring_mul r p0 (Am$1$1)))
                              (ring_add r (ring_0 r) (ring_mul r p0 (Am$1$2)))
                              (ring_add r (ring_0 r) (ring_mul r p0 (Am$2$1)))
                              (ring_add r c (ring_mul r p0 (Am$2$2)))`,
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
          REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT] THEN
          SIMP_TAC[ring_matrix_add; ring_matrix_scalar; LAMBDA_BETA; DIMINDEX_2;
                   ARITH]) in
        let LFS_CENTRAL_STEP_ALGEBRA =
          let LFS_MATRIX_ADD_MAT2 = prove
           (`!(r:A ring) (a:A) (b:A) (c:A) (d:A) (a':A) (b':A) (c':A) (d':A).
                  ring_matrix_add r (ring_mat2 a b c d) (ring_mat2 a' b' c' d')
                    =
                  ring_mat2 (ring_add r a a') (ring_add r b b')
                            (ring_add r c c') (ring_add r d d')`,
            REPEAT GEN_TAC THEN
            REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MAT2_COMPONENT]
              THEN
            SIMP_TAC[ring_matrix_add; LAMBDA_BETA; DIMINDEX_2; ARITH;
                     RING_MAT2_COMPONENT]) in
          prove
           (`!(R:D ring) (P:D) (q:D) (q1:D) (lam:D) (s0:D)
              (W:D^2^2) (Cm:D^2^2) (Cn:D^2^2) (Qm:D^2^2).
                  P IN ring_carrier R /\ q IN ring_carrier R /\
                  q1 IN ring_carrier R /\ lam IN ring_carrier R /\
                  s0 IN ring_carrier R /\
                  ring_matrix R W /\ ring_matrix R Cm /\ ring_matrix R Cn /\
                  ring_matrix R Qm /\ ring_mul R q q1 = P /\
                  (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                         ==> ring_add R
                               (ring_sub R (W$i$j) (if i = j then s0 else ring_0
                                 R))
                               (ring_mul R lam (ring_sub R (Cn$i$j) (Cm$i$j))) =
                             ring_mul R q (Qm$i$j))
                  ==> ?Ym:D^2^2.
                        ring_matrix R Ym /\
                        ring_matrix_mul R
                         (ring_matrix_add R (ring_matrix_scalar R lam)
                            (ring_matrix_mul R (ring_matrix_scalar R P) W))
                         (ring_matrix_add R (ring_matrix_1 R)
                            (ring_matrix_mul R (ring_matrix_scalar R P) Cn)) =
                        ring_matrix_add R
                         (ring_matrix_mul R
                            (ring_matrix_scalar R (ring_add R lam (ring_mul R P
                              s0)))
                            (ring_matrix_add R (ring_matrix_1 R)
                               (ring_matrix_mul R (ring_matrix_scalar R P) Cm)))
                         (ring_matrix_mul R (ring_matrix_scalar R (ring_mul R P
                           q)) Ym)`,
            REPEAT STRIP_TAC THEN
            MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
                REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o
                check (fun th -> concl th = t)))
             [`ring_matrix (R:D ring) (W:D^2^2)`; `ring_matrix (R:D ring)
               (Cm:D^2^2)`;
              `ring_matrix (R:D ring) (Cn:D^2^2)`;
              `ring_matrix (R:D ring) (Qm:D^2^2)`] THEN
            FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_1_2_2; ARITH] o
              check (fun th -> is_forall(concl th))) THEN
            SUBGOAL_THEN
             `ring_add (R:D ring) lam (ring_mul R P s0) IN ring_carrier R /\
              ring_mul R P q IN ring_carrier R /\
              ring_add R lam (ring_mul R P ((W:D^2^2)$1$1)) IN ring_carrier R /\
              ring_add R (ring_0 R) (ring_mul R P (W$1$2)) IN ring_carrier R /\
              ring_add R (ring_0 R) (ring_mul R P (W$2$1)) IN ring_carrier R /\
              ring_add R lam (ring_mul R P (W$2$2)) IN ring_carrier R /\
              ring_add R (ring_1 R) (ring_mul R P ((Cn:D^2^2)$1$1)) IN
                ring_carrier R /\
              ring_add R (ring_0 R) (ring_mul R P (Cn$1$2)) IN ring_carrier R /\
              ring_add R (ring_0 R) (ring_mul R P (Cn$2$1)) IN ring_carrier R /\
              ring_add R (ring_1 R) (ring_mul R P (Cn$2$2)) IN ring_carrier R /\
              ring_add R (ring_1 R) (ring_mul R P ((Cm:D^2^2)$1$1)) IN
                ring_carrier R /\
              ring_add R (ring_0 R) (ring_mul R P (Cm$1$2)) IN ring_carrier R /\
              ring_add R (ring_0 R) (ring_mul R P (Cm$2$1)) IN ring_carrier R /\
              ring_add R (ring_1 R) (ring_mul R P (Cm$2$2)) IN ring_carrier R /\
              (ring_add R ((Qm:D^2^2)$1$1) (ring_mul R q1
                (ring_sub R (ring_add R (ring_mul R (W$1$1) (Cn$1$1))
                                        (ring_mul R (W$1$2) (Cn$2$1)))
                            (ring_mul R s0 (Cm$1$1))))) IN ring_carrier R /\
              (ring_add R (Qm$1$2) (ring_mul R q1
                (ring_sub R (ring_add R (ring_mul R (W$1$1) (Cn$1$2))
                                        (ring_mul R (W$1$2) (Cn$2$2)))
                            (ring_mul R s0 (Cm$1$2))))) IN ring_carrier R /\
              (ring_add R (Qm$2$1) (ring_mul R q1
                (ring_sub R (ring_add R (ring_mul R (W$2$1) (Cn$1$1))
                                        (ring_mul R (W$2$2) (Cn$2$1)))
                            (ring_mul R s0 (Cm$2$1))))) IN ring_carrier R /\
              (ring_add R (Qm$2$2) (ring_mul R q1
                (ring_sub R (ring_add R (ring_mul R (W$2$1) (Cn$1$2))
                                        (ring_mul R (W$2$2) (Cn$2$2)))
                            (ring_mul R s0 (Cm$2$2))))) IN ring_carrier R`
            STRIP_ASSUME_TAC THENL
             [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
            EXISTS_TAC
             `ring_mat2
               (ring_add R ((Qm:D^2^2)$1$1) (ring_mul R q1
                 (ring_sub R (ring_add R (ring_mul R ((W:D^2^2)$1$1)
                   ((Cn:D^2^2)$1$1))
                                         (ring_mul R (W$1$2) (Cn$2$1)))
                             (ring_mul R s0 ((Cm:D^2^2)$1$1)))))
               (ring_add R (Qm$1$2) (ring_mul R q1
                 (ring_sub R (ring_add R (ring_mul R (W$1$1) (Cn$1$2))
                                         (ring_mul R (W$1$2) (Cn$2$2)))
                             (ring_mul R s0 (Cm$1$2)))))
               (ring_add R (Qm$2$1) (ring_mul R q1
                 (ring_sub R (ring_add R (ring_mul R (W$2$1) (Cn$1$1))
                                         (ring_mul R (W$2$2) (Cn$2$1)))
                             (ring_mul R s0 (Cm$2$1)))))
               (ring_add R (Qm$2$2) (ring_mul R q1
                 (ring_sub R (ring_add R (ring_mul R (W$2$1) (Cn$1$2))
                                         (ring_mul R (W$2$2) (Cn$2$2)))
                             (ring_mul R s0 (Cm$2$2)))))` THEN
            CONJ_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MAT2]; ALL_TAC] THEN
            REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1] THEN
            ASM_SIMP_TAC[LFS_SCALAR_ADD_SCALAR_MUL_MAT2; RING_1] THEN
            REWRITE_TAC[RING_MATRIX_SCALAR_AS_MAT2] THEN
            ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0] THEN
            REWRITE_TAC[LFS_MATRIX_ADD_MAT2; RING_MAT2_EQ] THEN
            REPEAT CONJ_TAC THEN RING_TAC THEN ASM_SIMP_TAC[RING_0; RING_1]) in
        let LFS_CONJ_STEP_ALGEBRA = prove
         (`!(R:D ring) (Gm:D^2^2) (Xm:D^2^2) (Gs:D^2^2) (lam1:D) (c:D)
           (Ym:D^2^2).
                Gm IN group_carrier(general_linear_group R) /\ ring_matrix R Xm
                  /\
                ring_matrix R Gs /\ ring_matrix R Ym /\
                lam1 IN ring_carrier R /\ c IN ring_carrier R /\
                ring_matrix_mul R Xm Gs =
                ring_matrix_add R (ring_matrix_mul R (ring_matrix_scalar R lam1)
                  Gm)
                                  (ring_matrix_mul R (ring_matrix_scalar R c)
                                    Ym)
                ==> ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R Gm)
                  Xm)
                      Gs =
                    ring_matrix_add R (ring_matrix_scalar R lam1)
                      (ring_matrix_mul R (ring_matrix_scalar R c)
                         (ring_matrix_mul R (ring_matrix_inv R Gm) Ym))`,
          REPEAT GEN_TAC THEN
          REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
          ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV] THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL_ADD; RING_MATRIX_MUL; RING_MATRIX_SCALAR;
                       RING_MATRIX_INV] THEN
          BINOP_TAC THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
            RING_MATRIX_SCALAR]
          THENL
           [SUBGOAL_THEN
             `ring_matrix_mul R (ring_matrix_inv R (Gm:D^2^2))
                (ring_matrix_scalar R lam1) =
              ring_matrix_mul R (ring_matrix_scalar R lam1) (ring_matrix_inv R
                Gm)`
            SUBST1_TAC THENL
             [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL
               THEN
              ASM_REWRITE_TAC[RING_MATRIX_INV];
              ALL_TAC] THEN
            ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                         RING_MATRIX_SCALAR; RING_MATRIX_MUL_LINV;
                           RING_MATRIX_MUL_RID];
            AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
            ASM_REWRITE_TAC[RING_MATRIX_INV]]) in
        prove
         (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (q:D) (lam:D) (s0:D)
            (W:D^2^2) (Cm:D^2^2) (Qm:D^2^2) (k:num).
                field L /\ ring_homomorphism(R,R) s /\ ring_homomorphism(R,L)
                  kap /\
                q IN ring_carrier R /\ s q = q /\ kap q = ring_0 L /\ 1 <= k /\
                (!x. x IN ring_carrier R /\ ~(kap x = ring_0 L) ==> ring_unit R
                  x) /\
                lam IN ring_carrier R /\ ~(kap lam = ring_0 L) /\
                s0 IN ring_carrier R /\
                ring_matrix R W /\ ring_matrix R Cm /\ ring_matrix R Qm /\
                (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                       ==> ring_add R
                             (ring_sub R (W$i$j) (if i = j then s0 else ring_0
                               R))
                             (ring_mul R lam (ring_sub R (s(Cm$i$j)) (Cm$i$j)))
                               =
                           ring_mul R q (Qm$i$j))
                ==> ?Gm lam1 W1.
                      Gm IN group_carrier(general_linear_group R) /\
                      ring_matrix_map kap Gm = ring_matrix_1 L /\
                      ring_unit R lam1 /\ ring_matrix R W1 /\
                      ring_matrix_mul R
                        (ring_matrix_mul R (ring_matrix_inv R Gm)
                          (ring_matrix_add R (ring_matrix_scalar R lam)
                            (ring_matrix_mul R
                               (ring_matrix_scalar R (ring_pow R q k)) W)))
                        (ring_matrix_map s Gm) =
                      ring_matrix_add R (ring_matrix_scalar R lam1)
                        (ring_matrix_mul R
                           (ring_matrix_scalar R (ring_pow R q (k + 1))) W1)`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `!x. x IN ring_carrier R ==> (kap:D->C) x IN ring_carrier
            L`
          ASSUME_TAC THENL
           [UNDISCH_TAC `ring_homomorphism(R:D ring,L:C ring) kap` THEN
            REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
              SIMP_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `!x. x IN ring_carrier R ==> (s:D->D) x IN ring_carrier
            R`
          ASSUME_TAC THENL
           [UNDISCH_TAC `ring_homomorphism(R:D ring,R) s` THEN
            REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
              SIMP_TAC[];
            ALL_TAC] THEN
          MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
              REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o
              check (fun th -> concl th = t)))
           [`ring_matrix (R:D ring) (W:D^2^2)`; `ring_matrix (R:D ring)
             (Cm:D^2^2)`;
            `ring_matrix (R:D ring) (Qm:D^2^2)`] THEN
          SUBGOAL_THEN `ring_matrix R (ring_matrix_map (s:D->D) (Cm:D^2^2))`
          ASSUME_TAC THENL
           [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          (* P = q^k: memberships, s P = P, kap P = 0, q q^(k-1) = P, q^(k+1) *)
          SUBGOAL_THEN `~((k:num) = 0)` ASSUME_TAC THENL
           [UNDISCH_TAC `1 <= (k:num)` THEN ARITH_TAC; ALL_TAC] THEN
          SUBGOAL_THEN `ring_pow R (q:D) k IN ring_carrier R /\
                        ring_pow R (q:D) (k - 1) IN ring_carrier R`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
          SUBGOAL_THEN `(s:D->D)(ring_pow R q k) = ring_pow R q k` ASSUME_TAC
            THENL
           [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
              (ASSUME `ring_homomorphism(R:D ring,R) s`)];
            ALL_TAC] THEN
          SUBGOAL_THEN `(kap:D->C)(ring_pow R q k) = ring_0 L` ASSUME_TAC THENL
           [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
              (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
                RING_POW_ZERO];
            ALL_TAC] THEN
          SUBGOAL_THEN `ring_mul R (q:D) (ring_pow R q (k - 1)) = ring_pow R q
            k`
          ASSUME_TAC THENL
           [SUBGOAL_THEN `(k:num) = SUC(k - 1)`
             (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
             [UNDISCH_TAC `1 <= (k:num)` THEN ARITH_TAC; REWRITE_TAC[ring_pow]];
            ALL_TAC] THEN
          SUBGOAL_THEN `ring_pow R (q:D) (k + 1) = ring_mul R (ring_pow R q k)
            q`
          ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1]; ALL_TAC]
            THEN
          SUBGOAL_THEN
           `ring_mul R (ring_pow R (q:D) k) ((Cm:D^2^2)$1$1) IN ring_carrier R
             /\
            ring_mul R (ring_pow R q k) (Cm$1$2) IN ring_carrier R /\
            ring_mul R (ring_pow R q k) (Cm$2$1) IN ring_carrier R /\
            ring_mul R (ring_pow R q k) (Cm$2$2) IN ring_carrier R /\
            ring_mul R (ring_pow R q k) (s0:D) IN ring_carrier R /\
            ring_add R lam (ring_mul R (ring_pow R q k) s0) IN ring_carrier R /\
            ring_mul R (ring_pow R q k) q IN ring_carrier R`
          STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
            ALL_TAC] THEN
          (* (f) Gm = I + P Cm: residue I, s(Gm) = I + P s(Cm), Gm in GL R *)
          SUBGOAL_THEN
           `ring_matrix_map (kap:D->C)
              (ring_matrix_add R (ring_matrix_1 R)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D) k))
                   (Cm:D^2^2))) = ring_matrix_1 L`
          ASSUME_TAC THENL
           [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1] THEN
            ASM_SIMP_TAC[LFS_SCALAR_ADD_SCALAR_MUL_MAT2; RING_1] THEN
            REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_SCALAR_1;
                        RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
            ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO; RING_ADD_RZERO;
              RING_ADD_LZERO;
              MATCH_MP RING_HOMOMORPHISM_ADD
               (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
              MATCH_MP RING_HOMOMORPHISM_MUL
               (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
              MATCH_MP RING_HOMOMORPHISM_0
               (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
              MATCH_MP RING_HOMOMORPHISM_1
               (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_map (s:D->D)
              (ring_matrix_add R (ring_matrix_1 R)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D) k))
                   (Cm:D^2^2))) =
            ring_matrix_add R (ring_matrix_1 R)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
                 (ring_matrix_map s Cm))`
          ASSUME_TAC THENL
           [REWRITE_TAC[GSYM RING_MATRIX_SCALAR_1] THEN
            ASM_SIMP_TAC[LFS_SCALAR_ADD_SCALAR_MUL_MAT2; RING_1] THEN
            REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
            SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
            ASM_SIMP_TAC[RING_0; RING_1;
              MATCH_MP RING_HOMOMORPHISM_ADD
               (ASSUME `ring_homomorphism(R:D ring,R) s`);
              MATCH_MP RING_HOMOMORPHISM_MUL
               (ASSUME `ring_homomorphism(R:D ring,R) s`);
              MATCH_MP RING_HOMOMORPHISM_0
               (ASSUME `ring_homomorphism(R:D ring,R) s`);
              MATCH_MP RING_HOMOMORPHISM_1
               (ASSUME `ring_homomorphism(R:D ring,R) s`)];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix R
              (ring_matrix_add R (ring_matrix_1 R)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D) k))
                   (Cm:D^2^2)))`
          ASSUME_TAC THENL
           [MATCH_MP_TAC RING_MATRIX_ADD THEN
            REWRITE_TAC[RING_MATRIX_1; RING_MATRIX_MUL];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_add R (ring_matrix_1 R)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D) k))
                 (Cm:D^2^2)) IN group_carrier(general_linear_group R)`
          ASSUME_TAC THENL
           [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
            CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
            FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[RING_MATRIX_DET] THEN
            MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`;
              `ring_matrix_add R (ring_matrix_1 R)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D) k))
                    (Cm:D^2^2))`] RING_MATRIX_DET_MAP) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            REWRITE_TAC[RING_MATRIX_DET_1] THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_unit R (ring_add R lam (ring_mul R (ring_pow R (q:D) k) s0))`
          ASSUME_TAC THENL
           [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
            ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO;
              MATCH_MP RING_HOMOMORPHISM_ADD
               (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
              MATCH_MP RING_HOMOMORPHISM_MUL
               (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
            ALL_TAC] THEN
          (* (h) y10 with Cn = s(Cm), q1 = q^(k-1); then c5h *)
          MP_TAC(ISPECL [`R:D ring`; `ring_pow R (q:D) k`; `q:D`;
                         `ring_pow R (q:D) (k - 1)`; `lam:D`; `s0:D`; `W:D^2^2`;
                         `Cm:D^2^2`; `ring_matrix_map (s:D->D) (Cm:D^2^2)`;
                         `Qm:D^2^2`] LFS_CENTRAL_STEP_ALGEBRA) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
            REPEAT STRIP_TAC THEN
            SUBGOAL_THEN `(ring_matrix_map (s:D->D) (Cm:D^2^2))$i$j = s(Cm$i$j)`
            SUBST1_TAC THENL
             [MATCH_MP_TAC RING_MATRIX_MAP_COMPONENT THEN
              ASM_REWRITE_TAC[DIMINDEX_2];
              ALL_TAC] THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
            DISCH_THEN(X_CHOOSE_THEN `Ym:D^2^2` STRIP_ASSUME_TAC)] THEN
          MAP_EVERY EXISTS_TAC
           [`ring_matrix_add R (ring_matrix_1 R)
               (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D) k))
                  (Cm:D^2^2))`;
            `ring_add R lam (ring_mul R (ring_pow R (q:D) k) s0)`;
            `ring_matrix_mul R
               (ring_matrix_inv R
                 (ring_matrix_add R (ring_matrix_1 R)
                   (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R (q:D)
                     k))
                      (Cm:D^2^2)))) (Ym:D^2^2)`] THEN
          ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
          MATCH_MP_TAC LFS_CONJ_STEP_ALGEBRA THEN
          REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL;
                       RING_MATRIX_1]) in
      prove
       (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (lam:D) (m:D)
          (W:D^2^2) (Zz:D^2^2) (t:C) (n:num) (k:num) (d:num).
              integral_domain R /\ field L /\
              q IN ring_carrier R /\ ~(q = ring_0 R) /\
              ring_homomorphism(R,R) s /\ s q = q /\
              ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
              (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R q
                x) /\
              (!x. x IN ring_carrier R /\ ~(kap x = ring_0 L) ==> ring_unit R x)
                /\
              (!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ kap x = y)
                /\
              ring_homomorphism(L,L) f /\
              (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
              (!x. x IN ring_carrier L ==> ITER n f x = x) /\
              t IN ring_carrier L /\
              ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
              1 <= k /\ k + 1 <= d /\
              m IN ring_carrier R /\ ring_unit R lam /\
              ring_matrix R W /\ ring_matrix R Zz /\
              sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n
                (ring_matrix_add R (ring_matrix_scalar R lam)
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k)) W))
                    =
              ring_matrix_add R (ring_matrix_scalar R m)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Zz)
              ==> ?Gm lam1 W1.
                    Gm IN group_carrier(general_linear_group R) /\
                    ring_matrix_map kap Gm = ring_matrix_1 L /\
                    ring_unit R lam1 /\ ring_matrix R W1 /\
                    ring_matrix_mul R
                      (ring_matrix_mul R (ring_matrix_inv R Gm)
                        (ring_matrix_add R (ring_matrix_scalar R lam)
                          (ring_matrix_mul R
                             (ring_matrix_scalar R (ring_pow R q k)) W)))
                      (ring_matrix_map s Gm) =
                    ring_matrix_add R (ring_matrix_scalar R lam1)
                      (ring_matrix_mul R
                         (ring_matrix_scalar R (ring_pow R q (k + 1))) W1)`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(lam:D) IN ring_carrier R` ASSUME_TAC THENL
         [UNDISCH_TAC `ring_unit R (lam:D)` THEN SIMP_TAC[ring_unit]; ALL_TAC]
           THEN
        SUBGOAL_THEN `~((kap:D->C) lam = ring_0 L)` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `lam:D`]
            RING_UNIT_HOMOMORPHIC_IMAGE) THEN
          ASM_SIMP_TAC[FIELD_UNIT];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`; `f:C->C`;
                       `q:D`; `lam:D`; `m:D`; `W:D^2^2`; `Zz:D^2^2`; `t:C`;
                       `n:num`; `k:num`; `d:num`] LFS_CENTRAL_RESIDUE_SOLVE)
                         THEN
        ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
          THEN
        DISCH_THEN(X_CHOOSE_THEN `Cm:D^2^2` (X_CHOOSE_THEN `s0:D`
          (X_CHOOSE_THEN `Qm:D^2^2` STRIP_ASSUME_TAC))) THEN
        MATCH_MP_TAC LFS_CENTRAL_STEP_MATRIX THEN
        MAP_EVERY EXISTS_TAC [`s0:D`; `Cm:D^2^2`; `Qm:D^2^2`] THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
    let LFS_RESIDUE_SCALAR_LIFT = prove
     (`!(R:D ring) (L:C ring) (kap:D->C) (q:D) (lam:D) (Xm:D^N^N).
            ring_homomorphism(R,L) kap /\
            (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R q x)
              /\
            q IN ring_carrier R /\ lam IN ring_carrier R /\ ring_matrix R Xm /\
            ring_matrix_map kap Xm = ring_matrix_scalar L (kap lam)
            ==> ?Wm. ring_matrix R Wm /\
                     Xm = ring_matrix_add R (ring_matrix_scalar R lam)
                            (ring_matrix_mul R (ring_matrix_scalar R q) Wm)`,
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "dv") STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(kap:D->C) lam IN ring_carrier L` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(R:D ring,L:C ring) kap` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
              ==> ?y. y IN ring_carrier R /\
                      (Xm:D^N^N)$i$j =
                      ring_add R (if i = j then lam else ring_0 R)
                        (ring_mul R q y)`
      (X_CHOOSE_THEN `Wf:num->num->D` (LABEL_TAC "Wf") o
       REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `(Xm:D^N^N)$i$j IN ring_carrier R` ASSUME_TAC THENL
         [UNDISCH_TAC `ring_matrix R (Xm:D^N^N)` THEN REWRITE_TAC[ring_matrix]
           THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(if (i:num) = j then (lam:D) else ring_0 R) IN
          ring_carrier R`
        ASSUME_TAC THENL
         [COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(kap:D->C)((Xm:D^N^N)$i$j) = if (i:num) = j then kap lam else ring_0
           L`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL [`kap:D->C`; `Xm:D^N^N`; `i:num`; `j:num`]
            RING_MATRIX_MAP_COMPONENT) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          MATCH_MP_TAC RING_MATRIX_SCALAR_COMPONENT THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_divides R q (ring_sub R ((Xm:D^N^N)$i$j)
                             (if (i:num) = j then (lam:D) else ring_0 R))`
        MP_TAC THENL
         [USE_THEN "dv" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
            (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)] THEN
          COND_CASES_TAC THEN
          ASM_SIMP_TAC[RING_SUB_REFL; RING_0; MATCH_MP RING_HOMOMORPHISM_0
            (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
          ALL_TAC] THEN
        REWRITE_TAC[ring_divides] THEN
        DISCH_THEN(X_CHOOSE_THEN `y:D` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) o
          CONJUNCT2 o CONJUNCT2) THEN
        ASM_SIMP_TAC[RING_EQ_SUB_RADD; RING_MUL] THEN DISCH_TAC THEN
        EXISTS_TAC `y:D` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix R ((lambda i j. (Wf:num->num->D) i j):D^N^N)`
      ASSUME_TAC THENL
       [REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
        REPEAT STRIP_TAC THEN
        USE_THEN "Wf" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
        ALL_TAC] THEN
      EXISTS_TAC `(lambda i j. (Wf:num->num->D) i j):D^N^N` THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR] THEN
      REWRITE_TAC[CART_EQ; ring_matrix_add] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC
        THEN
      ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_SCALAR_COMPONENT]) in
    prove
     (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (m:D)
        (dl:D^2^2) (Ym:D^2^2) (H1:D^2^2) (lam0:D) (t:C) (n:num) (d:num).
            integral_domain R /\ field L /\
            q IN ring_carrier R /\ ~(q = ring_0 R) /\
            ring_homomorphism(R,R) s /\ s q = q /\
            (!x. x IN ring_carrier R ==> ITER n s x = x) /\
            ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
            (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R q x)
              /\
            (!x. x IN ring_carrier R /\ ~(kap x = ring_0 L) ==> ring_unit R x)
              /\
            (!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ kap x = y)
              /\
            ring_homomorphism(L,L) f /\
            (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
            (!x. x IN ring_carrier L ==> ITER n f x = x) /\
            t IN ring_carrier L /\
            ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
            m IN ring_carrier R /\ ring_matrix R Ym /\
            dl IN group_carrier(general_linear_group R) /\
            sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n dl =
            ring_matrix_add R (ring_matrix_scalar R m)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Ym) /\
            H1 IN group_carrier(general_linear_group R) /\ ring_unit R lam0 /\
            ring_matrix_map kap
              (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R H1) dl)
                (ring_matrix_map s H1)) =
            ring_matrix_scalar L (kap lam0)
            ==> !k. 1 <= k /\ k <= d
                    ==> ?Hm lam Wk.
                          Hm IN group_carrier(general_linear_group R) /\
                          ring_matrix_map kap Hm = ring_matrix_map kap H1 /\
                          ring_unit R lam /\ ring_matrix R Wk /\
                          ring_matrix_mul R
                            (ring_matrix_mul R (ring_matrix_inv R Hm) dl)
                            (ring_matrix_map s Hm) =
                          ring_matrix_add R (ring_matrix_scalar R lam)
                            (ring_matrix_mul R
                               (ring_matrix_scalar R (ring_pow R q k)) Wk)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      (* the depth-1 start *)
      SUBGOAL_THEN
       `?W0. ring_matrix R W0 /\
             ring_matrix_mul R
               (ring_matrix_mul R (ring_matrix_inv R (H1:D^2^2)) (dl:D^2^2))
               (ring_matrix_map (s:D->D) H1) =
             ring_matrix_add R (ring_matrix_scalar R lam0)
               (ring_matrix_mul R (ring_matrix_scalar R q) (W0:D^2^2))`
      (X_CHOOSE_THEN `W0:D^2^2` STRIP_ASSUME_TAC) THENL
       [MATCH_MP_TAC LFS_RESIDUE_SCALAR_LIFT THEN
        MAP_EVERY EXISTS_TAC [`L:C ring`; `kap:D->C`] THEN
        ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
          ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix R (dl:D^2^2) /\ ring_matrix R (H1:D^2^2)`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(dl:D^2^2) IN group_carrier(general_linear_group R)`;
          `(H1:D^2^2) IN group_carrier(general_linear_group R)`] THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
       [REWRITE_TAC[ARITH_RULE `~(1 <= (0:num))`]; ALL_TAC] THEN
      X_GEN_TAC `k:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN STRIP_TAC THEN
      ASM_CASES_TAC `(k:num) = 0` THENL
       [(* k + 1 = 1: the start *)
        UNDISCH_TAC `(k:num) = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
        MAP_EVERY EXISTS_TAC [`H1:D^2^2`; `lam0:D`; `W0:D^2^2`] THEN
        REWRITE_TAC[GSYM ONE] THEN ASM_SIMP_TAC[RING_POW_1];
        ALL_TAC] THEN
      (* the step k -> k + 1 *)
      SUBGOAL_THEN `1 <= k /\ (k:num) <= d /\ k + 1 <= d` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~((k:num) = 0)`; `SUC k <= d`] THEN ARITH_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "ih" (MP_TAC o C MP
        (CONJ (ASSUME `1 <= (k:num)`) (ASSUME `(k:num) <= d`))) THEN
      DISCH_THEN(X_CHOOSE_THEN `Hm:D^2^2` (X_CHOOSE_THEN `lam:D`
        (X_CHOOSE_THEN `Wk:D^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 (LABEL_TAC "res") (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cen")))))))) THEN
      SUBGOAL_THEN `ring_matrix R (Hm:D^2^2)` ASSUME_TAC THENL
       [UNDISCH_TAC `(Hm:D^2^2) IN group_carrier(general_linear_group R)` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix R (ring_matrix_map (s:D->D) (Hm:D^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      (* the norm of the conjugate *)
      SUBGOAL_THEN
       `sigma_norm_pow (general_linear_group R) (ring_matrix_map (s:D->D)) n
          (ring_matrix_add R (ring_matrix_scalar R lam)
             (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
                (Wk:D^2^2))) =
        ring_matrix_add R (ring_matrix_scalar R m)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d))
             (ring_matrix_mul R
                (ring_matrix_mul R (ring_matrix_inv R Hm) (Ym:D^2^2)) Hm))`
      ASSUME_TAC THENL
       [USE_THEN "cen" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC SIGMA_NORM_POW_SIGMA_CONJ_SCALAR_ADD THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`; `f:C->C`; `q:D`; `lam:D`;
        `m:D`; `Wk:D^2^2`;
        `ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R Hm) Ym)
           (Hm:D^2^2)`;
        `t:C`; `n:num`; `k:num`; `d:num`] LFS_CENTRAL_STEP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Gm:D^2^2` (X_CHOOSE_THEN `lam1:D`
        (X_CHOOSE_THEN `W1:D^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c5e")))))))) THEN
      SUBGOAL_THEN `ring_matrix R (Gm:D^2^2)` ASSUME_TAC THENL
       [UNDISCH_TAC `(Gm:D^2^2) IN group_carrier(general_linear_group R)` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix R (ring_matrix_map (s:D->D) (Gm:D^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`ring_matrix_mul R (Hm:D^2^2) (Gm:D^2^2)`; `lam1:D`; `W1:D^2^2`] THEN
      REWRITE_TAC[ADD1] THEN REPEAT CONJ_TAC THENL
       [(* the product is in GL R *)
        ONCE_REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
        MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        (* its residue: map kap (Hm Gm) = map kap Hm = map kap H1 *)
        MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `Hm:D^2^2`;
          `Gm:D^2^2`]
          RING_MATRIX_MAP_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC RING_MATRIX_MUL_RID THEN
        MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        (* (Hm Gm)^-1 dl s(Hm Gm) = Gm^-1 (Hm^-1 dl s(Hm)) s(Gm) *)
        SUBGOAL_THEN
         `ring_matrix_inv R (ring_matrix_mul R Hm Gm) =
          ring_matrix_mul R (ring_matrix_inv R Gm) (ring_matrix_inv R
            (Hm:D^2^2))`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`general_linear_group (R:D ring):(D^2^2)group`;
                         `Hm:D^2^2`; `Gm:D^2^2`] GROUP_INV_MUL) THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:D ring`; `R:D ring`; `s:D->D`; `Hm:D^2^2`; `Gm:D^2^2`]
          RING_MATRIX_MAP_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        USE_THEN "c5e" (SUBST1_TAC o SYM) THEN
        USE_THEN "cen" (SUBST1_TAC o SYM) THEN
        SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
          ASSUME `ring_matrix R (dl:D^2^2)`;
          ASSUME `ring_matrix R (ring_matrix_map (s:D->D) (Hm:D^2^2))`;
          ASSUME `ring_matrix R (ring_matrix_map (s:D->D) (Gm:D^2^2))`]]) in
  let LFS_RESIDUE_DEPTH_ONE =
    let LFS_UNIT_LIFT = prove
     (`!(r:A ring) (r':B ring) (f:A->B) (l:B).
            ring_homomorphism(r,r') f /\
            IMAGE f (ring_carrier r) = ring_carrier r' /\
            (!x. x IN ring_carrier r /\ ring_unit r' (f x) ==> ring_unit r x) /\
            ring_unit r' l
            ==> ?u. ring_unit r u /\ f u = l`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `?x. x IN ring_carrier r /\ (f:A->B) x = l`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `IMAGE (f:A->B) (ring_carrier r) = ring_carrier r'` THEN
        REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `l:B`) THEN
        SUBGOAL_THEN `(l:B) IN ring_carrier r'` (fun th -> REWRITE_TAC[th])
          THENL
         [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; MESON_TAC[]];
        EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]) in
    let LFS_RESIDUE_NORM_SCALAR = prove
     (`!(R:A ring) (L:C ring) (kap:A->C) (s:A->A) (f:C->C) (n:num) (nu:A) (c:A)
        (W:A^2^2) (D:A^2^2).
            ring_homomorphism(R,L) kap /\ ring_homomorphism(R,R) s /\
            (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
            nu IN ring_carrier R /\ c IN ring_carrier R /\ kap c = ring_0 L /\
            ring_matrix R W /\ D IN group_carrier(general_linear_group R) /\
            sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n D =
            ring_matrix_add R (ring_matrix_scalar R nu)
              (ring_matrix_mul R (ring_matrix_scalar R c) W)
            ==> sigma_norm_pow (general_linear_group L) (ring_matrix_map f) n
                  (ring_matrix_map kap D) =
                ring_matrix_scalar L (kap nu)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_homomorphism (general_linear_group R:(A^2^2)group,
                            general_linear_group R) (ring_matrix_map (s:A->A))
                              /\
        group_homomorphism (general_linear_group R:(A^2^2)group,
                            general_linear_group (L:C ring))
                           (ring_matrix_map (kap:A->C))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y:A^2^2. y IN group_carrier(general_linear_group R)
                  ==> ring_matrix_map (s:A->A) y IN
                      group_carrier(general_linear_group R)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `group_homomorphism (general_linear_group R:(A^2^2)group,
                              general_linear_group R) (ring_matrix_map
                                (s:A->A))`
        THEN SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (kap:A->C)
          (sigma_norm_pow (general_linear_group R) (ring_matrix_map (s:A->A)) n
             (D:A^2^2)) =
        sigma_norm_pow (general_linear_group L) (ring_matrix_map (f:C->C)) n
          (ring_matrix_map kap D)`
      (SUBST1_TAC o SYM) THENL
       [MATCH_MP_TAC SIGMA_NORM_POW_HOM THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `y:A^2^2` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
        TRANS_TAC EQ_TRANS
         `ring_matrix_map (\z:A. (f:C->C)((kap:A->C) z)) (y:A^2^2)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
          EXISTS_TAC `R:A ring` THEN ASM_SIMP_TAC[];
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE
            THEN
          EXISTS_TAC `R:A ring` THEN ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ISPECL [`R:A ring`; `L:C ring`; `kap:A->C`]
                     RING_MATRIX_MAP_SCALAR_ADD;
                   ISPECL [`R:A ring`; `L:C ring`; `kap:A->C`]
                     RING_MATRIX_MAP_MUL;
                   ISPECL [`R:A ring`; `L:C ring`; `kap:A->C`]
                     RING_MATRIX_MAP_SCALAR;
                   RING_MATRIX_MUL; RING_MATRIX_SCALAR] THEN
      SUBGOAL_THEN `ring_matrix L (ring_matrix_map (kap:A->C) (W:A^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:A ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(kap:A->C) nu IN ring_carrier L` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(R:A ring,L:C ring) kap` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_0] THEN
      FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ring_matrix] o check
       (fun th -> concl th = `ring_matrix L (ring_matrix_map (kap:A->C)
                                             (W:A^2^2))`)) THEN
      ASM_SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_add; RING_MUL_LZERO;
                   RING_MATRIX_SCALAR_COMPONENT] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_ADD_RZERO; RING_0]) in
    prove
     (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (n:num)
        (d0:D^2^2) (nu:D) (c:D) (W:D^2^2) (l:C).
            field L /\ ring_homomorphism(R,L) kap /\
            ring_homomorphism(R,R) s /\ ring_homomorphism(L,L) f /\
            (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
            IMAGE kap (ring_carrier R) = ring_carrier L /\
            (!x. x IN ring_carrier R /\ ring_unit L (kap x) ==> ring_unit R x)
              /\
            0 < n /\ (!x. x IN ring_carrier L ==> ITER n f x = x) /\
            (!i k. i < n /\ k < n /\
                   (!x. x IN ring_carrier L ==> ITER i f x = ITER k f x)
                   ==> i = k) /\
            d0 IN group_carrier(general_linear_group R) /\
            nu IN ring_carrier R /\ c IN ring_carrier R /\ kap c = ring_0 L /\
            ring_matrix R W /\
            sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n d0 =
            ring_matrix_add R (ring_matrix_scalar R nu)
              (ring_matrix_mul R (ring_matrix_scalar R c) W) /\
            l IN ring_carrier L /\ ~(l = ring_0 L) /\
            ring_product L {i | i < n} (\i. ITER i f l) = kap nu
            ==> ?(H1:D^2^2) (lam0:D).
                  H1 IN group_carrier(general_linear_group R) /\
                  ring_unit R lam0 /\ kap lam0 = l /\
                  ring_matrix_mul L (ring_matrix_map kap d0)
                    (ring_matrix_map f (ring_matrix_map kap H1)) =
                  ring_matrix_mul L (ring_matrix_scalar L (kap lam0))
                    (ring_matrix_map kap H1) /\
                  ring_matrix_map kap
                    (ring_matrix_mul R
                      (ring_matrix_mul R (ring_matrix_inv R H1) d0)
                      (ring_matrix_map s H1)) =
                  ring_matrix_scalar L (kap lam0)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix R (d0:D^2^2)` ASSUME_TAC THENL
       [UNDISCH_TAC `(d0:D^2^2) IN group_carrier(general_linear_group R)` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix L (ring_matrix_map (kap:D->C) (d0:D^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit L (l:C)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`; `f:C->C`;
                     `n:num`; `nu:D`; `c:D`; `W:D^2^2`; `d0:D^2^2`]
        LFS_RESIDUE_NORM_SCALAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`;
                     `ring_matrix_map (kap:D->C) (d0:D^2^2)`; `l:C`]
        HILBERT_90_SIGMA_NORM_POW_SCALAR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `M:C^2^2` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `M:C^2^2`]
        RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `H1:D^2^2` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `l:C`]
        LFS_UNIT_LIFT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `lam0:D` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`H1:D^2^2`; `lam0:D`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`; `f:C->C`;
                     `d0:D^2^2`; `H1:D^2^2`; `l:C`]
        RING_MATRIX_MAP_SIGMA_CONJ_SCALAR) THEN
      ASM_REWRITE_TAC[]) in
  let LFS_RESIDUE_CONJ_FIXED =
    let LFS_MAP_CONJ_FIXED =
      let LFS_MATRIX_LCANCEL = prove
       (`!(L:A ring) (P:A^N^N) (Q1:A^M^N) (Q2:A^M^N).
              ring_matrix L P /\ ring_unit L (ring_matrix_det L P) /\
              ring_matrix L Q1 /\ ring_matrix L Q2 /\
              ring_matrix_mul L P Q1 = ring_matrix_mul L P Q2
              ==> Q1 = Q2`,
        REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM
         `(ring_matrix_mul L (ring_matrix_inv L (P:A^N^N))):A^M^N->A^M^N`) THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
          RING_MATRIX_MUL_LINV;
                     RING_MATRIX_MUL_LID]) in
      prove
       (`!(L:C ring) (f:C->C) (D:C^2^2) (M:C^2^2) (U:C^2^2) (l:C).
              field L /\ ring_homomorphism(L,L) f /\
              ring_matrix L D /\ M IN group_carrier(general_linear_group L) /\
              ring_matrix L U /\ ring_matrix_map f U = U /\
              l IN ring_carrier L /\ ~(l = ring_0 L) /\
              ring_matrix_mul L D (ring_matrix_map f M) =
              ring_matrix_mul L (ring_matrix_scalar L l) M /\
              ring_matrix_mul L D U = ring_matrix_mul L U D
              ==> ring_matrix_map f
                    (ring_matrix_mul L (ring_matrix_mul L (ring_matrix_inv L M)
                      U)
                       M) =
                  ring_matrix_mul L (ring_matrix_mul L (ring_matrix_inv L M) U)
                    M`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `ring_matrix L (M:C^2^2) /\ ring_unit L (ring_matrix_det L
          M)`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `(M:C^2^2) IN group_carrier(general_linear_group L)` THEN
          REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_map (f:C->C) (ring_matrix_inv L (M:C^2^2)) =
          ring_matrix_inv L (ring_matrix_map f M) /\
          ring_matrix L (ring_matrix_map f M) /\
          ring_unit L (ring_matrix_det L (ring_matrix_map f M))`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(ISPECL [`L:C ring`; `L:C ring`; `f:C->C`; `M:C^2^2`]
            RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]
            THEN
          SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit L (l:C)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix L (ring_matrix_scalar L (l:C):C^2^2) /\
          ring_unit L (ring_matrix_det L (ring_matrix_scalar L l:C^2^2))`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(ISPECL [`L:C ring`; `l:C`]
            (INST_TYPE [`:2`,`:N`] RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP))
              THEN
          ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]
            THEN
          SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[ISPECL [`L:C ring`; `L:C ring`; `f:C->C`]
          RING_MATRIX_MAP_MUL;
                     RING_MATRIX_MUL; RING_MATRIX_INV] THEN
        SUBGOAL_THEN
         `D = ring_matrix_mul L (ring_matrix_scalar L l)
                (ring_matrix_mul L (M:C^2^2)
                   (ring_matrix_inv L (ring_matrix_map (f:C->C) M)))`
        ASSUME_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o C AP_THM
            `ring_matrix_inv L (ring_matrix_map (f:C->C) (M:C^2^2))` o
            AP_TERM `ring_matrix_mul (L:C ring):C^2^2->C^2^2->C^2^2` o check
            (fun th -> concl th =
              `ring_matrix_mul L (D:C^2^2) (ring_matrix_map (f:C->C) (M:C^2^2))
                =
               ring_matrix_mul L (ring_matrix_scalar L (l:C)) M`)) THEN
          ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                       RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID];
          ALL_TAC] THEN
        FIRST_X_ASSUM(K ALL_TAC o check
         (fun th -> concl th =
           `ring_matrix_mul L (D:C^2^2) (ring_matrix_map (f:C->C) (M:C^2^2)) =
            ring_matrix_mul L (ring_matrix_scalar L (l:C)) M`)) THEN
        SUBGOAL_THEN
         `ring_matrix_mul L (ring_matrix_mul L (M:C^2^2)
            (ring_matrix_inv L (ring_matrix_map (f:C->C) M))) (U:C^2^2) =
          ring_matrix_mul L U (ring_matrix_mul L M
            (ring_matrix_inv L (ring_matrix_map f M)))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC LFS_MATRIX_LCANCEL THEN
          MAP_EVERY EXISTS_TAC [`L:C ring`; `ring_matrix_scalar L (l:C):C^2^2`]
            THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV] THEN
          MP_TAC(ISPECL [`L:C ring`; `l:C`; `U:C^2^2`]
            RING_MATRIX_SCALAR_CENTRAL) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          UNDISCH_TAC `ring_matrix_mul L (D:C^2^2) U = ring_matrix_mul L U D`
            THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!Q:C^2^2. ring_matrix L Q
                    ==> ring_matrix_mul L
                          (ring_matrix_mul L Q
                             (ring_matrix_inv L
                                (ring_matrix_map (f:C->C) (M:C^2^2))))
                          (ring_matrix_map f M) = Q`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                       RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_RID];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_mul L (M:C^2^2)
            (ring_matrix_mul L
               (ring_matrix_mul L
                  (ring_matrix_inv L (ring_matrix_map (f:C->C) M)) (U:C^2^2))
               (ring_matrix_map f M)) =
          ring_matrix_mul L U M`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV];
          ALL_TAC] THEN
        MATCH_MP_TAC LFS_MATRIX_LCANCEL THEN
        MAP_EVERY EXISTS_TAC [`L:C ring`; `M:C^2^2`] THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL; RING_MATRIX_INV] THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL; RING_MATRIX_INV;
                     RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_LID]) in
    prove
     (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (d0:D^2^2)
        (Hm:D^2^2) (W:D^2^2) (l:C).
            field L /\ ring_homomorphism(R,L) kap /\
            ring_homomorphism(R,R) s /\ ring_homomorphism(L,L) f /\
            (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
            d0 IN group_carrier(general_linear_group R) /\
            Hm IN group_carrier(general_linear_group R) /\
            ring_matrix R W /\ ring_matrix_map s W = W /\
            ring_matrix_mul R d0 W = ring_matrix_mul R W d0 /\
            l IN ring_carrier L /\ ~(l = ring_0 L) /\
            ring_matrix_mul L (ring_matrix_map kap d0)
              (ring_matrix_map f (ring_matrix_map kap Hm)) =
            ring_matrix_mul L (ring_matrix_scalar L l) (ring_matrix_map kap Hm)
            ==> ring_matrix_map kap
                  (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R Hm)
                    W)
                     Hm) =
                ring_matrix_mul L
                  (ring_matrix_mul L (ring_matrix_inv L (ring_matrix_map kap
                    Hm))
                     (ring_matrix_map kap W))
                  (ring_matrix_map kap Hm) /\
                ring_matrix_map f
                  (ring_matrix_map kap
                    (ring_matrix_mul R
                      (ring_matrix_mul R (ring_matrix_inv R Hm) W) Hm)) =
                ring_matrix_map kap
                  (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R Hm)
                    W)
                     Hm)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_matrix R (d0:D^2^2) /\ ring_matrix R (Hm:D^2^2)`
      STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(d0:D^2^2) IN group_carrier(general_linear_group R)`;
          `(Hm:D^2^2) IN group_carrier(general_linear_group R)`] THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix L (ring_matrix_map (kap:D->C) (d0:D^2^2)) /\
        ring_matrix L (ring_matrix_map (kap:D->C) (W:D^2^2))`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring`
         THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `Hm:D^2^2`]
        RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_map (kap:D->C)
          (ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R Hm) W)
             (Hm:D^2^2)) =
        ring_matrix_mul L
          (ring_matrix_mul L (ring_matrix_inv L (ring_matrix_map kap Hm))
             (ring_matrix_map kap W))
          (ring_matrix_map kap Hm)`
      (LABEL_TAC "z1") THENL
       [ASM_SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
          RING_MATRIX_MUL; RING_MATRIX_INV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (f:C->C) (ring_matrix_map (kap:D->C) (W:D^2^2)) =
        ring_matrix_map kap W`
      ASSUME_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_matrix_map (\x:D. (f:C->C)((kap:D->C) x)) (W:D^2^2)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
          EXISTS_TAC `R:D ring` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
          GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
            [SYM(ASSUME `ring_matrix_map (s:D->D) W = (W:D^2^2)`)] THEN
          CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
          EXISTS_TAC `R:D ring` THEN BETA_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul L (ring_matrix_map (kap:D->C) (d0:D^2^2))
          (ring_matrix_map kap (W:D^2^2)) =
        ring_matrix_mul L (ring_matrix_map kap W) (ring_matrix_map kap d0)`
      ASSUME_TAC THENL
       [MP_TAC(AP_TERM `ring_matrix_map (kap:D->C):D^2^2->C^2^2`
          (ASSUME `ring_matrix_mul R (d0:D^2^2) W = ring_matrix_mul R W d0`))
            THEN
        SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
          ASSUME `ring_matrix R (d0:D^2^2)`; ASSUME `ring_matrix R (W:D^2^2)`];
        ALL_TAC] THEN
      USE_THEN "z1" (fun th -> REWRITE_TAC[th]) THEN
      MATCH_MP_TAC LFS_MAP_CONJ_FIXED THEN
      MAP_EVERY EXISTS_TAC [`ring_matrix_map (kap:D->C) (d0:D^2^2)`; `l:C`] THEN
      ASM_REWRITE_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B)
      (e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)) (d:num) (n:num)
      (gm:B^2^2) (ug:B) (Yg:B^2^2) (d0:D^2^2).
          DVR R /\ field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          ring_irreducible R p /\ ring_irreducible R' (j' p) /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
               ==> x IN IMAGE h (ring_carrier R)) /\
          (!z. ring_unit K' z
               ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                         z = ring_mul K' (j w) (h' u)) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < d /\
          (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\ 0 < n /\
          (!x. x IN ring_carrier R' /\
               ~(ring_coset R' (ideal_generated R' {j' p}) x =
                 ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
               ==> ring_unit R' x) /\
          ring_homomorphism(quotient_ring R (ideal_generated R {p}),
                            quotient_ring R' (ideal_generated R' {j' p})) e /\
          (!r. r IN ring_carrier R
               ==> e(ring_coset R (ideal_generated R {p}) r) =
                   ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
          ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
                            quotient_ring R' (ideal_generated R' {j' p})) f /\
          (!r. r IN ring_carrier R'
               ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                   ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
          (!x. x IN ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))
               ==> ITER n f x = x) /\
          (!i k. i < n /\ k < n /\
                 (!x. x IN ring_carrier
                             (quotient_ring R' (ideal_generated R' {j' p}))
                      ==> ITER i f x = ITER k f x)
                 ==> i = k) /\
          (!m. m IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
               ~(m = ring_0(quotient_ring R (ideal_generated R {p})))
               ==> ?l. l IN ring_carrier
                              (quotient_ring R' (ideal_generated R' {j' p})) /\
                       ~(l = ring_0
                               (quotient_ring R' (ideal_generated R' {j' p})))
                                 /\
                       ring_product
                         (quotient_ring R' (ideal_generated R' {j' p}))
                         {i | i < n} (\i. ITER i f l) = e m) /\
          gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
          ring_matrix R Yg /\
          gm = ring_matrix_add R (ring_matrix_scalar R ug)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                   /\
          (!(t:B->bool) (v:(B->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
              ring_vector (quotient_ring R (ideal_generated R {p})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {p}))) /\
          d0 IN group_carrier(general_linear_group R') /\
          sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n d0 =
          ring_matrix_map j' gm
          ==> twisted_unit_orbital_count (R',K') h' (ring_matrix_map h' d0) s =
              unit_orbital_count (R,K) h (ring_matrix_map h gm)`,

    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(R',K') (h':D->C)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_of_fractions (R',K') (h':D->C)` THEN
      MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(R,R') (j':B->D)` ASSUME_TAC THENL
     [UNDISCH_TAC `lattice_integral_hom ((R,K),h) ((R',K'),h')
                     ((j:A->C),(j':B->D))` THEN
      SIMP_TAC[lattice_integral_hom];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(R',R') (s':D->D)` ASSUME_TAC THENL
     [UNDISCH_TAC `lattice_integral_aut ((R',K'),h') ((s:C->C),(s':D->D))` THEN
      REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `PID(R:B ring) /\ PID(R':D ring)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `DVR(R:B ring)`; UNDISCH_TAC `DVR(R':D ring)`] THEN
      SIMP_TAC[DVR];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible R (p:B)` THEN
      MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s':D->D)((j':B->D) p) = j' p` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~((d:num) = 0) /\ 1 <= (d:num)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `0 < (d:num)` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_RESIDUE_FIELD)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_unit R' ((j':B->D) ug)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ug:B) IN ring_carrier R /\ (j':B->D) ug IN ring_carrier R' /\
      ring_pow R' ((j':B->D) p) d IN ring_carrier R' /\
      ~(ring_pow R' ((j':B->D) p) d = ring_0 R')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset R' (ideal_generated R' {(j':B->D) p}) (ring_pow R' (j' p) d) =
      ring_0 (quotient_ring R' (ideal_generated R' {j' p}))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW (ASSUME
        `ring_homomorphism(R',quotient_ring R' (ideal_generated R' {j' p}))
           (ring_coset R' (ideal_generated R' {(j':B->D) p}))`);
        RING_POW_ZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix R (gm:B^2^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (gm:B^2^2)) =
      ring_matrix_map j' gm /\
      ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (Yg:B^2^2)) =
      ring_matrix_map j' Yg`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s':D->D)
        (sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n
          (d0:D^2^2)) =
      sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n d0`
    ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME
       `sigma_norm_pow (general_linear_group R') (ring_matrix_map (s':D->D)) n
          (d0:D^2^2) = ring_matrix_map (j':B->D) gm`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n
        (d0:D^2^2) =
      ring_matrix_add R' (ring_matrix_scalar R' ((j':B->D) ug))
        (ring_matrix_mul R' (ring_matrix_scalar R' (ring_pow R' (j' p) d))
           (ring_matrix_map j' (Yg:B^2^2)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME
       `sigma_norm_pow (general_linear_group R') (ring_matrix_map (s':D->D)) n
          (d0:D^2^2) = ring_matrix_map (j':B->D) gm`] THEN
      REWRITE_TAC[ASSUME
       `(gm:B^2^2) = ring_matrix_add R (ring_matrix_scalar R ug)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)`] THEN
      MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset R (ideal_generated R {p:B}) ug IN
      ring_carrier(quotient_ring R (ideal_generated R {p}))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `ideal_generated R {p:B}`]
        RING_HOMOMORPHISM_RING_COSET) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit (quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        (ring_coset R' (ideal_generated R' {j' p}) (j' (ug:B)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R':D ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ring_coset R (ideal_generated R {p:B}) ug =
        ring_0(quotient_ring R (ideal_generated R {p})))`
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_unit (quotient_ring R' (ideal_generated R' {(j':B->D) p}))
          (ring_coset R' (ideal_generated R' {j' p}) (j' (ug:B)))` THEN
      SUBGOAL_THEN
       `ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' (ug:B)) =
        ring_0 (quotient_ring R' (ideal_generated R' {j' p}))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(e:(B->bool)->(D->bool))
            (ring_coset R (ideal_generated R {p:B}) ug)` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
          FIRST_ASSUM ACCEPT_TAC;
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
          FIRST_ASSUM ACCEPT_TAC];
        REWRITE_TAC[RING_UNIT_0] THEN MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING
          THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier R'
          ==> ring_coset R' (ideal_generated R' {(j':B->D) p}) ((s':D->D) x) =
              (f:(D->bool)->(D->bool))
                (ring_coset R' (ideal_generated R' {j' p}) x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:D` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `n:num`; `d0:D^2^2`;
                   `(j':B->D) ug`; `ring_pow R' ((j':B->D) p) d`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
                     SIGMA_NORM_POW_PENCIL_COMMUTE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP
      (CONJ (ASSUME `ring_coset R (ideal_generated R {p:B}) ug IN
                     ring_carrier(quotient_ring R (ideal_generated R {p}))`)
            (ASSUME `~(ring_coset R (ideal_generated R {p:B}) ug =
                       ring_0(quotient_ring R (ideal_generated R {p})))`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `l:D->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_product (quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        {i | i < (n:num)} (\i. ITER i (f:(D->bool)->(D->bool)) l) =
      ring_coset R' (ideal_generated R' {j' p}) (j' (ug:B))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_ASSUM MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                   `f:(D->bool)->(D->bool)`; `n:num`] LFS_TRACE_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `t:D->bool` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`R':D ring`;
                   `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                   `ring_coset R' (ideal_generated R' {(j':B->D) p})`;
                   `s':D->D`; `f:(D->bool)->(D->bool)`; `n:num`; `d0:D^2^2`;
                   `(j':B->D) ug`; `ring_pow R' ((j':B->D) p) d`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`; `l:D->bool`]
      LFS_RESIDUE_DEPTH_ONE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `H1:D^2^2`
        (X_CHOOSE_THEN `lam0:D` STRIP_ASSUME_TAC))] THEN
    MP_TAC(ISPECL [`R':D ring`;
                   `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                   `ring_coset R' (ideal_generated R' {(j':B->D) p})`;
                   `s':D->D`; `f:(D->bool)->(D->bool)`; `(j':B->D) p`;
                   `(j':B->D) ug`; `d0:D^2^2`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`; `H1:D^2^2`;
                   `lam0:D`; `t:D->bool`; `n:num`; `d:num`]
      LFS_CENTRAL_LIFT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o SPEC `d:num`) THEN
      REWRITE_TAC[LE_REFL; ASSUME `1 <= (d:num)`] THEN
      DISCH_THEN(X_CHOOSE_THEN `Hm:D^2^2` (X_CHOOSE_THEN `lam:D`
        (X_CHOOSE_THEN `Wk:D^2^2` STRIP_ASSUME_TAC)))] THEN
    MP_TAC(ISPECL [`R':D ring`; `R':D ring`; `s':D->D`; `Hm:D^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL [`R':D ring`;
                   `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                   `ring_coset R' (ideal_generated R' {(j':B->D) p})`;
                   `Hm:D^2^2`] RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    SUBGOAL_THEN
     `ring_matrix_inv R' (Hm:D^2^2) IN group_carrier(general_linear_group R')`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_matrix_inv R' (Hm:D^2^2) =
                    group_inv (general_linear_group R') Hm` SUBST1_TAC THENL
       [REWRITE_TAC[GENERAL_LINEAR_GROUP];
        MATCH_MP_TAC GROUP_INV THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`;
                   `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                   `ring_coset R' (ideal_generated R' {(j':B->D) p})`;
                   `s':D->D`; `f:(D->bool)->(D->bool)`; `d0:D^2^2`;
                   `Hm:D^2^2`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`;
                   `l:D->bool`] LFS_RESIDUE_CONJ_FIXED) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D) p}))
        (ring_matrix_map j' (Yg:B^2^2)) =
      ring_matrix_map (e:(B->bool)->(D->bool))
        (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_matrix_map
          (\x:B. ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' x))
          (Yg:B^2^2)` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R'
        (ring_matrix_mul R'
          (ring_matrix_mul R' (ring_matrix_inv R' (Hm:D^2^2))
            (ring_matrix_map (j':B->D) (Yg:B^2^2))) Hm)`
    ASSUME_TAC THENL [REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                   `e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`;
                   `Yg:B^2^2`;
                   `ring_matrix_map
                      (ring_coset R' (ideal_generated R' {(j':B->D) p}))
                      (Hm:D^2^2)`;
                   `ring_matrix_mul R'
                      (ring_matrix_mul R' (ring_matrix_inv R' (Hm:D^2^2))
                        (ring_matrix_map (j':B->D) (Yg:B^2^2))) Hm`]
      LATTICE_RESIDUE_ANISOTROPIC_LIFT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `n:num`; `d0:D^2^2`; `Hm:D^2^2`;
                   `(j':B->D) ug`; `ring_pow R' ((j':B->D) p) d`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
      SIGMA_NORM_POW_SIGMA_CONJ_SCALAR_ADD) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul R' (ring_matrix_mul R' (ring_matrix_inv R' (Hm:D^2^2)) d0)
        (ring_matrix_map (s':D->D) Hm) IN group_carrier(general_linear_group
          R')`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `Hm:D^2^2`; `d0:D^2^2`]
                     TWISTED_UNIT_ORBITAL_COUNT_MAP_SIGMA_CONJ) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`;
                   `p:B`; `d:num`; `n:num`;
                   `ring_matrix_mul R'
                      (ring_matrix_mul R' (ring_matrix_inv R' (Hm:D^2^2)) d0)
                      (ring_matrix_map (s':D->D) Hm)`;
                   `lam:D`; `Wk:D^2^2`; `gm:B^2^2`; `ug:B`; `Yg:B^2^2`;
                   `(j':B->D) ug`;
                   `ring_matrix_mul R'
                      (ring_matrix_mul R' (ring_matrix_inv R' (Hm:D^2^2))
                        (ring_matrix_map (j':B->D) (Yg:B^2^2))) Hm`]
      LFS_TWISTED_COUNT_CORE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Odd descent: anisotropic forms and integral determinants.                 *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_COMMUTANT_OFFDIAG = prove
 (`!(r:A ring) (W:A^2^2) (M:A^2^2).
        field r /\ ring_matrix r W /\ ring_matrix r M /\
        ~(W$1$2 = ring_0 r) /\
        ring_matrix_mul r M W = ring_matrix_mul r W M
        ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                  M = ring_matrix_add r (ring_matrix_scalar r a)
                        (ring_matrix_mul r (ring_matrix_scalar r b) W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `W:A^2^2`] RING_MATRIX_2_COMPONENTS) THEN
  MP_TAC(ISPECL [`r:A ring`; `M:A^2^2`] RING_MATRIX_2_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (r:A ring) ((W:A^2^2)$1$2) IN ring_carrier r /\
    ring_mul r ((W:A^2^2)$1$2) (ring_inv r (W$1$2)) = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_matrix_mul (r:A ring) (M:A^2^2) W = ring_matrix_mul r W M` THEN
  GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MAT2_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (r:A ring) ((M:A^2^2)$1$2) (ring_inv r ((W:A^2^2)$1$2))
    IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_sub (r:A ring) ((M:A^2^2)$1$1)
       (ring_mul r (ring_mul r (M$1$2) (ring_inv r ((W:A^2^2)$1$2)))
          (W$1$1))`;
    `ring_mul (r:A ring) ((M:A^2^2)$1$2) (ring_inv r ((W:A^2^2)$1$2))`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
  GEN_REWRITE_TAC BINOP_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_SCALAR;
               RING_MATRIX_SCALAR_COMPONENT; LAMBDA_BETA; DIMINDEX_2;
               ARITH] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* The commutant of a 2 x 2 matrix with a unit off-diagonal entry. *)
let RING_MAT2_COMMUTANT_UNIT_OFFDIAG = prove
 (`!(r:D ring) (W:D^2^2) (M:D^2^2).
        ring_matrix r W /\ ring_matrix r M /\
        (ring_unit r (W$1$2) \/ ring_unit r (W$2$1)) /\
        ring_matrix_mul r M W = ring_matrix_mul r W M
        ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                  M = ring_matrix_add r (ring_matrix_scalar r a)
                        (ring_matrix_mul r (ring_matrix_scalar r b) W)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "u") ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`r:D ring`; `W:D^2^2`] RING_MATRIX_2_COMPONENTS) THEN
  MP_TAC(ISPECL [`r:D ring`; `M:D^2^2`] RING_MATRIX_2_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_matrix_mul (r:D ring) (M:D^2^2) W = ring_matrix_mul r W M` THEN
  GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2; RING_MAT2_EQ] THEN STRIP_TAC THEN
  REMOVE_THEN "u" DISJ_CASES_TAC THENL
   [SUBGOAL_THEN
     `ring_inv (r:D ring) ((W:D^2^2)$1$2) IN ring_carrier r /\
      ring_mul r ((W:D^2^2)$1$2) (ring_inv r (W$1$2)) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (r:D ring) ((M:D^2^2)$1$2) (ring_inv r ((W:D^2^2)$1$2))
      IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub (r:D ring) ((M:D^2^2)$1$1)
         (ring_mul r (ring_mul r (M$1$2) (ring_inv r ((W:D^2^2)$1$2)))
            (W$1$1))`;
      `ring_mul (r:D ring) ((M:D^2^2)$1$2) (ring_inv r ((W:D^2^2)$1$2))`];
    SUBGOAL_THEN
     `ring_inv (r:D ring) ((W:D^2^2)$2$1) IN ring_carrier r /\
      ring_mul r ((W:D^2^2)$2$1) (ring_inv r (W$2$1)) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul (r:D ring) ((M:D^2^2)$2$1) (ring_inv r ((W:D^2^2)$2$1))
      IN ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub (r:D ring) ((M:D^2^2)$2$2)
         (ring_mul r (ring_mul r (M$2$1) (ring_inv r ((W:D^2^2)$2$1)))
            (W$2$2))`;
      `ring_mul (r:D ring) ((M:D^2^2)$2$1) (ring_inv r ((W:D^2^2)$2$1))`]]
  THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
  GEN_REWRITE_TAC BINOP_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_MUL_SCALAR;
               RING_MATRIX_SCALAR_COMPONENT; LAMBDA_BETA; DIMINDEX_2;
               ARITH] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let DVR_UNIT_MUL_UNIFORMIZER_ZPOW = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (u:B) (k:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_unit R u
        ==> ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
              IN ring_carrier K /\
            ~(ring_mul K (h u) (group_zpow (unit_group K) (h p) k) =
              ring_0 K) /\
            dedekind_valuation (R,K) h (ideal_generated R {p})
              (ring_mul K (h u) (group_zpow (unit_group K) (h p) k)) = k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    DVR_UNIFORMIZER_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `k:int`]
    DVR_ZPOW_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `(h:B->A) u IN ring_carrier K` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) u IN IMAGE h {x | ring_unit R x}` MP_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `u:B` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DEDEKIND_VALUATION_UNIT] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; DEDEKIND_VALUATION_MUL;
               INT_ADD_LID]);;

let LATTICE_INTEGRAL_DET_UNIT_OF_NORM =
  let LFS_NORM_UNIT_IMAGE =
    let LFS_VALUATION_AUT_INVARIANT = prove
     (`!(R:B ring) (K:A ring) (h:B->A) (s:A->A) (s':B->B) (p:B) (y:A).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            lattice_integral_aut ((R,K),h) (s,s') /\ s' p = p /\
            y IN ring_carrier K /\ ~(y = ring_0 K)
            ==> s y IN ring_carrier K /\ ~(s y = ring_0 K) /\
                dedekind_valuation (R,K) h (ideal_generated R {p}) (s y) =
                dedekind_valuation (R,K) h (ideal_generated R {p}) y`,
      REPEAT GEN_TAC THEN REWRITE_TAC[lattice_integral_aut; ring_automorphism]
        THEN
      STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      SUBGOAL_THEN
       `ring_homomorphism(K:A ring,K) s /\ ring_homomorphism(R:B ring,R) s'`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
      SUBGOAL_THEN `(h:B->A) p IN ring_carrier K /\ ~(h p = ring_0 K)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
            RING_MONOMORPHISM_EQ_0) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `y:A`]
        DVR_UNIT_ZPOW_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `k:int`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
      SUBGOAL_THEN `(h:B->A) u IN ring_carrier K` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit R ((s':B->B) u)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `k:int`]
        DVR_ZPOW_UNIFORMIZER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(s:A->A)(group_zpow (unit_group K) ((h:B->A) p) k) =
        group_zpow (unit_group K) (h p) k`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`unit_group(K:A ring)`; `unit_group(K:A ring)`; `s:A->A`]
          GROUP_HOMOMORPHISM_ZPOW) THEN
        ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
        DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `k:int`]) THEN
        ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(s:A->A)(ring_mul K ((h:B->A) u) (group_zpow (unit_group K) (h p) k)) =
        ring_mul K (h((s':B->B) u)) (group_zpow (unit_group K) (h p) k)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(K:A ring,K) s`)];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `(s':B->B) u`;
                     `k:int`] DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `k:int`]
        DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (s:A->A) (s':B->B) (p:B) (n:num) (x:A).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            lattice_integral_aut ((R,K),h) (s,s') /\ s' p = p /\ 0 < n /\
            x IN ring_carrier K /\ ~(x = ring_0 K) /\
            sigma_norm_pow (unit_group K) s n x IN IMAGE h {u | ring_unit R u}
            ==> x IN IMAGE h {u | ring_unit R u}`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
        DVR_UNIFORMIZER_VALUATION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
       [UNDISCH_TAC `0 < (n:num)` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `!m. sigma_norm_pow (unit_group K) (s:A->A) m x IN ring_carrier K /\
            ~(sigma_norm_pow (unit_group K) s m x = ring_0 K) /\
            dedekind_valuation (R,K) (h:B->A) (ideal_generated R {p})
              (sigma_norm_pow (unit_group K) s m x) =
            &m * dedekind_valuation (R,K) h (ideal_generated R {p}) x`
      (STRIP_ASSUME_TAC o SPEC `n:num`) THENL
       [INDUCT_TAC THEN REWRITE_TAC[sigma_norm_pow; UNIT_GROUP] THENL
         [ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; DEDEKIND_VALUATION_1;
                       INT_MUL_LZERO];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`; `s':B->B`;
                       `p:B`; `sigma_norm_pow (unit_group K) (s:A->A) m x`]
          LFS_VALUATION_AUT_INVARIANT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                     DEDEKIND_VALUATION_MUL] THEN
        REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC
       `sigma_norm_pow (unit_group K) (s:A->A) n x IN
        IMAGE (h:B->A) {u | ring_unit R u}` THEN
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ]) in
  let LFS_DET_SIGMA_NORM_POW = prove
   (`!(K:A ring) (s:A->A) (m:num) (M:A^N^N).
          ring_homomorphism(K,K) s /\
          M IN group_carrier(general_linear_group K)
          ==> ring_matrix_det K
                (sigma_norm_pow (general_linear_group K) (ring_matrix_map s)
                   m M) =
              sigma_norm_pow (unit_group K) s m (ring_matrix_det K M)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `s:A->A`]
      GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC SIGMA_NORM_POW_HOM THEN
    ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_RING_MATRIX_DET] THEN
    X_GEN_TAC `y:A^N^N` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_DET_MAP THEN ASM_REWRITE_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
      (gm:B^2^2) (dl:C^2^2).
          field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          ring_irreducible R p /\ ring_irreducible R' (j' p) /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\ 0 < n /\
          gm IN group_carrier(general_linear_group R) /\
          dl IN group_carrier(general_linear_group K') /\
          sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n dl =
          ring_matrix_map j (ring_matrix_map h gm)
          ==> ?w. ring_unit R' w /\ ring_matrix_det K' dl = h' w`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`]
      FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:C->C`; `K':C ring`; `K':C ring`]
      RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible (R:B ring) p` THEN
      REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix K' (dl:C^2^2) /\ ring_unit K' (ring_matrix_det K' dl)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(dl:C^2^2) IN group_carrier(general_linear_group K')` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R (gm:B^2^2) /\ ring_unit R (ring_matrix_det R gm)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(gm:B^2^2) IN group_carrier(general_linear_group R)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K':C ring`; `ring_matrix_det K' (dl:C^2^2)`] FIELD_UNIT)
      THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix K (ring_matrix_map (h:B->A) (gm:B^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow (unit_group K') (s:C->C) n (ring_matrix_det K' (dl:C^2^2))
      = (h':D->C) ((j':B->D) (ring_matrix_det R (gm:B^2^2)))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K':C ring`; `s:C->C`; `n:num`; `dl:C^2^2`]
        LFS_DET_SIGMA_NORM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`;
                     `ring_matrix_map (h:B->A) (gm:B^2^2)`]
        RING_MATRIX_DET_MAP) THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `gm:B^2^2`]
        RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MATRIX_DET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `(j':B->D) p`; `n:num`; `ring_matrix_det K' (dl:C^2^2)`]
      LFS_NORM_UNIT_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
        EXISTS_TAC `(j':B->D) (ring_matrix_det R (gm:B^2^2))` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

let RING_HOMOMORPHISM_QUADRATIC_FORM = prove
 (`!(r:A ring) (r':B ring) (f:A->B) (x:A) (y:A) (t:A) (nu:A).
        ring_homomorphism(r,r') f /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        t IN ring_carrier r /\ nu IN ring_carrier r
        ==> f(ring_add r (ring_add r (ring_mul r x x)
                                     (ring_mul r (ring_mul r x y) t))
                         (ring_mul r (ring_mul r y y) nu)) =
            ring_add r' (ring_add r' (ring_mul r' (f x) (f x))
                                     (ring_mul r' (ring_mul r' (f x) (f y))
                                                  (f t)))
                        (ring_mul r' (ring_mul r' (f y) (f y)) (f nu))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul (r:A ring) (x:A) x IN ring_carrier r /\
    ring_mul r x (y:A) IN ring_carrier r /\
    ring_mul r y y IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (r:A ring) (ring_mul r (x:A) y) t IN ring_carrier r /\
    ring_mul r (ring_mul r (y:A) y) nu IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (r:A ring) (ring_mul r (x:A) x) (ring_mul r (ring_mul r x y) t)
    IN ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`);
               MATCH_MP RING_HOMOMORPHISM_MUL
                (ASSUME `ring_homomorphism(r,r') (f:A->B)`)]);;

let RING_MAT2_ANISOTROPIC_OFFDIAG =
  let ring1 = RING_RULE
   `!(r:A ring) a m11 m21.
        a IN ring_carrier r /\ m11 IN ring_carrier r /\
        m21 IN ring_carrier r
        ==> ring_add r (ring_sub r (ring_mul r a a)
                                   (ring_mul r (ring_add r m11 a) a))
                       (ring_sub r (ring_mul r m11 a)
                                   (ring_mul r (ring_0 r) m21)) =
            ring_0 r` in
  prove
 (`!(R:D ring) (q:D) (M:D^2^2).
        PID R /\ ring_irreducible R q /\
        (!x. x IN ring_carrier R /\
             ~(ring_coset R (ideal_generated R {q}) x =
               ring_0 (quotient_ring R (ideal_generated R {q})))
             ==> ring_unit R x) /\
        ring_matrix R M /\
        (!(t:D->bool) (v:(D->bool)^2).
            t IN ring_carrier(quotient_ring R (ideal_generated R {q})) /\
            ring_vector (quotient_ring R (ideal_generated R {q})) v /\
            ring_matrix_vector_mul (quotient_ring R (ideal_generated R {q}))
              (ring_matrix_map (ring_coset R (ideal_generated R {q})) M) v =
            (lambda i. ring_mul (quotient_ring R (ideal_generated R {q})) t
                         (v$i))
            ==> v = lambda i.
                      ring_0 (quotient_ring R (ideal_generated R {q})))
        ==> ring_unit R (M$1$2) /\ ~(M$1$2 = ring_0 R)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hunit") (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "hanis"))))) THEN
  MP_TAC(ISPECL [`R:D ring`; `q:D`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier R
        ==> ring_coset R (ideal_generated R {q:D}) z IN
            ring_carrier(quotient_ring R (ideal_generated R {q}))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (quotient_ring R (ideal_generated R {q:D}))
      (ring_matrix_map (ring_coset R (ideal_generated R {q})) (M:D^2^2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_coset R (ideal_generated R {q:D}) ((M:D^2^2)$1$2) =
      ring_0(quotient_ring R (ideal_generated R {q})))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring R (ideal_generated R {q:D})`;
      `ring_matrix_map (ring_coset R (ideal_generated R {q:D})) (M:D^2^2)`;
      `ring_coset R (ideal_generated R {q:D}) ((M:D^2^2)$2$2)`]
     RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [MP_TAC(ISPECL
       [`quotient_ring R (ideal_generated R {q:D})`;
        `ring_matrix_map (ring_coset R (ideal_generated R {q:D}))
           (M:D^2^2)`] RING_MATRIX_TRACE_DET_2) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ring1 THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:(D->bool)^2` STRIP_ASSUME_TAC) THEN
      USE_THEN "hanis" (MP_TAC o SPECL
       [`ring_coset R (ideal_generated R {q:D}) ((M:D^2^2)$2$2)`;
        `w:(D->bool)^2`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "hunit" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_coset R (ideal_generated R {q:D}) ((M:D^2^2)$1$2) =
        ring_0(quotient_ring R (ideal_generated R {q})))` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
     `ring_homomorphism(R,quotient_ring R (ideal_generated R {q:D}))
        (ring_coset R (ideal_generated R {q}))`)]]);;

(* Matrices of Eisenstein type: det = q * unit and q divides the trace. *)
let RING_MAT2_EISENSTEIN_OFFDIAG =
  let ringe1 = RING_RULE
   `!(r:D ring) a d.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_sub r (ring_add r a d) a = d /\
            ring_sub r (ring_add r a d) d = a`
  and ringe2 = RING_RULE
   `!(r:D ring) q x z.
        q IN ring_carrier r /\ x IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r (ring_mul r q x) (ring_mul r q z) =
            ring_mul r q (ring_mul r q (ring_mul r x z))` in
  prove
 (`!(R:D ring) (q:D) (w:D) (M:D^2^2).
        integral_domain R /\ ring_prime R q /\ ring_matrix R M /\
        ring_unit R w /\ ring_matrix_det R M = ring_mul R q w /\
        ring_divides R q (ring_matrix_trace R M)
        ==> ~(M$1$2 = ring_0 R) /\ ~(M$2$1 = ring_0 R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  MP_TAC(MATCH_MP RING_MATRIX_TRACE_DET_2
    (ASSUME `ring_matrix R (M:D^2^2)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(w:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_mul R ((M:D^2^2)$1$2) (M$2$1) = ring_0 R)`
  MP_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(ring_mul R ((M:D^2^2)$1$2) (M$2$1) = ring_0 R)` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul R ((M:D^2^2)$1$1) (M$2$2) = ring_mul R q w` (LABEL_TAC "ad")
  THENL
   [UNDISCH_TAC
     `ring_sub R (ring_mul R ((M:D^2^2)$1$1) (M$2$2))
        (ring_mul R (M$1$2) (M$2$1)) = ring_mul R q w` THEN
    ASM_SIMP_TAC[RING_SUB_RZERO; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R q (ring_mul R q (w:D))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_divides; RING_MUL] THEN EXISTS_TAC `w:D` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R q ((M:D^2^2)$1$1) /\ ring_divides R q ((M:D^2^2)$2$2)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`; `q:D`; `(M:D^2^2)$1$1`; `(M:D^2^2)$2$2`]
      RING_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:D ring`; `(M:D^2^2)$1$1`; `(M:D^2^2)$2$2`] ringe1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `(M:D^2^2)$2$2`));
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `(M:D^2^2)$1$1`))] THEN
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(w:D) = ring_mul R q (ring_mul R x z)` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    EXISTS_TAC `R:D ring` THEN EXISTS_TAC `q:D` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "ad" (SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `(M:D^2^2)$2$2`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `(M:D^2^2)$1$1`)) THEN
    ASM_SIMP_TAC[ringe2];
    ALL_TAC] THEN
  UNDISCH_TAC `~ring_unit R (q:D)` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RING_UNIT_DIVIDES] THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `w:D` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ring_divides; RING_MUL] THEN
    EXISTS_TAC `ring_mul R x (z:D)` THEN ASM_SIMP_TAC[RING_MUL];
    REWRITE_TAC[GSYM RING_UNIT_DIVIDES] THEN FIRST_ASSUM ACCEPT_TAC]);;

let RING_MAT2_EISENSTEIN_OFFDIAG_NDIVIDES =
  let ringn1 = RING_RULE
   `!(r:D ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r (ring_sub r a b) b = a`
  and ringn2 = RING_RULE
   `!(r:D ring) q x y z v.
        q IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        z IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_sub r (ring_mul r (ring_mul r q x) (ring_mul r q z))
                       (ring_mul r (ring_mul r q y) (ring_mul r q v)) =
            ring_mul r q
              (ring_mul r q (ring_sub r (ring_mul r x z) (ring_mul r y v)))`
  and ringe1 = RING_RULE
   `!(r:D ring) a d.
        a IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_sub r (ring_add r a d) a = d /\
            ring_sub r (ring_add r a d) d = a` in
  prove
 (`!(R:D ring) (q:D) (w:D) (M:D^2^2).
        integral_domain R /\ ring_prime R q /\ ring_matrix R M /\
        ring_unit R w /\ ring_matrix_det R M = ring_mul R q w /\
        ring_divides R q (ring_matrix_trace R M)
        ==> ~ring_divides R q (M$1$2) \/ ~ring_divides R q (M$2$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [RING_MATRIX_2_COMPONENTS]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  MP_TAC(MATCH_MP RING_MATRIX_TRACE_DET_2
    (ASSUME `ring_matrix R (M:D^2^2)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `(w:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  REWRITE_TAC[TAUT `~p \/ ~q <=> ~(p /\ q)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "d12") (LABEL_TAC "d21")) THEN
  SUBGOAL_THEN `ring_divides R q (ring_mul R q (w:D))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_divides; RING_MUL] THEN EXISTS_TAC `w:D` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides R q (ring_mul R ((M:D^2^2)$1$1) (M$2$2))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul R ((M:D^2^2)$1$1) (M$2$2) =
      ring_add R (ring_mul R q w) (ring_mul R (M$1$2) (M$2$1))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rand(concl th) = `ring_mul R q (w:D)`)) THEN
      ASM_SIMP_TAC[ringn1; RING_MUL];
      MATCH_MP_TAC RING_DIVIDES_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R q ((M:D^2^2)$1$1) /\ ring_divides R q ((M:D^2^2)$2$2)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`; `q:D`; `(M:D^2^2)$1$1`; `(M:D^2^2)$2$2`]
      RING_PRIME_DIVIDES_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:D ring`; `(M:D^2^2)$1$1`; `(M:D^2^2)$2$2`] ringe1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `(M:D^2^2)$2$2`));
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `(M:D^2^2)$1$1`))] THEN
    MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC)))) THEN
  REMOVE_THEN "d12" (MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `y:D` STRIP_ASSUME_TAC))) THEN
  REMOVE_THEN "d21" (MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `v:D` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(w:D) = ring_mul R q (ring_sub R (ring_mul R x z) (ring_mul R y v))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    EXISTS_TAC `R:D ring` THEN EXISTS_TAC `q:D` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `ring_mul R q (w:D)`)) THEN
    ASM_SIMP_TAC[ringn2];
    ALL_TAC] THEN
  UNDISCH_TAC `~ring_unit R (q:D)` THEN REWRITE_TAC[] THEN
  REWRITE_TAC[RING_UNIT_DIVIDES] THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `w:D` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `w:D`)) THEN
    MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_MUL; RING_SUB];
    REWRITE_TAC[GSYM RING_UNIT_DIVIDES] THEN FIRST_ASSUM ACCEPT_TAC]);;

let RING_EISENSTEIN_FORM_DIVIDES =
  let ringf1 = RING_RULE
   `!(r:D ring) q x y t1 w m.
        q IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        t1 IN ring_carrier r /\ w IN ring_carrier r /\ m IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r x x)
                     (ring_mul r (ring_mul r x y) (ring_mul r q t1)))
                   (ring_mul r (ring_mul r y y) (ring_mul r q w)) =
        ring_mul r (ring_mul r q q) m
        ==> ring_mul r x x =
            ring_mul r q (ring_sub r (ring_mul r q m)
                            (ring_add r (ring_mul r (ring_mul r x y) t1)
                                        (ring_mul r (ring_mul r y y) w)))`
  and ringf2 = RING_RULE
   `!(r:D ring) q x1 y t1 w m.
        q IN ring_carrier r /\ x1 IN ring_carrier r /\ y IN ring_carrier r /\
        t1 IN ring_carrier r /\ w IN ring_carrier r /\ m IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r (ring_mul r q x1) (ring_mul r q x1))
                     (ring_mul r (ring_mul r (ring_mul r q x1) y)
                                 (ring_mul r q t1)))
                   (ring_mul r (ring_mul r y y) (ring_mul r q w)) =
        ring_mul r (ring_mul r q q) m
        ==> ring_mul r q (ring_mul r (ring_mul r y y) w) =
            ring_mul r q (ring_mul r q
              (ring_sub r m (ring_add r (ring_mul r x1 x1)
                                        (ring_mul r (ring_mul r x1 y) t1))))`
  in
  let ctac =
    REPEAT((MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_ADD ORELSE
            MATCH_MP_TAC RING_MUL) THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[] in
  prove
 (`!(R:D ring) (q:D) (t:D) (nu:D) (w:D).
        integral_domain R /\ ring_prime R q /\ ring_divides R q t /\
        ring_unit R w /\ nu = ring_mul R q w
        ==> !x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                  ring_divides R (ring_mul R q q)
                   (ring_add R (ring_add R (ring_mul R x x)
                                           (ring_mul R (ring_mul R x y) t))
                               (ring_mul R (ring_mul R y y) nu))
                  ==> ring_divides R q x /\ ring_divides R q y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
  SUBGOAL_THEN `(w:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `~ring_divides R q (w:D)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~ring_unit R (q:D)` THEN
    REWRITE_TAC[RING_UNIT_DIVIDES] THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
    EXISTS_TAC `w:D` THEN ASM_REWRITE_TAC[GSYM RING_UNIT_DIVIDES];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_divides R q (t:D)` THEN
  GEN_REWRITE_TAC (LAND_CONV o TRY_CONV) [ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t1:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o GEN_REWRITE_RULE I [ring_divides]))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:D` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hm"))))) THEN
  SUBGOAL_THEN `ring_divides R q (x:D)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_divides R q (ring_mul R x (x:D))` MP_TAC THENL
     [REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
      EXISTS_TAC
       `ring_sub R (ring_mul R q m)
          (ring_add R (ring_mul R (ring_mul R x y) t1)
                      (ring_mul R (ring_mul R y y) (w:D)))` THEN
      CONJ_TAC THENL
       [ctac; MATCH_MP_TAC ringf1 THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL] THEN MESON_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides] o check
    (fun th -> concl th = `ring_divides R q (x:D)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:D` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REMOVE_THEN "hm" MP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `x:D`
                          then SUBST1_TAC th else failwith "x") THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ring_divides R q (ring_mul R (ring_mul R y y) (w:D))` MP_TAC
  THENL
   [REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_MUL] THEN
    EXISTS_TAC
     `ring_sub R m (ring_add R (ring_mul R x1 x1)
                               (ring_mul R (ring_mul R x1 y) (t1:D)))` THEN
    CONJ_TAC THENL [ctac; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`R:D ring`; `q:D`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ctac; ctac;
      MATCH_MP_TAC ringf2 THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; RING_MUL] THEN MESON_TAC[]]);;

let LFS_FORM_UNIT_INTEGRAL_SQ =
  let ring4 = RING_RULE
   `!(r:A ring) x p a b t n.
        x IN ring_carrier r /\ p IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        t IN ring_carrier r /\ n IN ring_carrier r
        ==> ring_add r
              (ring_add r
                 (ring_mul r (ring_mul r (ring_mul r x p) a)
                             (ring_mul r (ring_mul r x p) a))
                 (ring_mul r (ring_mul r (ring_mul r (ring_mul r x p) a)
                                         (ring_mul r (ring_mul r x p) b)) t))
              (ring_mul r (ring_mul r (ring_mul r (ring_mul r x p) b)
                                      (ring_mul r (ring_mul r x p) b)) n) =
            ring_mul r (ring_mul r x x)
              (ring_mul r (ring_mul r p p)
                 (ring_add r (ring_add r (ring_mul r a a)
                                         (ring_mul r (ring_mul r a b) t))
                             (ring_mul r (ring_mul r b b) n)))` in
  prove
 (`!(R:D ring) (K:C ring) (h:D->C) (q:D) (t:D) (nu:D) (u:D) (a:C) (b:C).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R q /\
        t IN ring_carrier R /\ nu IN ring_carrier R /\
        (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\
               ring_divides R (ring_mul R q q)
                (ring_add R (ring_add R (ring_mul R x x)
                                        (ring_mul R (ring_mul R x y) t))
                            (ring_mul R (ring_mul R y y) nu))
               ==> ring_divides R q x /\ ring_divides R q y) /\
        ring_unit R u /\ a IN ring_carrier K /\ b IN ring_carrier K /\
        ring_add K (ring_add K (ring_mul K a a)
                               (ring_mul K (ring_mul K a b) (h t)))
                   (ring_mul K (ring_mul K b b) (h nu)) = h u
        ==> a IN IMAGE h (ring_carrier R) /\ b IN IMAGE h (ring_carrier R)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hform")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "heq")))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `dedekind_domain (R:D ring) /\ prime_ideal R (ideal_generated R {q}) /\
    ~(ideal_generated R {q} = {ring_0 R}) /\
    dedekind_valuation (R,K) (h:D->C) (ideal_generated R {q}) (h q) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
      DVR_UNIFORMIZER_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:D) IN ring_carrier R /\ ~(q = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible (R:D ring) q` THEN
    REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:D) IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier R ==> (h:D->C) z IN ring_carrier K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:D->C) q IN ring_carrier K /\ ~(h q = ring_0 K)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
      RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (K:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ring_pow K ((h:D->C) q) m IN ring_carrier K /\
        ~(ring_pow K (h q) m = ring_0 K)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier K
        ==> ?k:int. !m. &0 <= &m + k
                        ==> ring_mul K (ring_pow K ((h:D->C) q) m) x IN
                            IMAGE h (ring_carrier R)`
  (LABEL_TAC "sc") THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:C = ring_0 K` THENL
     [EXISTS_TAC `&0:int` THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RZERO] THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 R:D` THEN
      REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
        (ASSUME `ring_homomorphism(R,K) (h:D->C)`)];
      ALL_TAC] THEN
    EXISTS_TAC
     `dedekind_valuation (R,K) (h:D->C) (ideal_generated R {q}) x` THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`;
                   `ring_mul K (ring_pow K ((h:D->C) q) m) x`]
      DVR_IN_IMAGE_VALUATION) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    DISJ2_TAC THEN
    MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                   `ideal_generated R {q:D}`;
                   `ring_pow K ((h:D->C) q) m`; `x:C`]
      DEDEKIND_VALUATION_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                   `ideal_generated R {q:D}`; `(h:D->C) q`; `m:num`]
      DEDEKIND_VALUATION_POW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?m. ring_mul K (ring_pow K ((h:D->C) q) m) a IN
        IMAGE h (ring_carrier R) /\
        ring_mul K (ring_pow K (h q) m) b IN IMAGE h (ring_carrier R)`
  MP_TAC THENL
   [USE_THEN "sc" (MP_TAC o SPEC `a:C`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `ka:int` (LABEL_TAC "ka"))]
    THEN
    USE_THEN "sc" (MP_TAC o SPEC `b:C`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `kb:int` (LABEL_TAC "kb"))]
    THEN
    SUBGOAL_THEN `?m:num. &0 <= &m + (ka:int) /\ &0 <= &m + (kb:int)`
    (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
     [DISJ_CASES_THEN (X_CHOOSE_THEN `i:num` SUBST1_TAC)
        (SPEC `ka:int` INT_IMAGE) THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
        (SPEC `kb:int` INT_IMAGE) THEN
      EXISTS_TAC `i + j:num` THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `m:num` THEN CONJ_TAC THENL
     [USE_THEN "ka" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "kb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "ib")) (LABEL_TAC "min")))
  THEN
  MP_TAC(SPEC `m:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THENL
   [REMOVE_THEN "ia" MP_TAC THEN REMOVE_THEN "ib" MP_TAC THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_LID];
    ALL_TAC] THEN
  REMOVE_THEN "ia" (X_CHOOSE_THEN `a1:D` (CONJUNCTS_THEN2 (LABEL_TAC "ea")
    ASSUME_TAC) o REWRITE_RULE[IN_IMAGE]) THEN
  REMOVE_THEN "ib" (X_CHOOSE_THEN `b1:D` (CONJUNCTS_THEN2 (LABEL_TAC "eb")
    ASSUME_TAC) o REWRITE_RULE[IN_IMAGE]) THEN
  SUBGOAL_THEN
   `ring_mul R (a1:D) a1 IN ring_carrier R /\
    ring_mul R a1 (b1:D) IN ring_carrier R /\
    ring_mul R b1 b1 IN ring_carrier R /\
    ring_pow R (q:D) k IN ring_carrier R /\
    ring_pow R q (SUC k) IN ring_carrier R /\
    ring_mul R (q:D) q IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R (ring_mul R (a1:D) b1) t IN ring_carrier R /\
    ring_mul R (ring_mul R (b1:D) b1) nu IN ring_carrier R /\
    ring_mul R (ring_pow R (q:D) k) (ring_pow R q k) IN
    ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R (ring_mul R (ring_pow R (q:D) k) (ring_pow R q k)) u
    IN ring_carrier R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R (ring_mul R q q)
     (ring_add R (ring_add R (ring_mul R a1 a1)
                             (ring_mul R (ring_mul R (a1:D) b1) t))
                 (ring_mul R (ring_mul R b1 b1) nu))`
  MP_TAC THENL
   [REWRITE_TAC[ring_divides] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
    EXISTS_TAC
     `ring_mul R (ring_mul R (ring_pow R q k) (ring_pow R (q:D) k))
        u` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`R:D ring`; `K:C ring`; `h:D->C`;
      `ring_add (R:D ring) (ring_add R (ring_mul R a1 a1)
                                       (ring_mul R (ring_mul R a1 b1) t))
                           (ring_mul R (ring_mul R b1 b1) nu)`;
      `ring_mul (R:D ring) (ring_mul R q q)
        (ring_mul R (ring_mul R (ring_pow R q k) (ring_pow R q k))
           u)`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `a1:D`; `b1:D`;
                   `t:D`; `nu:D`] RING_HOMOMORPHISM_QUADRATIC_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REMOVE_THEN "ea" (SUBST1_TAC o SYM) THEN
    REMOVE_THEN "eb" (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,K) (h:D->C)`);
                 MATCH_MP RING_HOMOMORPHISM_POW
                  (ASSUME `ring_homomorphism(R,K) (h:D->C)`)] THEN
    REMOVE_THEN "heq" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC ring4 THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REMOVE_THEN "hform" (MP_TAC o SPECL [`a1:D`; `b1:D`]) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> X_CHOOSE_THEN `a2:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
                (CONJUNCT2(CONJUNCT2 th)))
   (fun th -> X_CHOOSE_THEN `b2:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
                (CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `!z (z2:D). z IN ring_carrier K /\ z2 IN ring_carrier R /\
               ring_mul K (ring_pow K ((h:D->C) q) (SUC k)) z =
               h(ring_mul R q z2)
               ==> ring_mul K (ring_pow K (h q) k) z IN
                   IMAGE h (ring_carrier R)`
  (LABEL_TAC "down") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z2:D` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`K:C ring`; `(h:D->C) q`] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_mul K ((h:D->C) q) (ring_mul K (ring_pow K (h q) k) z) =
      ring_mul K (ring_pow K (h q) (SUC k)) z`
    SUBST1_TAC THENL
     [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                  (ASSUME `ring_homomorphism(R,K) (h:D->C)`)];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `k:num`) THEN
  REWRITE_TAC[ARITH_RULE `k < SUC k`] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  CONJ_TAC THEN USE_THEN "down" MATCH_MP_TAC THENL
   [EXISTS_TAC `a2:D`; EXISTS_TAC `b2:D`] THEN
  ASM_REWRITE_TAC[]);;

let SIGMA_NORM_POW_INTEGRAL_DESCENT_ODD =
  let LFS_ANISOTROPIC_FORM_DIVIDES =
    let ring2 = RING_RULE
     `!(r:A ring) a t n.
          a IN ring_carrier r /\ t IN ring_carrier r /\ n IN ring_carrier r
          ==> ring_add r (ring_add r (ring_mul r a a)
                                     (ring_mul r (ring_mul r a (ring_0 r)) t))
                         (ring_mul r (ring_mul r (ring_0 r) (ring_0 r)) n) =
              ring_mul r a a`
    and ring3 = RING_RULE
     `!(r:A ring) a b ib t n.
          a IN ring_carrier r /\ b IN ring_carrier r /\ ib IN ring_carrier r /\
          t IN ring_carrier r /\ n IN ring_carrier r /\
          ring_mul r b ib = ring_1 r /\
          ring_add r (ring_add r (ring_mul r a a) (ring_mul r (ring_mul r a b)
            t))
                     (ring_mul r (ring_mul r b b) n) = ring_0 r
          ==> ring_add r
                (ring_sub r
                   (ring_mul r (ring_neg r (ring_mul r a ib))
                               (ring_neg r (ring_mul r a ib)))
                   (ring_mul r t (ring_neg r (ring_mul r a ib)))) n =
              ring_0 r` in
    prove
   (`!(R:D ring) (q:D) (M:D^2^2).
          PID R /\ ring_irreducible R q /\
          (!x. x IN ring_carrier R /\
               ~(ring_coset R (ideal_generated R {q}) x =
                 ring_0 (quotient_ring R (ideal_generated R {q})))
               ==> ring_unit R x) /\
          ring_matrix R M /\
          (!(t:D->bool) (v:(D->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {q})) /\
              ring_vector (quotient_ring R (ideal_generated R {q})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {q}))
                (ring_matrix_map (ring_coset R (ideal_generated R {q})) M) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {q})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {q})))
          ==> !x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                    ring_divides R q
                     (ring_add R
                       (ring_add R (ring_mul R x x)
                          (ring_mul R (ring_mul R x y) (ring_matrix_trace R M)))
                       (ring_mul R (ring_mul R y y) (ring_matrix_det R M)))
                    ==> ring_divides R q x /\ ring_divides R q y`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hunit") (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "hanis"))))) THEN
    MP_TAC(ISPECL [`R:D ring`; `q:D`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier R
          ==> ring_coset R (ideal_generated R {q:D}) z IN
              ring_carrier(quotient_ring R (ideal_generated R {q}))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix (quotient_ring R (ideal_generated R {q:D}))
        (ring_matrix_map (ring_coset R (ideal_generated R {q})) (M:D^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_trace (quotient_ring R (ideal_generated R {q:D}))
        (ring_matrix_map (ring_coset R (ideal_generated R {q})) (M:D^2^2)) IN
      ring_carrier(quotient_ring R (ideal_generated R {q})) /\
      ring_matrix_det (quotient_ring R (ideal_generated R {q:D}))
        (ring_matrix_map (ring_coset R (ideal_generated R {q})) (M:D^2^2)) IN
      ring_carrier(quotient_ring R (ideal_generated R {q})) /\
      ring_matrix_trace R M IN ring_carrier R /\
      ring_matrix_det R M IN ring_carrier R`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_MATRIX_DET; ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_coset R (ideal_generated R {q:D}) (x:D) IN
      ring_carrier(quotient_ring R (ideal_generated R {q})) /\
      ring_coset R (ideal_generated R {q:D}) (y:D) IN
      ring_carrier(quotient_ring R (ideal_generated R {q}))`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_coset R (ideal_generated R {q:D})
       (ring_add R
         (ring_add R (ring_mul R x x)
            (ring_mul R (ring_mul R (x:D) y) (ring_matrix_trace R (M:D^2^2))))
         (ring_mul R (ring_mul R y y) (ring_matrix_det R M))) =
      ring_0 (quotient_ring R (ideal_generated R {q}))`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_divides]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `z:D` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(R,quotient_ring R (ideal_generated R {q:D}))
          (ring_coset R (ideal_generated R {q}))`)];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`R:D ring`; `quotient_ring R (ideal_generated R {q:D})`;
      `ring_coset R (ideal_generated R {q:D})`; `x:D`; `y:D`;
      `ring_matrix_trace R (M:D^2^2)`; `ring_matrix_det R (M:D^2^2)`]
     RING_HOMOMORPHISM_QUADRATIC_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`R:D ring`; `quotient_ring R (ideal_generated R {q:D})`;
      `ring_coset R (ideal_generated R {q:D})`; `M:D^2^2`]
     RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`R:D ring`; `quotient_ring R (ideal_generated R {q:D})`;
      `ring_coset R (ideal_generated R {q:D})`; `M:D^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    DISCH_THEN(LABEL_TAC "f0") THEN
    ASM_CASES_TAC
     `ring_coset R (ideal_generated R {q:D}) (y:D) =
      ring_0 (quotient_ring R (ideal_generated R {q}))`
    THENL
     [SUBGOAL_THEN
       `ring_coset R (ideal_generated R {q:D}) (x:D) =
        ring_0 (quotient_ring R (ideal_generated R {q}))`
      ASSUME_TAC THENL
       [REMOVE_THEN "f0" MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[ring2; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv (quotient_ring R (ideal_generated R {q:D}))
        (ring_coset R (ideal_generated R {q}) (y:D)) IN
      ring_carrier(quotient_ring R (ideal_generated R {q}))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_neg (quotient_ring R (ideal_generated R {q:D}))
       (ring_mul (quotient_ring R (ideal_generated R {q}))
         (ring_coset R (ideal_generated R {q}) (x:D))
         (ring_inv (quotient_ring R (ideal_generated R {q}))
            (ring_coset R (ideal_generated R {q}) (y:D)))) IN
      ring_carrier(quotient_ring R (ideal_generated R {q}))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`quotient_ring R (ideal_generated R {q:D})`;
      `ring_matrix_map (ring_coset R (ideal_generated R {q:D})) (M:D^2^2)`;
      `ring_neg (quotient_ring R (ideal_generated R {q:D}))
        (ring_mul (quotient_ring R (ideal_generated R {q}))
          (ring_coset R (ideal_generated R {q}) (x:D))
          (ring_inv (quotient_ring R (ideal_generated R {q}))
             (ring_coset R (ideal_generated R {q}) (y:D))))`]
     RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [MATCH_MP_TAC ring3 THEN
      EXISTS_TAC `ring_coset R (ideal_generated R {q:D}) (y:D)` THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV];
      DISCH_THEN(X_CHOOSE_THEN `w:(D->bool)^2` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "hanis" (MP_TAC o SPECL
       [`ring_neg (quotient_ring R (ideal_generated R {q:D}))
          (ring_mul (quotient_ring R (ideal_generated R {q}))
            (ring_coset R (ideal_generated R {q}) (x:D))
            (ring_inv (quotient_ring R (ideal_generated R {q}))
               (ring_coset R (ideal_generated R {q}) (y:D))))`;
        `w:(D->bool)^2`]) THEN
      ASM_REWRITE_TAC[]]) in
  let LFS_FORM_UNIT_INTEGRAL =
    let ring4 = RING_RULE
     `!(r:A ring) x p a b t n.
          x IN ring_carrier r /\ p IN ring_carrier r /\
          a IN ring_carrier r /\ b IN ring_carrier r /\
          t IN ring_carrier r /\ n IN ring_carrier r
          ==> ring_add r
                (ring_add r
                   (ring_mul r (ring_mul r (ring_mul r x p) a)
                               (ring_mul r (ring_mul r x p) a))
                   (ring_mul r (ring_mul r (ring_mul r (ring_mul r x p) a)
                                           (ring_mul r (ring_mul r x p) b)) t))
                (ring_mul r (ring_mul r (ring_mul r (ring_mul r x p) b)
                                        (ring_mul r (ring_mul r x p) b)) n) =
              ring_mul r x
                (ring_mul r (ring_mul r p (ring_mul r x p))
                   (ring_add r (ring_add r (ring_mul r a a)
                                           (ring_mul r (ring_mul r a b) t))
                               (ring_mul r (ring_mul r b b) n)))` in
    prove
   (`!(R:D ring) (K:C ring) (h:D->C) (q:D) (t:D) (nu:D) (u:D) (a:C) (b:C).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R q /\
          t IN ring_carrier R /\ nu IN ring_carrier R /\
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                 ring_divides R q
                  (ring_add R (ring_add R (ring_mul R x x)
                                          (ring_mul R (ring_mul R x y) t))
                              (ring_mul R (ring_mul R y y) nu))
                 ==> ring_divides R q x /\ ring_divides R q y) /\
          ring_unit R u /\ a IN ring_carrier K /\ b IN ring_carrier K /\
          ring_add K (ring_add K (ring_mul K a a)
                                 (ring_mul K (ring_mul K a b) (h t)))
                     (ring_mul K (ring_mul K b b) (h nu)) = h u
          ==> a IN IMAGE h (ring_carrier R) /\ b IN IMAGE h (ring_carrier R)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hform")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "heq")))))))))) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN
     `dedekind_domain (R:D ring) /\ prime_ideal R (ideal_generated R {q}) /\
      ~(ideal_generated R {q} = {ring_0 R}) /\
      dedekind_valuation (R,K) (h:D->C) (ideal_generated R {q}) (h q) = &1`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
        DVR_UNIFORMIZER_VALUATION) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(q:D) IN ring_carrier R /\ ~(q = ring_0 R)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible (R:D ring) q` THEN
      REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:D) IN ring_carrier R` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier R ==> (h:D->C) z IN ring_carrier K`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:D->C) q IN ring_carrier K /\ ~(h q = ring_0 K)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
        RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `integral_domain (K:C ring)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ring_pow K ((h:D->C) q) m IN ring_carrier K /\
          ~(ring_pow K (h q) m = ring_0 K)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier K
          ==> ?k:int. !m. &0 <= &m + k
                          ==> ring_mul K (ring_pow K ((h:D->C) q) m) x IN
                              IMAGE h (ring_carrier R)`
    (LABEL_TAC "sc") THENL
     [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:C = ring_0 K` THENL
       [EXISTS_TAC `&0:int` THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MUL_RZERO] THEN
        REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 R:D` THEN
        REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(R,K) (h:D->C)`)];
        ALL_TAC] THEN
      EXISTS_TAC
       `dedekind_valuation (R,K) (h:D->C) (ideal_generated R {q}) x` THEN
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`;
                     `ring_mul K (ring_pow K ((h:D->C) q) m) x`]
        DVR_IN_IMAGE_VALUATION) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
      DISJ2_TAC THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                     `ideal_generated R {q:D}`;
                     `ring_pow K ((h:D->C) q) m`; `x:C`]
        DEDEKIND_VALUATION_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                     `ideal_generated R {q:D}`; `(h:D->C) q`; `m:num`]
        DEDEKIND_VALUATION_POW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[INT_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?m. ring_mul K (ring_pow K ((h:D->C) q) m) a IN
          IMAGE h (ring_carrier R) /\
          ring_mul K (ring_pow K (h q) m) b IN IMAGE h (ring_carrier R)`
    MP_TAC THENL
     [USE_THEN "sc" (MP_TAC o SPEC `a:C`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `ka:int` (LABEL_TAC "ka"))]
      THEN
      USE_THEN "sc" (MP_TAC o SPEC `b:C`) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `kb:int` (LABEL_TAC "kb"))]
      THEN
      SUBGOAL_THEN `?m:num. &0 <= &m + (ka:int) /\ &0 <= &m + (kb:int)`
      (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
       [DISJ_CASES_THEN (X_CHOOSE_THEN `i:num` SUBST1_TAC)
          (SPEC `ka:int` INT_IMAGE) THEN
        DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
          (SPEC `kb:int` INT_IMAGE) THEN
        EXISTS_TAC `i + j:num` THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `m:num` THEN CONJ_TAC THENL
       [USE_THEN "ka" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "kb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "ia") (LABEL_TAC "ib")) (LABEL_TAC "min")))
    THEN
    MP_TAC(SPEC `m:num` num_CASES) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC)) THENL
     [REMOVE_THEN "ia" MP_TAC THEN REMOVE_THEN "ib" MP_TAC THEN
      ASM_SIMP_TAC[ring_pow; RING_MUL_LID];
      ALL_TAC] THEN
    REMOVE_THEN "ia" (X_CHOOSE_THEN `a1:D` (CONJUNCTS_THEN2 (LABEL_TAC "ea")
      ASSUME_TAC) o REWRITE_RULE[IN_IMAGE]) THEN
    REMOVE_THEN "ib" (X_CHOOSE_THEN `b1:D` (CONJUNCTS_THEN2 (LABEL_TAC "eb")
      ASSUME_TAC) o REWRITE_RULE[IN_IMAGE]) THEN
    SUBGOAL_THEN
     `ring_mul R (a1:D) a1 IN ring_carrier R /\
      ring_mul R a1 (b1:D) IN ring_carrier R /\
      ring_mul R b1 b1 IN ring_carrier R /\
      ring_pow R (q:D) k IN ring_carrier R /\
      ring_pow R q (SUC k) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul R (ring_mul R (a1:D) b1) t IN ring_carrier R /\
      ring_mul R (ring_mul R (b1:D) b1) nu IN ring_carrier R /\
      ring_mul R (ring_pow R (q:D) k) (ring_pow R q (SUC k)) IN
      ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul R (ring_mul R (ring_pow R (q:D) k) (ring_pow R q (SUC k))) u
      IN ring_carrier R`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_divides R q
       (ring_add R (ring_add R (ring_mul R a1 a1)
                               (ring_mul R (ring_mul R (a1:D) b1) t))
                   (ring_mul R (ring_mul R b1 b1) nu))`
    MP_TAC THENL
     [REWRITE_TAC[ring_divides] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC] THEN
      EXISTS_TAC
       `ring_mul R (ring_mul R (ring_pow R q k) (ring_pow R (q:D) (SUC k)))
          u` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`R:D ring`; `K:C ring`; `h:D->C`;
        `ring_add (R:D ring) (ring_add R (ring_mul R a1 a1)
                                         (ring_mul R (ring_mul R a1 b1) t))
                             (ring_mul R (ring_mul R b1 b1) nu)`;
        `ring_mul (R:D ring) q
          (ring_mul R (ring_mul R (ring_pow R q k) (ring_pow R q (SUC k)))
             u)`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `a1:D`; `b1:D`;
                     `t:D`; `nu:D`] RING_HOMOMORPHISM_QUADRATIC_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REMOVE_THEN "ea" (SUBST1_TAC o SYM) THEN
      REMOVE_THEN "eb" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(R,K) (h:D->C)`);
                   MATCH_MP RING_HOMOMORPHISM_POW
                    (ASSUME `ring_homomorphism(R,K) (h:D->C)`)] THEN
      REMOVE_THEN "heq" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[ring_pow] THEN
      MATCH_MP_TAC ring4 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    REMOVE_THEN "hform" (MP_TAC o SPECL [`a1:D`; `b1:D`]) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_divides] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> X_CHOOSE_THEN `a2:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
                  (CONJUNCT2(CONJUNCT2 th)))
     (fun th -> X_CHOOSE_THEN `b2:D` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)
                  (CONJUNCT2(CONJUNCT2 th)))) THEN
    SUBGOAL_THEN
     `!z (z2:D). z IN ring_carrier K /\ z2 IN ring_carrier R /\
                 ring_mul K (ring_pow K ((h:D->C) q) (SUC k)) z =
                 h(ring_mul R q z2)
                 ==> ring_mul K (ring_pow K (h q) k) z IN
                     IMAGE h (ring_carrier R)`
    (LABEL_TAC "down") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `z2:D` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [`K:C ring`; `(h:D->C) q`] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      SUBGOAL_THEN
       `ring_mul K ((h:D->C) q) (ring_mul K (ring_pow K (h q) k) z) =
        ring_mul K (ring_pow K (h q) (SUC k)) z`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_pow] THEN ASM_SIMP_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
                    (ASSUME `ring_homomorphism(R,K) (h:D->C)`)];
      ALL_TAC] THEN
    REMOVE_THEN "min" (MP_TAC o SPEC `k:num`) THEN
    REWRITE_TAC[ARITH_RULE `k < SUC k`] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    CONJ_TAC THEN USE_THEN "down" MATCH_MP_TAC THENL
     [EXISTS_TAC `a2:D`; EXISTS_TAC `b2:D`] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num) (n:num)
      (gm:B^2^2) (ug:B) (Yg:B^2^2) (dl:C^2^2).
          field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          ring_irreducible R p /\ ring_irreducible R' (j' p) /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < n /\
          (!x. x IN ring_carrier R' /\
               ~(ring_coset R' (ideal_generated R' {j' p}) x =
                 ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
               ==> ring_unit R' x) /\
          gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
          ring_matrix R Yg /\
          gm = ring_matrix_add R (ring_matrix_scalar R ug)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                   /\
          (!(t:D->bool) (v:(D->bool)^2).
              t IN ring_carrier(quotient_ring R' (ideal_generated R' {j' p})) /\
              ring_vector (quotient_ring R' (ideal_generated R' {j' p})) v /\
              ring_matrix_vector_mul
                (quotient_ring R' (ideal_generated R' {j' p}))
                (ring_matrix_map (ring_coset R' (ideal_generated R' {j' p}))
                   (ring_matrix_map j' Yg)) v =
              (lambda i. ring_mul (quotient_ring R' (ideal_generated R' {j' p}))
                           t (v$i))
              ==> v = lambda i.
                        ring_0
                          (quotient_ring R' (ideal_generated R' {j' p}))) /\
          dl IN group_carrier(general_linear_group K') /\
          sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n dl =
          ring_matrix_map j (ring_matrix_map h gm)
          ==> ?d0. d0 IN group_carrier(general_linear_group R') /\
                   ring_matrix_map h' d0 = dl /\
                   sigma_norm_pow (general_linear_group R') (ring_matrix_map s')
                     n d0 =
                   ring_matrix_map j' gm`,
    REPEAT GEN_TAC THEN
    INTRO_TAC "ff dv fs lh la ir is sr sj it np hu gg ug yg ge ha dg nm" THEN
    USE_THEN "lh"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
    USE_THEN "la"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
    USE_THEN "dv" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
    USE_THEN "ff"
     (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    USE_THEN "fs"
     (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    SUBGOAL_THEN `ring_homomorphism(K',K') (s:C->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:B) IN ring_carrier R /\ (j':B->D) p IN ring_carrier R' /\
      ~((j':B->D) p = ring_0 R')`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "ir" MP_TAC THEN USE_THEN "is" MP_TAC THEN
      REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ug" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN `ring_matrix R (gm:B^2^2) /\ ring_matrix K' (dl:C^2^2)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "gg" MP_TAC THEN USE_THEN "dg" MP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2)) /\
      ring_matrix K' (ring_matrix_map (h':D->C) (ring_matrix_map j' Yg)) /\
      ring_matrix K (ring_matrix_map (h:B->A) (gm:B^2^2)) /\
      ring_matrix R' (ring_matrix_map j' gm)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THENL
       [EXISTS_TAC `R:B ring`; EXISTS_TAC `R':D ring`; EXISTS_TAC `R:B ring`;
        EXISTS_TAC `R:B ring`] THEN
      CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(j':B->D) ug IN ring_carrier R' /\
      (h':D->C) (j' ug) IN ring_carrier K' /\
      (h':D->C) (j' p) IN ring_carrier K' /\
      ~((h':D->C) (j' p) = ring_0 K')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow K' ((h':D->C) ((j':B->D) p)) d IN ring_carrier K' /\
      ~(ring_pow K' ((h':D->C) ((j':B->D) p)) d = ring_0 K')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (gm:B^2^2)) =
      ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) gm)`
    (LABEL_TAC "jh") THENL
     [TRANS_TAC EQ_TRANS
       `ring_matrix_map (\x. (h':D->C) ((j':B->D) x)) (gm:B^2^2)` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN
      (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:C->C) (ring_matrix_map (j:A->C)
         (ring_matrix_map (h:B->A) (gm:B^2^2))) =
      ring_matrix_map j (ring_matrix_map h gm)`
    (LABEL_TAC "sjh") THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `K:A ring` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sj" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (gm:B^2^2)) =
      ring_matrix_add K' (ring_matrix_scalar K' ((h':D->C) ((j':B->D) ug)))
        (ring_matrix_mul K'
           (ring_matrix_scalar K' (ring_pow K' (h' (j' p)) d))
           (ring_matrix_map h' (ring_matrix_map j' (Yg:B^2^2))))`
    (LABEL_TAC "nf") THENL
     [USE_THEN "jh" SUBST1_TAC THEN USE_THEN "ge" SUBST1_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `p:B`; `Yg:B^2^2`;
                     `ug:B`; `d:num`] UOC_MAP_DEPTH_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ge" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                   `n:num`; `gm:B^2^2`; `dl:C^2^2`]
                     LATTICE_INTEGRAL_DET_UNIT_OF_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:D`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw"))) THEN
    SUBGOAL_THEN
     `ring_unit R' ((ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2) /\
      ~((ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2 = ring_0 R')`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MAT2_ANISOTROPIC_OFFDIAG THEN
      EXISTS_TAC `(j':B->D) p` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2)))$1$2 =
        ring_0 K')`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h':D->C`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`;
                     `1:num`; `2:num`] RING_MATRIX_MAP_COMPONENT) THEN
      REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                     `(ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul K' (dl:C^2^2)
        (ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))) =
      ring_matrix_mul K' (ring_matrix_map h' (ring_matrix_map j' Yg)) dl`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`K':C ring`; `s:C->C`; `n:num`; `dl:C^2^2`;
        `(h':D->C) ((j':B->D) ug)`; `ring_pow K' ((h':D->C) ((j':B->D) p)) d`;
        `ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))`]
        SIGMA_NORM_POW_PENCIL_COMMUTE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sjh" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nf" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`K':C ring`;
      `ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
      `dl:C^2^2`] RING_MAT2_COMMUTANT_OFFDIAG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "de"))))) THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
      RING_MATRIX_TRACE_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
      RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))
        IN ring_carrier R' /\
      ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))
        IN ring_carrier R'`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_MATRIX_DET; ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h':D->C) (ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2)))
        IN ring_carrier K' /\
      (h':D->C) (ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2)))
        IN ring_carrier K'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add K'
        (ring_add K' (ring_mul K' a a)
           (ring_mul K' (ring_mul K' a b)
              ((h':D->C)
                 (ring_matrix_trace R' (ring_matrix_map (j':B->D) Yg)))))
        (ring_mul K' (ring_mul K' b b)
           (h' (ring_matrix_det R' (ring_matrix_map j' (Yg:B^2^2))))) =
      h' (w:D)`
    ASSUME_TAC THENL
     [USE_THEN "hw" (SUBST1_TAC o SYM) THEN USE_THEN "de" SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_ASSOC THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
      LFS_ANISOTROPIC_FORM_DIVIDES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
      `ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
      `w:D`; `a:C`; `b:C`] LFS_FORM_UNIT_INTEGRAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `a0:D` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `b0:D` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `?d0:D^2^2. d0 = ring_matrix_add R' (ring_matrix_scalar R' a0)
                        (ring_matrix_mul R' (ring_matrix_scalar R' b0)
                           (ring_matrix_map (j':B->D) (Yg:B^2^2)))`
    (X_CHOOSE_THEN `d0:D^2^2` (LABEL_TAC "dd")) THENL
     [MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix R' (d0:D^2^2)` ASSUME_TAC THENL
     [USE_THEN "dd" SUBST1_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (h':D->C) (d0:D^2^2) = dl` (LABEL_TAC "md")
    THENL
     [USE_THEN "dd" SUBST1_TAC THEN USE_THEN "de" SUBST1_TAC THEN
      MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
        (ASSUME `ring_homomorphism(R':D ring,K':C ring) h'`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_det R' (d0:D^2^2) = w` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                     `ring_matrix_det R' (d0:D^2^2)`; `w:D`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_DET; RING_UNIT_IN_CARRIER];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `d0:D^2^2`]
        RING_MATRIX_DET_MAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "md" SUBST1_TAC THEN USE_THEN "hw" ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "dd" (K ALL_TAC) THEN
    SUBGOAL_THEN `(d0:D^2^2) IN group_carrier(general_linear_group R')`
    ASSUME_TAC THENL
     [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `d0:D^2^2` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "md" ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `n:num`; `d0:D^2^2`] SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "md" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "jh" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`;
      `sigma_norm_pow (general_linear_group R') (ring_matrix_map (s':D->D)) n
         (d0:D^2^2)`;
      `ring_matrix_map (j':B->D) (gm:B^2^2)`] RING_MATRIX_MAP_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* The integral descent of the twisted norm for an Eisenstein matrix. *)
let SIGMA_NORM_POW_INTEGRAL_DESCENT_EISENSTEIN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num) (n:num)
    (gm:B^2^2) (ug:B) (Yg:B^2^2) (wg:B) (dl:C^2^2).
        field_of_fractions (R,K) h /\
        DVR R' /\ field_of_fractions (R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        lattice_integral_aut ((R',K'),h') (s,s') /\
        ring_irreducible R p /\ ring_irreducible R' (j' p) /\
        (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
        (!x. x IN ring_carrier K ==> s(j x) = j x) /\
        (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < n /\
        (!x. x IN ring_carrier R' /\
             ~(ring_coset R' (ideal_generated R' {j' p}) x =
               ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
             ==> ring_unit R' x) /\
        gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
        ring_matrix R Yg /\
        gm = ring_matrix_add R (ring_matrix_scalar R ug)
               (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                 /\
        ring_unit R wg /\ ring_matrix_det R Yg = ring_mul R p wg /\
        ring_divides R p (ring_matrix_trace R Yg) /\
        dl IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n dl =
        ring_matrix_map j (ring_matrix_map h gm)
        ==> ?d0. d0 IN group_carrier(general_linear_group R') /\
                 ring_matrix_map h' d0 = dl /\
                 sigma_norm_pow (general_linear_group R') (ring_matrix_map s')
                   n d0 =
                 ring_matrix_map j' gm`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "ff dv fs lh la ir is sr sj it np hu gg ug yg ge ew ed et dg nm" THEN
  USE_THEN "lh"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
  USE_THEN "la"
   (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
  USE_THEN "dv" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  USE_THEN "ff"
   (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  USE_THEN "fs"
   (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `ring_homomorphism(K',K') (s:C->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:B) IN ring_carrier R /\ (j':B->D) p IN ring_carrier R' /\
    ~((j':B->D) p = ring_0 R')`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ir" MP_TAC THEN USE_THEN "is" MP_TAC THEN
    REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ug" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_matrix R (gm:B^2^2) /\ ring_matrix K' (dl:C^2^2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "gg" MP_TAC THEN USE_THEN "dg" MP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2)) /\
    ring_matrix K' (ring_matrix_map (h':D->C) (ring_matrix_map j' Yg)) /\
    ring_matrix K (ring_matrix_map (h:B->A) (gm:B^2^2)) /\
    ring_matrix R' (ring_matrix_map j' gm)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THENL
     [EXISTS_TAC `R:B ring`; EXISTS_TAC `R':D ring`; EXISTS_TAC `R:B ring`;
      EXISTS_TAC `R:B ring`] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j':B->D) ug IN ring_carrier R' /\
    (h':D->C) (j' ug) IN ring_carrier K' /\
    (h':D->C) (j' p) IN ring_carrier K' /\
    ~((h':D->C) (j' p) = ring_0 K')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow K' ((h':D->C) ((j':B->D) p)) d IN ring_carrier K' /\
    ~(ring_pow K' ((h':D->C) ((j':B->D) p)) d = ring_0 K')`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (gm:B^2^2)) =
    ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) gm)`
  (LABEL_TAC "jh") THENL
   [TRANS_TAC EQ_TRANS
     `ring_matrix_map (\x. (h':D->C) ((j':B->D) x)) (gm:B^2^2)` THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN
    (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s:C->C) (ring_matrix_map (j:A->C)
       (ring_matrix_map (h:B->A) (gm:B^2^2))) =
    ring_matrix_map j (ring_matrix_map h gm)`
  (LABEL_TAC "sjh") THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `K:A ring` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sj" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (gm:B^2^2)) =
    ring_matrix_add K' (ring_matrix_scalar K' ((h':D->C) ((j':B->D) ug)))
      (ring_matrix_mul K'
         (ring_matrix_scalar K' (ring_pow K' (h' (j' p)) d))
         (ring_matrix_map h' (ring_matrix_map j' (Yg:B^2^2))))`
  (LABEL_TAC "nf") THENL
   [USE_THEN "jh" SUBST1_TAC THEN USE_THEN "ge" SUBST1_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `p:B`; `Yg:B^2^2`;
                   `ug:B`; `d:num`] UOC_MAP_DEPTH_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ge" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                 `n:num`; `gm:B^2^2`; `dl:C^2^2`]
                   LATTICE_INTEGRAL_DET_UNIT_OF_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:D`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw"))) THEN
  SUBGOAL_THEN
   `integral_domain (R':D ring) /\ ring_prime R' ((j':B->D) p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PID_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_EQ_PRIME) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2 IN ring_carrier R' /\
    ~((ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2 = ring_0 R')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2))` THEN
      SIMP_TAC[RING_MATRIX_2_COMPONENTS];
      MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`; `(j':B->D) wg`;
                     `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
        RING_MAT2_EISENSTEIN_OFFDIAG) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
           EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
          MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Yg:B^2^2`]
             RING_MATRIX_DET_MAP) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
           USE_THEN "ed" SUBST1_TAC THEN
           MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
             (ASSUME `ring_homomorphism(R,R') (j':B->D)`)) THEN
           ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
          MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Yg:B^2^2`]
             RING_MATRIX_TRACE_MAP) THEN
           ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
           MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
           EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2)))$1$2 =
      ring_0 K')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h':D->C`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`;
                   `1:num`; `2:num`] RING_MATRIX_MAP_COMPONENT) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                   `(ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul K' (dl:C^2^2)
      (ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))) =
    ring_matrix_mul K' (ring_matrix_map h' (ring_matrix_map j' Yg)) dl`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`K':C ring`; `s:C->C`; `n:num`; `dl:C^2^2`;
      `(h':D->C) ((j':B->D) ug)`; `ring_pow K' ((h':D->C) ((j':B->D) p)) d`;
      `ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))`]
      SIGMA_NORM_POW_PENCIL_COMMUTE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sjh" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nf" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K':C ring`;
    `ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
    `dl:C^2^2`] RING_MAT2_COMMUTANT_OFFDIAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "de"))))) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                 `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
    RING_MATRIX_TRACE_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                 `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
    RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))
      IN ring_carrier R' /\
    ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))
      IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_DET; ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h':D->C) (ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2)))
      IN ring_carrier K' /\
    (h':D->C) (ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2)))
      IN ring_carrier K'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add K'
      (ring_add K' (ring_mul K' a a)
         (ring_mul K' (ring_mul K' a b)
            ((h':D->C)
               (ring_matrix_trace R' (ring_matrix_map (j':B->D) Yg)))))
      (ring_mul K' (ring_mul K' b b)
         (h' (ring_matrix_det R' (ring_matrix_map j' (Yg:B^2^2))))) =
    h' (w:D)`
  ASSUME_TAC THENL
   [USE_THEN "hw" (SUBST1_TAC o SYM) THEN USE_THEN "de" SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_ASSOC THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `(j':B->D) p`;
    `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
    `ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
    `(j':B->D) wg`] RING_EISENSTEIN_FORM_DIVIDES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Yg:B^2^2`]
         RING_MATRIX_TRACE_MAP) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
       MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
       EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
       EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Yg:B^2^2`]
         RING_MATRIX_DET_MAP) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
       USE_THEN "ed" SUBST1_TAC THEN
       MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
         (ASSUME `ring_homomorphism(R,R') (j':B->D)`)) THEN
       ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
    `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
    `ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
    `w:D`; `a:C`; `b:C`] LFS_FORM_UNIT_INTEGRAL_SQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a0:D` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b0:D` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?d0:D^2^2. d0 = ring_matrix_add R' (ring_matrix_scalar R' a0)
                      (ring_matrix_mul R' (ring_matrix_scalar R' b0)
                         (ring_matrix_map (j':B->D) (Yg:B^2^2)))`
  (X_CHOOSE_THEN `d0:D^2^2` (LABEL_TAC "dd")) THENL
   [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix R' (d0:D^2^2)` ASSUME_TAC THENL
   [USE_THEN "dd" SUBST1_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map (h':D->C) (d0:D^2^2) = dl` (LABEL_TAC "md")
  THENL
   [USE_THEN "dd" SUBST1_TAC THEN USE_THEN "de" SUBST1_TAC THEN
    MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
      (ASSUME `ring_homomorphism(R':D ring,K':C ring) h'`)) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_det R' (d0:D^2^2) = w` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                   `ring_matrix_det R' (d0:D^2^2)`; `w:D`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_DET; RING_UNIT_IN_CARRIER];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `d0:D^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "md" SUBST1_TAC THEN USE_THEN "hw" ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "dd" (K ALL_TAC) THEN
  SUBGOAL_THEN `(d0:D^2^2) IN group_carrier(general_linear_group R')`
  ASSUME_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `d0:D^2^2` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "md" ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                 `n:num`; `d0:D^2^2`] SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "md" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "jh" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R':D ring`; `K':C ring`; `h':D->C`;
    `sigma_norm_pow (general_linear_group R') (ring_matrix_map (s':D->D)) n
       (d0:D^2^2)`;
    `ring_matrix_map (j':B->D) (gm:B^2^2)`] RING_MATRIX_MAP_INJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let SIGMA_NORM_POW_EISENSTEIN_PENCIL = prove
 (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B) (d:num) (n:num)
    (gm:B^2^2) (ug:B) (Yg:B^2^2) (wg:B) (d0:D^2^2).
        DVR R' /\ ring_homomorphism(R,R') j' /\
        ring_homomorphism(R',R') s' /\
        p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
        (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
        (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
        gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
        ring_matrix R Yg /\
        gm = ring_matrix_add R (ring_matrix_scalar R ug)
               (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                 /\
        ring_unit R wg /\ ring_matrix_det R Yg = ring_mul R p wg /\
        ring_divides R p (ring_matrix_trace R Yg) /\
        d0 IN group_carrier(general_linear_group R') /\
        sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n d0 =
        ring_matrix_map j' gm
        ==> ?a b. ring_unit R' a /\ b IN ring_carrier R' /\
                  d0 = ring_matrix_add R' (ring_matrix_scalar R' a)
                         (ring_matrix_mul R' (ring_matrix_scalar R' b)
                            (ring_matrix_map j' Yg))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "dv jh sh pc is sr it gg ug yg ge ew ed et dg nm" THEN
  SUBGOAL_THEN
   `integral_domain (R':D ring) /\ ring_prime R' ((j':B->D) p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dv" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PID_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_EQ_PRIME) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j':B->D) p IN ring_carrier R' /\ ~((j':B->D) p = ring_0 R') /\
    ~ring_unit R' ((j':B->D) p)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "is" MP_TAC THEN REWRITE_TAC[ring_irreducible] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "ug" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN `ring_matrix R (gm:B^2^2)` ASSUME_TAC THENL
   [USE_THEN "gg" MP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R' (d0:D^2^2) /\ ring_unit R' (ring_matrix_det R' d0)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "dg" MP_TAC THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2)) /\
    (j':B->D) ug IN ring_carrier R' /\
    ring_pow R' ((j':B->D) p) d IN ring_carrier R' /\
    ~(ring_pow R' ((j':B->D) p) d = ring_0 R')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_POW];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j':B->D) (gm:B^2^2) =
    ring_matrix_add R' (ring_matrix_scalar R' ((j':B->D) ug))
      (ring_matrix_mul R' (ring_matrix_scalar R' (ring_pow R' (j' p) d))
         (ring_matrix_map j' (Yg:B^2^2)))`
  (LABEL_TAC "nf") THENL
   [USE_THEN "ge" SUBST1_TAC THEN MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (gm:B^2^2)) =
    ring_matrix_map j' gm`
  (LABEL_TAC "sjh") THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sr" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R' (d0:D^2^2) (ring_matrix_map (j':B->D) (Yg:B^2^2)) =
    ring_matrix_mul R' (ring_matrix_map j' Yg) d0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`R':D ring`; `s':D->D`; `n:num`; `d0:D^2^2`; `(j':B->D) ug`;
      `ring_pow R' ((j':B->D) p) d`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
      SIGMA_NORM_POW_PENCIL_COMMUTE) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "sjh" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nf" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2)) =
    ring_mul R' (j' p) (j' wg)`
  (LABEL_TAC "dt") THENL
   [MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Yg:B^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ed" SUBST1_TAC THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(R,R') (j':B->D)`)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R' ((j':B->D) p)
      (ring_matrix_trace R' (ring_matrix_map j' (Yg:B^2^2))) /\
    ring_unit R' ((j':B->D) wg)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Yg:B^2^2`]
        RING_MATRIX_TRACE_MAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2 IN ring_carrier R' /\
    (ring_matrix_map (j':B->D) (Yg:B^2^2))$2$1 IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2))` THEN
    SIMP_TAC[RING_MATRIX_2_COMPONENTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`; `(j':B->D) wg`;
                 `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
    RING_MAT2_EISENSTEIN_OFFDIAG_NDIVIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `ring_unit R' ((ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2) \/
      ring_unit R' ((ring_matrix_map (j':B->D) (Yg:B^2^2))$2$1)`
    ASSUME_TAC THENL
     [MP_TAC th THEN MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC UOC_DVR_NDIVIDES_UNIT THEN
      EXISTS_TAC `(j':B->D) p` THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  MP_TAC(ISPECL [`R':D ring`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`;
                 `d0:D^2^2`] RING_MAT2_COMMUTANT_UNIT_OFFDIAG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `b:D`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "de"))))) THEN
  MAP_EVERY EXISTS_TAC [`a:D`; `b:D`] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ring_divides R' ((j':B->D) p) (a:D)` THENL
   [ALL_TAC;
    MATCH_MP_TAC UOC_DVR_NDIVIDES_UNIT THEN EXISTS_TAC `(j':B->D) p` THEN
    ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `~ring_unit R' ((j':B->D) p)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  REWRITE_TAC[RING_UNIT_DIVIDES] THEN MATCH_MP_TAC RING_DIVIDES_TRANS THEN
  EXISTS_TAC `ring_matrix_det R' (d0:D^2^2)` THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[GSYM RING_UNIT_DIVIDES] THEN FIRST_ASSUM ACCEPT_TAC]
  THEN
  USE_THEN "de" SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2] THEN
  MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_DIVIDES_LMUL THEN
    ASM_SIMP_TAC[RING_MUL; RING_DIVIDES_RMUL; RING_DIVIDES_REFL;
                 RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* Even descent: pencils and quadratic roots.                                *)
(* ------------------------------------------------------------------------- *)

let RING_PRIME_QUADRATIC_ROOTS_DIVIDES = prove
 (`!(r:A ring) (q:A) (t:A) (nu:A) (s:A) (s2:A).
        ring_prime r q /\ t IN ring_carrier r /\ nu IN ring_carrier r /\
        s IN ring_carrier r /\ s2 IN ring_carrier r /\
        ring_divides r q
         (ring_add r (ring_sub r (ring_mul r s s) (ring_mul r t s)) nu) /\
        ring_divides r q
         (ring_add r (ring_sub r (ring_mul r s2 s2) (ring_mul r t s2)) nu) /\
        ~ring_divides r q (ring_sub r s s2)
        ==> ring_divides r q (ring_sub r (ring_add r s s2) t) /\
            ring_divides r q (ring_sub r (ring_mul r s s2) nu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_PRIME_IN_CARRIER); ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub (r:A ring) s s2 IN ring_carrier r /\
    ring_sub (r:A ring) (ring_add r s s2) t IN ring_carrier r`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_divides (r:A ring) q (ring_sub r (ring_add r s s2) t)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_divides (r:A ring) q
       (ring_mul r (ring_sub r s s2) (ring_sub r (ring_add r s s2) t))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul (r:A ring) (ring_sub r s s2)
          (ring_sub r (ring_add r s s2) t) =
        ring_sub r
         (ring_add r (ring_sub r (ring_mul r s s) (ring_mul r t s)) nu)
         (ring_add r (ring_sub r (ring_mul r s2 s2) (ring_mul r t s2)) nu)`
      SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub (r:A ring) (ring_mul r s s2) nu =
    ring_sub r (ring_mul r s (ring_sub r (ring_add r s s2) t))
     (ring_add r (ring_sub r (ring_mul r s s) (ring_mul r t s)) nu)`
  SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[]);;

let RING_MAT2_PENCIL_MUL = prove
 (`!(r:A ring) (Y:A^2^2) (a:A) (b:A) (c:A) (d:A).
        ring_matrix r Y /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_matrix_add r (ring_matrix_scalar r a)
                 (ring_matrix_mul r (ring_matrix_scalar r b) Y))
              (ring_matrix_add r (ring_matrix_scalar r c)
                 (ring_matrix_mul r (ring_matrix_scalar r d) Y)) =
            ring_matrix_add r
              (ring_matrix_scalar r
                 (ring_sub r (ring_mul r a c)
                    (ring_mul r (ring_mul r b d) (ring_matrix_det r Y))))
              (ring_matrix_mul r
                 (ring_matrix_scalar r
                    (ring_add r (ring_add r (ring_mul r a d) (ring_mul r b c))
                       (ring_mul r (ring_mul r b d) (ring_matrix_trace r Y))))
                 Y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(Y:A^2^2)$1$1 IN ring_carrier r /\ Y$1$2 IN ring_carrier r /\
    Y$2$1 IN ring_carrier r /\ Y$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace r (Y:A^2^2) IN ring_carrier r /\
    ring_matrix_det r (Y:A^2^2) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_mul r a c)
      (ring_mul r (ring_mul r b d) (ring_matrix_det r (Y:A^2^2)))
    IN ring_carrier r /\
    ring_add r (ring_add r (ring_mul r a d) (ring_mul r b c))
      (ring_mul r (ring_mul r b d) (ring_matrix_trace r (Y:A^2^2)))
    IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                 MATCH_MP_TAC RING_MUL; CONJ_TAC]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_add r (ring_matrix_scalar r a)
      (ring_matrix_mul r (ring_matrix_scalar r b) (Y:A^2^2))) /\
    ring_matrix r (ring_matrix_add r (ring_matrix_scalar r c)
      (ring_matrix_mul r (ring_matrix_scalar r d) (Y:A^2^2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  GEN_REWRITE_TAC BINOP_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_2] THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; RING_MATRIX_SCALAR_COMPONENT;
               RING_MATRIX_MUL_SCALAR; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let RING_MAT2_PENCIL_MUL_SYM = prove
 (`!(r:A ring) (Y:A^2^2) (a:A) (b:A) (c:A) (d:A).
        ring_matrix r Y /\ a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_matrix_mul r
              (ring_matrix_add r (ring_matrix_scalar r a)
                 (ring_matrix_mul r (ring_matrix_scalar r b) Y))
              (ring_matrix_add r (ring_matrix_scalar r c)
                 (ring_matrix_mul r (ring_matrix_scalar r d) Y)) =
            ring_matrix_mul r
              (ring_matrix_add r (ring_matrix_scalar r c)
                 (ring_matrix_mul r (ring_matrix_scalar r d) Y))
              (ring_matrix_add r (ring_matrix_scalar r a)
                 (ring_matrix_mul r (ring_matrix_scalar r b) Y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace r (Y:A^2^2) IN ring_carrier r /\
    ring_matrix_det r (Y:A^2^2) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_PENCIL_MUL] THEN
  BINOP_TAC THENL
   [AP_TERM_TAC THEN RING_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN RING_TAC]);;

let RING_MAT2_PENCIL_SCALAR_MUL = prove
 (`!(r:A ring) (Y:A^2^2) (c:A) (a:A) (b:A).
        ring_matrix r Y /\ c IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
              (ring_matrix_add r (ring_matrix_scalar r a)
                 (ring_matrix_mul r (ring_matrix_scalar r b) Y)) =
            ring_matrix_add r (ring_matrix_scalar r (ring_mul r c a))
              (ring_matrix_mul r (ring_matrix_scalar r (ring_mul r c b)) Y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(Y:A^2^2)$1$1 IN ring_carrier r /\ Y$1$2 IN ring_carrier r /\
    Y$2$1 IN ring_carrier r /\ Y$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_matrix]) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_add r (ring_matrix_scalar r a)
      (ring_matrix_mul r (ring_matrix_scalar r b) (Y:A^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_ADD THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `c:A`;
    `ring_matrix_add r (ring_matrix_scalar r a)
      (ring_matrix_mul r (ring_matrix_scalar r b) (Y:A^2^2))`]
   RING_MATRIX_MUL_SCALAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  GEN_REWRITE_TAC BINOP_CONV [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; RING_MATRIX_ADD_COMPONENT;
               RING_MATRIX_SCALAR_COMPONENT; RING_MATRIX_MUL_SCALAR;
               RING_MUL; DIMINDEX_2; ARITH] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let RING_MAT2_PENCIL_DET = prove
 (`!(r:A ring) (Y:A^2^2) (t:A).
        ring_matrix r Y /\ t IN ring_carrier r
        ==> ring_matrix_det r
              (ring_matrix_add r (ring_matrix_scalar r (ring_neg r t))
                (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r)) Y)) =
            ring_add r (ring_sub r (ring_mul r t t)
                          (ring_mul r (ring_matrix_trace r Y) t))
              (ring_matrix_det r Y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_trace r (Y:A^2^2) IN ring_carrier r /\
                ring_matrix_det r (Y:A^2^2) IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2; RING_NEG; RING_1] THEN
  RING_TAC);;

let FIELD_OF_FRACTIONS_MATRIX_MAP_GL = prove
 (`!(R:D ring) (K:C ring) (h:D->C) (M:D^2^2).
        field_of_fractions (R,K) h /\ ring_matrix R M /\
        ~(ring_matrix_det R M = ring_0 R)
        ==> ring_matrix_map h M IN group_carrier(general_linear_group K)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN `(h:D->C) (ring_matrix_det R (M:D^2^2)) IN ring_carrier K`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:D ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
    (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)) THEN
  STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                 `ring_matrix_det R (M:D^2^2)`] RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET]);;

let RING_MATRIX_MAP_PENCIL_COMMUTE = prove
 (`!(R:D ring) (K:C ring) (h:D->C) (Y:D^2^2) (x:D) (y:D) (u:D) (v:D).
        ring_homomorphism(R,K) h /\ ring_matrix R Y /\
        x IN ring_carrier R /\ y IN ring_carrier R /\
        u IN ring_carrier R /\ v IN ring_carrier R
        ==> group_mul (general_linear_group K)
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R x)
                 (ring_matrix_mul R (ring_matrix_scalar R y) Y)))
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R u)
                 (ring_matrix_mul R (ring_matrix_scalar R v) Y))) =
            group_mul (general_linear_group K)
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R u)
                 (ring_matrix_mul R (ring_matrix_scalar R v) Y)))
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R x)
                 (ring_matrix_mul R (ring_matrix_scalar R y) Y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  SUBGOAL_THEN
   `!x1 y1. x1 IN ring_carrier R /\ y1 IN ring_carrier R
            ==> ring_matrix R
                 (ring_matrix_add R (ring_matrix_scalar R x1)
                   (ring_matrix_mul R (ring_matrix_scalar R y1) (Y:D^2^2)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
    REWRITE_TAC[RING_MATRIX_MUL] THEN MATCH_MP_TAC RING_MATRIX_SCALAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
    (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)))) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RING_MAT2_PENCIL_MUL_SYM THEN
  ASM_REWRITE_TAC[]);;

(* Normalizing a pencil a + b W by sigma-conjugation (Eisenstein case). *)
let LFS_PENCIL_RESIDUE_ETA = prove
 (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (lam:D) (m:D)
    (bt:D) (Zz:D^2^2) (t:C) (n:num) (k:num) (d:num) (i0:num) (j0:num).
        integral_domain R /\ field L /\
        q IN ring_carrier R /\ ~(q = ring_0 R) /\
        ring_homomorphism(R,R) s /\ s q = q /\
        ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
        (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R q x) /\
        (!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ kap x = y) /\
        ring_homomorphism(L,L) f /\
        (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
        (!x. x IN ring_carrier L ==> ITER n f x = x) /\
        t IN ring_carrier L /\
        ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
        1 <= k /\ k + 1 <= d /\
        m IN ring_carrier R /\ lam IN ring_carrier R /\
        ~(kap lam = ring_0 L) /\ bt IN ring_carrier R /\ ring_matrix R Zz /\
        sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n
          (ring_matrix_add R (ring_matrix_scalar R lam)
            (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
              (ring_matrix_mul R (ring_matrix_scalar R bt) Zz))) =
        ring_matrix_add R (ring_matrix_scalar R m)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Zz) /\
        1 <= i0 /\ i0 <= 2 /\ 1 <= j0 /\ j0 <= 2 /\ ~(i0 = j0) /\
        ring_unit R (Zz$i0$j0) /\ s(Zz$i0$j0) = Zz$i0$j0
        ==> ?eta. eta IN ring_carrier R /\
                  ring_divides R q
                    (ring_add R bt (ring_mul R lam (ring_sub R (s eta) eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`; `f:C->C`;
                 `q:D`; `lam:D`; `m:D`;
                 `ring_matrix_mul R (ring_matrix_scalar R bt) (Zz:D^2^2)`;
                 `Zz:D^2^2`; `t:C`; `n:num`; `k:num`; `d:num`]
    LFS_CENTRAL_RESIDUE_SOLVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cm:D^2^2` (X_CHOOSE_THEN `s0:D`
    (X_CHOOSE_THEN `Qm:D^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (MP_TAC o SPECL [`i0:num`; `j0:num`]))))))) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; LAMBDA_BETA; DIMINDEX_2] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!X:D^2^2. ring_matrix R X ==> X$i0$j0 IN ring_carrier R`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:D->D) ((Cm:D^2^2)$i0$j0) IN ring_carrier R` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:D ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Zz:D^2^2)$i0$j0 IN ring_carrier R /\
    (Cm:D^2^2)$i0$j0 IN ring_carrier R /\
    (Qm:D^2^2)$i0$j0 IN ring_carrier R /\
    ring_inv R ((Zz:D^2^2)$i0$j0) IN ring_carrier R /\
    ring_mul R ((Zz:D^2^2)$i0$j0) (ring_inv R (Zz$i0$j0)) = ring_1 R /\
    (s:D->D) (ring_inv R ((Zz:D^2^2)$i0$j0)) = ring_inv R (Zz$i0$j0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV; MATCH_MP RING_HOMOMORPHISM_INV
      (ASSUME `ring_homomorphism(R,R) (s:D->D)`)];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul R ((Cm:D^2^2)$i0$j0) (ring_inv R ((Zz:D^2^2)$i0$j0))` THEN
  ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism(R,R) (s:D->D)`)] THEN
  SUBGOAL_THEN
   `ring_add R bt (ring_mul R lam (ring_sub R
      (ring_mul R ((s:D->D) ((Cm:D^2^2)$i0$j0))
         (ring_inv R ((Zz:D^2^2)$i0$j0)))
      (ring_mul R (Cm$i0$j0) (ring_inv R (Zz$i0$j0))))) =
    ring_mul R (ring_mul R q ((Qm:D^2^2)$i0$j0)) (ring_inv R (Zz$i0$j0))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(s:D->D) q IN ring_carrier R /\
      s((Zz:D^2^2)$i0$j0) IN ring_carrier R /\
      s(ring_inv R ((Zz:D^2^2)$i0$j0)) IN ring_carrier R`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; RING_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_REWRITE_TAC[RING_DIVIDES_REFL]);;

let LFS_PENCIL_RESIDUE_ETA_ZERO =
  let LFS_PENCIL_ZERO_ALG = prove
   (`!(L:C ring) a b c d.
        a IN ring_carrier L /\ b IN ring_carrier L /\
        c IN ring_carrier L /\ d IN ring_carrier L
        ==> ring_sub L (ring_mul L a c)
              (ring_mul L (ring_mul L b d) (ring_0 L)) = ring_mul L a c /\
            ring_add L (ring_add L (ring_mul L a d) (ring_mul L b c))
              (ring_mul L (ring_mul L b d) (ring_0 L)) =
            ring_add L (ring_mul L a d) (ring_mul L c b)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  prove
  (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (lam:D) (m:D)
     (bt:D) (Zz:D^2^2) (t:C) (n:num) (d:num) (i0:num) (j0:num).
        field L /\ q IN ring_carrier R /\
        ring_homomorphism(R,R) s /\
        ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
        (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R q x) /\
        (!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ kap x = y) /\
        ring_homomorphism(L,L) f /\
        (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
        (!x. x IN ring_carrier L ==> ITER n f x = x) /\
        t IN ring_carrier L /\
        ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
        1 <= d /\
        m IN ring_carrier R /\ lam IN ring_carrier R /\
        ~(kap lam = ring_0 L) /\ bt IN ring_carrier R /\ ring_matrix R Zz /\
        ring_matrix_map s Zz = Zz /\
        ring_divides R q (ring_matrix_trace R Zz) /\
        ring_divides R q (ring_matrix_det R Zz) /\
        sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n
          (ring_matrix_add R (ring_matrix_scalar R lam)
            (ring_matrix_mul R (ring_matrix_scalar R bt) Zz)) =
        ring_matrix_add R (ring_matrix_scalar R m)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Zz) /\
        1 <= i0 /\ i0 <= 2 /\ 1 <= j0 /\ j0 <= 2 /\ ~(i0 = j0) /\
        ring_unit R (Zz$i0$j0)
        ==> ?eta. eta IN ring_carrier R /\
                  ring_divides R q
                    (ring_add R bt (ring_mul R lam (ring_sub R (s eta) eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:D. x IN ring_carrier R ==> (kap:D->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN ring_carrier L ==> (f:C->C) x IN ring_carrier L`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `L:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:D. ring_divides R q x ==> (kap:D->C) x = ring_0 L`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`); RING_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> (Zz:D^2^2)$i$j IN ring_carrier R /\
              (f:C->C)((kap:D->C)(Zz$i$j)) = kap(Zz$i$j)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(Zz:D^2^2)$i$j IN ring_carrier R` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix R (Zz:D^2^2)` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s:D->D`; `Zz:D^2^2`; `i:num`; `j:num`]
      RING_MATRIX_MAP_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    (DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC(ASSUME
      `!x:D. x IN ring_carrier R ==> (kap:D->C)((s:D->D) x) = (f:C->C)(kap x)`)
     THEN ASM_REWRITE_TAC[] ORELSE
     NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix L (ring_matrix_map (kap:D->C) (Zz:D^2^2)) /\
    ring_matrix_map (f:C->C) (ring_matrix_map kap Zz) =
    ring_matrix_map kap Zz /\
    ring_matrix_det L (ring_matrix_map kap Zz) = ring_0 L /\
    ring_matrix_trace L (ring_matrix_map kap Zz) = ring_0 L`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_map; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `Zz:D^2^2`]
        RING_MATRIX_DET_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `Zz:D^2^2`]
        RING_MATRIX_TRACE_MAP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(kap:D->C) lam IN ring_carrier L /\ kap bt IN ring_carrier L /\
    kap m IN ring_carrier L`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`ring_1 (L:C ring)`;
    `\(x:C) (r:num). ring_mul L ((kap:D->C) lam) ((f:C->C) x)`]
   num_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN `Ps:num->C` STRIP_ASSUME_TAC) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`ring_0 (L:C ring)`;
    `\(x:C) (r:num). ring_add L (ring_mul L ((kap:D->C) lam) ((f:C->C) x))
                       (ring_mul L (f((Ps:num->C) r)) (kap(bt:D)))`]
   num_RECURSION)) THEN
  DISCH_THEN(X_CHOOSE_THEN `Qs:num->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!r. (Ps:num->C) r IN ring_carrier L /\ (Qs:num->C) r IN ring_carrier L`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[RING_0; RING_1] THEN CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL) THEN
           CONJ_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R (ring_matrix_add R (ring_matrix_scalar R lam)
      (ring_matrix_mul R (ring_matrix_scalar R bt) (Zz:D^2^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_ADD THEN REWRITE_TAC[RING_MATRIX_MUL] THEN
    MATCH_MP_TAC RING_MATRIX_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (kap:D->C)
      (ring_matrix_add R (ring_matrix_scalar R lam)
        (ring_matrix_mul R (ring_matrix_scalar R bt) (Zz:D^2^2))) =
    ring_matrix_add L (ring_matrix_scalar L (kap lam))
      (ring_matrix_mul L (ring_matrix_scalar L (kap bt))
        (ring_matrix_map kap Zz))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
      RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier L /\ b IN ring_carrier L
          ==> ring_matrix_map (f:C->C)
                (ring_matrix_add L (ring_matrix_scalar L a)
                  (ring_matrix_mul L (ring_matrix_scalar L b)
                    (ring_matrix_map (kap:D->C) (Zz:D^2^2)))) =
              ring_matrix_add L (ring_matrix_scalar L (f a))
                (ring_matrix_mul L (ring_matrix_scalar L (f b))
                  (ring_matrix_map kap Zz))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
      (ASSUME `ring_homomorphism(L:C ring,L) (f:C->C)`);
      RING_MATRIX_SCALAR; RING_MATRIX_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Nm:D^2^2. ring_matrix R Nm
         ==> ring_matrix_map (kap:D->C) (ring_matrix_map (s:D->D) Nm) =
             ring_matrix_map (f:C->C) (ring_matrix_map kap Nm)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_matrix_map (\x:D. (f:C->C)((kap:D->C) x)) (Nm:D^2^2)`
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:D ring` THEN ASM_SIMP_TAC[];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:D ring` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. ring_matrix R
          (sigma_norm_pow (general_linear_group R) (ring_matrix_map (s:D->D))
            r (ring_matrix_add R (ring_matrix_scalar R lam)
                (ring_matrix_mul R (ring_matrix_scalar R bt) (Zz:D^2^2)))) /\
        ring_matrix_map (kap:D->C)
          (sigma_norm_pow (general_linear_group R) (ring_matrix_map s)
            r (ring_matrix_add R (ring_matrix_scalar R lam)
                (ring_matrix_mul R (ring_matrix_scalar R bt) Zz))) =
        ring_matrix_add L (ring_matrix_scalar L ((Ps:num->C) r))
          (ring_matrix_mul L (ring_matrix_scalar L ((Qs:num->C) r))
            (ring_matrix_map kap Zz))`
  (LABEL_TAC "nrm") THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1] THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`] RING_MATRIX_MAP_1)
      THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_0] THEN
      UNDISCH_TAC `ring_matrix L (ring_matrix_map (kap:D->C) (Zz:D^2^2))` THEN
      REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
      SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1; ring_matrix_add;
               ring_matrix_scalar; DIMINDEX_2] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0; RING_1;
        RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA; DIMINDEX_2;
        MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
        MATCH_MP RING_HOMOMORPHISM_1
          (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)];
      POP_ASSUM STRIP_ASSUME_TAC THEN
      REWRITE_TAC[sigma_norm_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_MUL] THEN
      SUBGOAL_THEN
       `ring_matrix R (ring_matrix_map (s:D->D)
          (sigma_norm_pow (general_linear_group R) (ring_matrix_map s) r
            (ring_matrix_add R (ring_matrix_scalar R lam)
              (ring_matrix_mul R (ring_matrix_scalar R bt) (Zz:D^2^2)))))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(f:C->C)((Ps:num->C) r) IN ring_carrier L /\
        f((Qs:num->C) r) IN ring_carrier L`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
        (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
        RING_MAT2_PENCIL_MUL; LFS_PENCIL_ZERO_ALG]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kap:D->C)(ring_pow R q d) = ring_0 L` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`); RING_POW_ZERO;
      ARITH_RULE `1 <= (d:num) ==> ~(d = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Zz:D^2^2)$i0$j0 IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(kap:D->C)((Zz:D^2^2)$i0$j0) IN ring_carrier L /\
    (ring_matrix_map kap Zz)$i0$j0 = kap(Zz$i0$j0) /\
    ~(kap(Zz$i0$j0) = ring_0 L)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2] THEN
    MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `(Zz:D^2^2)$i0$j0`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul L ((Qs:num->C) n) ((kap:D->C)((Zz:D^2^2)$i0$j0)) = ring_0 L`
  ASSUME_TAC THENL
   [REMOVE_THEN "nrm" (MP_TAC o CONJUNCT2 o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
      RING_MATRIX_SCALAR; RING_MATRIX_MUL; RING_POW] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\M:C^2^2. M$i0$j0`) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_0; ring_matrix_add;
      ring_matrix_scalar; LAMBDA_BETA; DIMINDEX_2; RING_MUL_LZERO;
      RING_ADD_LZERO; RING_MUL] THEN
    (DISCH_THEN(ACCEPT_TAC o SYM) ORELSE
     NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `(Qs:num->C) n = ring_0 L` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_mul L ((Qs:num->C) n) ((kap:D->C)((Zz:D^2^2)$i0$j0)) = ring_0 L`
    THEN ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((Ps:num->C) n = ring_0 L)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `(kap:D->C) lam`; `Ps:num->C`]
      LFS_SPN_NONZERO) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:C ring`; `f:C->C`; `(kap:D->C) lam`; `ring_inv L ((kap:D->C) lam)`;
    `(kap:D->C) bt`; `Ps:num->C`; `Qs:num->C`;
    `\r. ring_sum (L:C ring) {k | k < r}
           (\k. ITER k (f:C->C) (ring_mul L (ring_inv L ((kap:D->C) lam))
                                            (kap(bt:D))))`]
   LFS_FOM_SEQ) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_INV];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_MUL_RINV];
      GEN_TAC THEN ASM_SIMP_TAC[RING_SUM];
      ASM_REWRITE_TAC[];
      REWRITE_TAC[NUMSEG_CLAUSES_LT; CONJUNCT1 RING_SUM_CLAUSES];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_ITER_SUM_STEP THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV]];
    DISCH_THEN(MP_TAC o SYM o SPEC `n:num`)] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
               RING_SUM] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`L:C ring`; `f:C->C`; `n:num`; `t:C`; `(kap:D->C) lam`;
                 `ring_0 (L:C ring)`; `ring_0 (L:C ring)`; `(kap:D->C) bt`]
    LFS_COCYCLE_SOLVE) THEN
  ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `c:C` (ASSUME
   `!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ (kap:D->C) x = y`))
  THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta:D` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `eta:D` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(s:D->D) eta IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub R ((s:D->D) eta) eta IN ring_carrier R` ASSUME_TAC
  THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R lam (ring_sub R ((s:D->D) eta) eta) IN ring_carrier R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC(ASSUME
   `!x. x IN ring_carrier R /\ (kap:D->C) x = ring_0 L
        ==> ring_divides R q x`) THEN
  ASM_SIMP_TAC[RING_ADD;
    MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
    MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
    MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`)]);;

let LFS_PENCIL_ONE_ADD_INV =
  let PENCIL_EQ = prove
   (`!(R:D ring) (W:D^2^2) (c1:D) (c2:D) (c3:D) (c4:D).
        c1 = c3 /\ c2 = c4
        ==> ring_matrix_add R (ring_matrix_scalar R c1)
              (ring_matrix_mul R (ring_matrix_scalar R c2) W) =
            ring_matrix_add R (ring_matrix_scalar R c3)
              (ring_matrix_mul R (ring_matrix_scalar R c4) W)`,
    SIMP_TAC[]) in
  let PENCIL_ONE = prove
   (`!(R:D ring) (W:D^2^2).
        ring_matrix R W
        ==> ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_0 R)) W) =
            ring_matrix_1 R`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_0] THEN
    UNDISCH_TAC `ring_matrix R (W:D^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_1; ring_matrix_add;
             ring_matrix_scalar; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_0; RING_1]) in
  let PENCIL_W = prove
   (`!(R:D ring) (W:D^2^2).
        ring_matrix R W
        ==> ring_matrix_add R (ring_matrix_scalar R (ring_0 R))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) W) = W`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; RING_1] THEN
    UNDISCH_TAC `ring_matrix R (W:D^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_matrix_add;
             ring_matrix_scalar; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_LZERO; RING_0]) in
  let EQS_RING_TAC =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (fun th -> is_eq(concl th) && not(is_forall(concl th)) &&
                 not(is_var(rhs(concl th)))))) THEN
    RING_TAC in
  prove
  (`!(R:D ring) (W:D^2^2) (e:D) (u:D).
        ring_matrix R W /\ e IN ring_carrier R /\
        u = ring_add R (ring_1 R)
              (ring_add R (ring_mul R e (ring_matrix_trace R W))
                (ring_mul R (ring_mul R e e) (ring_matrix_det R W))) /\
        ring_unit R u
        ==> ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
              (ring_matrix_mul R (ring_matrix_scalar R e) W)
            IN group_carrier(general_linear_group R) /\
            ring_matrix_inv R
              (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
                (ring_matrix_mul R (ring_matrix_scalar R e) W)) =
            ring_matrix_add R
              (ring_matrix_scalar R
                (ring_mul R (ring_inv R u)
                  (ring_add R (ring_1 R)
                    (ring_mul R e (ring_matrix_trace R W)))))
              (ring_matrix_mul R
                (ring_matrix_scalar R
                  (ring_neg R (ring_mul R (ring_inv R u) e))) W) /\
            ring_matrix_mul R
              (ring_matrix_mul R
                (ring_matrix_inv R
                  (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
                    (ring_matrix_mul R (ring_matrix_scalar R e) W)))
                W)
              (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
                (ring_matrix_mul R (ring_matrix_scalar R e) W)) = W`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_trace R (W:D^2^2) IN ring_carrier R /\
    ring_matrix_det R W IN ring_carrier R /\
    ring_inv R u IN ring_carrier R /\
    ring_mul R (ring_inv R u) u = ring_1 R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET;
                 RING_MUL_LINV; RING_INV];
    ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv R (u:D)` THEN
  SUBGOAL_THEN `ring_inv R (u:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R v (ring_add R (ring_1 R)
      (ring_mul R e (ring_matrix_trace R (W:D^2^2)))) IN ring_carrier R /\
    ring_neg R (ring_mul R v e) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_NEG; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) (W:D^2^2)))
      (ring_matrix_add R
        (ring_matrix_scalar R
          (ring_mul R v (ring_add R (ring_1 R)
            (ring_mul R e (ring_matrix_trace R W)))))
        (ring_matrix_mul R
          (ring_matrix_scalar R (ring_neg R (ring_mul R v e))) W)) =
    ring_matrix_1 R`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MAT2_PENCIL_MUL; RING_1] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
      (ring_matrix_mul R (ring_matrix_scalar R (ring_0 R)) (W:D^2^2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PENCIL_EQ THEN CONJ_TAC THEN EQS_RING_TAC;
      ASM_SIMP_TAC[PENCIL_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) (W:D^2^2))) /\
    ring_matrix R
      (ring_matrix_add R
        (ring_matrix_scalar R
          (ring_mul R v (ring_add R (ring_1 R)
            (ring_mul R e (ring_matrix_trace R W)))))
        (ring_matrix_mul R
          (ring_matrix_scalar R (ring_neg R (ring_mul R v e))) W))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_MUL; RING_MATRIX_SCALAR;
                 RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit R (ring_matrix_det R
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) (W:D^2^2))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
    EXISTS_TAC
     `ring_matrix_det R
        (ring_matrix_add R
          (ring_matrix_scalar R
            (ring_mul R v (ring_add R (ring_1 R)
              (ring_mul R e (ring_matrix_trace R (W:D^2^2))))))
          (ring_matrix_mul R
            (ring_matrix_scalar R (ring_neg R (ring_mul R v e))) W))` THEN
    ASM_SIMP_TAC[RING_MATRIX_DET; GSYM RING_MATRIX_DET_MUL;
                 RING_MATRIX_DET_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv R
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) (W:D^2^2))) =
    ring_matrix_add R
      (ring_matrix_scalar R
        (ring_mul R v (ring_add R (ring_1 R)
          (ring_mul R e (ring_matrix_trace R W)))))
      (ring_matrix_mul R
        (ring_matrix_scalar R (ring_neg R (ring_mul R v e))) W)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_matrix_mul R
        (ring_matrix_mul R
          (ring_matrix_inv R
            (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
              (ring_matrix_mul R (ring_matrix_scalar R e) (W:D^2^2))))
          (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
            (ring_matrix_mul R (ring_matrix_scalar R e) W)))
        (ring_matrix_add R
          (ring_matrix_scalar R
            (ring_mul R v (ring_add R (ring_1 R)
              (ring_mul R e (ring_matrix_trace R W)))))
          (ring_matrix_mul R
            (ring_matrix_scalar R (ring_neg R (ring_mul R v e))) W))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                   RING_MATRIX_MUL_RID];
      ASM_SIMP_TAC[RING_MATRIX_MUL_LINV; RING_MATRIX_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R
      (ring_matrix_add R
        (ring_matrix_scalar R
          (ring_mul R v (ring_add R (ring_1 R)
            (ring_mul R e (ring_matrix_trace R (W:D^2^2))))))
        (ring_matrix_mul R
          (ring_matrix_scalar R (ring_neg R (ring_mul R v e))) W))
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) W)) =
    ring_matrix_1 R`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`;
     `ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) (W:D^2^2))`]
     RING_MATRIX_MUL_LINV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R (W:D^2^2)
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) W)) =
    ring_matrix_mul R
      (ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
        (ring_matrix_mul R (ring_matrix_scalar R e) W)) W`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`; `W:D^2^2`; `ring_0 R:D`; `ring_1 R:D`;
                   `ring_1 R:D`; `e:D`] RING_MAT2_PENCIL_MUL_SYM) THEN
    ASM_SIMP_TAC[RING_0; RING_1; PENCIL_W];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL_LID]]);;

let LFS_PENCIL_CONJ_STEP =
  let PENCIL_EQ = prove
   (`!(R:D ring) (W:D^2^2) (c1:D) (c2:D) (c3:D) (c4:D).
        c1 = c3 /\ c2 = c4
        ==> ring_matrix_add R (ring_matrix_scalar R c1)
              (ring_matrix_mul R (ring_matrix_scalar R c2) W) =
            ring_matrix_add R (ring_matrix_scalar R c3)
              (ring_matrix_mul R (ring_matrix_scalar R c4) W)`,
    SIMP_TAC[]) in
  let SCAL2 = prove
   (`!(R:D ring) (W:D^2^2) (c:D) (d:D).
        c IN ring_carrier R /\ d IN ring_carrier R /\ ring_matrix R W
        ==> ring_matrix_mul R (ring_matrix_scalar R c)
              (ring_matrix_mul R (ring_matrix_scalar R d) W) =
            ring_matrix_mul R (ring_matrix_scalar R (ring_mul R c d)) W`,
    SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
             RING_MATRIX_SCALAR_MUL]) in
  let CARR_TAC =
    REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
            MATCH_MP_TAC RING_SUB ORELSE MATCH_MP_TAC RING_NEG) THEN
           REPEAT CONJ_TAC) THEN
    ASM_REWRITE_TAC[RING_1; RING_0] in
  let EQS_RING_TAC =
    REPEAT(FIRST_X_ASSUM(MP_TAC o check
      (fun th -> let c = concl th in
                 is_eq c && not(is_forall c) && type_of(lhs c) = `:D` &&
                 not(is_comb(lhs c) && rator(lhs c) = `s:D->D`) &&
                 not(lhs c = `ring_pow (R:D ring) q k`)))) THEN
    RING_TAC in
  let CJ5_CLR =
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) in
  let CJ5_EXP = MAP_EVERY EXPAND_TAC ["lam1"; "bt1"; "a1"; "b1"; "b2"; "b3"] in
  let CJ5_TD =
    REWRITE_TAC
     [GSYM(ASSUME `ring_mul R q t1 = ring_matrix_trace R (Zz:D^2^2)`);
      GSYM(ASSUME `ring_mul R q d1 = ring_matrix_det R (Zz:D^2^2)`)] in
  prove
  (`!(R:D ring) (s:D->D) (q:D) (lam:D) (bt:D) (eta:D) (Zz:D^2^2) (k:num).
        ring_homomorphism(R,R) s /\ q IN ring_carrier R /\ s q = q /\
        (!y. y IN ring_carrier R
             ==> ring_unit R (ring_add R (ring_1 R) (ring_mul R q y))) /\
        lam IN ring_carrier R /\ bt IN ring_carrier R /\
        eta IN ring_carrier R /\
        ring_matrix R Zz /\ ring_matrix_map s Zz = Zz /\
        ring_divides R q (ring_matrix_trace R Zz) /\
        ring_divides R q (ring_matrix_det R Zz) /\
        ring_divides R q
          (ring_add R bt (ring_mul R lam (ring_sub R (s eta) eta)))
        ==> ?x lam1 bt1.
              x IN group_carrier(general_linear_group R) /\
              ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R x) Zz)
                x = Zz /\
              lam1 IN ring_carrier R /\ bt1 IN ring_carrier R /\
              ring_divides R q (ring_sub R lam1 lam) /\
              ring_matrix_mul R
                (ring_matrix_mul R (ring_matrix_inv R x)
                  (ring_matrix_add R (ring_matrix_scalar R lam)
                    (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
                      (ring_matrix_mul R (ring_matrix_scalar R bt) Zz))))
                (ring_matrix_map s x) =
              ring_matrix_add R (ring_matrix_scalar R lam1)
                (ring_matrix_mul R
                  (ring_matrix_scalar R (ring_pow R q (k + 1)))
                  (ring_matrix_mul R (ring_matrix_scalar R bt1) Zz))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ADD1; ring_pow] THEN
  UNDISCH_TAC `ring_divides R q (ring_matrix_trace R (Zz:D^2^2))` THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `t1:D`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
  UNDISCH_TAC `ring_divides R q (ring_matrix_det R (Zz:D^2^2))` THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `d1:D`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
  UNDISCH_TAC
   `ring_divides R q (ring_add R bt (ring_mul R lam
      (ring_sub R ((s:D->D) eta) eta)))` THEN
  REWRITE_TAC[ring_divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `y1:D`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
  SUBGOAL_THEN
   `ring_pow R q k IN ring_carrier R /\
    (s:D->D)(ring_pow R q k) = ring_pow R q k /\
    s eta IN ring_carrier R /\ s q IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(R:D ring,R) s`)] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:D ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q = ring_pow R (q:D) k` THEN
  SUBGOAL_THEN `(s:D->D) Q IN ring_carrier R` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R Q eta IN ring_carrier R /\
    (s:D->D)(ring_mul R Q eta) = ring_mul R Q (s eta)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(R:D ring,R) s`)];
    ALL_TAC] THEN
  ABBREV_TAC `e = ring_mul R Q (eta:D)` THEN
  SUBGOAL_THEN `(s:D->D) e IN ring_carrier R` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CARR_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit R (ring_add R (ring_1 R)
      (ring_add R (ring_mul R e (ring_matrix_trace R (Zz:D^2^2)))
        (ring_mul R (ring_mul R e e) (ring_matrix_det R Zz))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_add R (ring_1 R)
        (ring_add R (ring_mul R e (ring_matrix_trace R (Zz:D^2^2)))
          (ring_mul R (ring_mul R e e) (ring_matrix_det R Zz))) =
      ring_add R (ring_1 R) (ring_mul R q
        (ring_add R (ring_mul R e t1) (ring_mul R (ring_mul R e e) d1)))`
    SUBST1_TAC THENL
     [EQS_RING_TAC;
      FIRST_ASSUM MATCH_MP_TAC THEN CARR_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_add R (ring_1 R)
      (ring_add R (ring_mul R e (ring_matrix_trace R (Zz:D^2^2)))
        (ring_mul R (ring_mul R e e) (ring_matrix_det R Zz)))` THEN
  MP_TAC(ISPECL [`R:D ring`; `Zz:D^2^2`; `e:D`; `u:D`]
    LFS_PENCIL_ONE_ADD_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:D) IN ring_carrier R` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CARR_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv R (u:D) IN ring_carrier R /\
    ring_mul R (ring_inv R u) u = ring_1 R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv R (u:D)` THEN
  SUBGOAL_THEN `ring_inv R (u:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `lam1 = ring_add R lam (ring_mul R q (ring_mul R (ring_mul R v d1)
      (ring_mul R (ring_sub R e (ring_mul R Q ((s:D->D) eta)))
        (ring_sub R (ring_mul R Q bt) (ring_mul R e lam)))))` THEN
  ABBREV_TAC
   `bt1 = ring_mul R v (ring_add R y1
      (ring_add R (ring_mul R (ring_mul R Q bt) (ring_mul R ((s:D->D) eta) t1))
        (ring_mul R (ring_mul R (ring_mul R Q Q) (ring_mul R eta bt))
          (ring_mul R (s eta) d1))))` THEN
  SUBGOAL_THEN `(lam1:D) IN ring_carrier R /\ (bt1:D) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "lam1"; EXPAND_TAC "bt1"] THEN CARR_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_matrix_add R (ring_matrix_scalar R (ring_1 R))
      (ring_matrix_mul R (ring_matrix_scalar R e) (Zz:D^2^2))` THEN
  EXISTS_TAC `lam1:D` THEN EXISTS_TAC `bt1:D` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_divides] THEN
    REPEAT CONJ_TAC THENL
     [CARR_TAC;
      EXISTS_TAC
       `ring_mul R (ring_mul R v d1)
          (ring_mul R (ring_sub R e (ring_mul R Q ((s:D->D) eta)))
            (ring_sub R (ring_mul R Q bt) (ring_mul R e lam)))` THEN
      CONJ_TAC THENL
       [CARR_TAC;
        EXPAND_TAC "lam1" THEN CJ5_CLR THEN RING_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
      (ASSUME `ring_homomorphism(R:D ring,R) s`);
    RING_MATRIX_MUL; RING_MATRIX_SCALAR; RING_1;
    MATCH_MP RING_HOMOMORPHISM_1 (ASSUME `ring_homomorphism(R:D ring,R) s`)]
  THEN
  ASM_SIMP_TAC[SCAL2; RING_MUL] THEN
  ABBREV_TAC
   `a1 = ring_mul R v (ring_add R (ring_1 R)
      (ring_mul R e (ring_matrix_trace R (Zz:D^2^2))))` THEN
  ABBREV_TAC `b1 = ring_neg R (ring_mul R v (e:D))` THEN
  ABBREV_TAC `b2 = ring_mul R Q (bt:D)` THEN
  ABBREV_TAC `b3 = ring_mul R Q ((s:D->D) eta)` THEN
  SUBGOAL_THEN
   `(a1:D) IN ring_carrier R /\ (b1:D) IN ring_carrier R /\
    (b2:D) IN ring_carrier R /\ (b3:D) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "a1"; EXPAND_TAC "b1"; EXPAND_TAC "b2"; EXPAND_TAC "b3"] THEN
    CARR_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub R (ring_mul R a1 lam)
      (ring_mul R (ring_mul R b1 b2) (ring_matrix_det R (Zz:D^2^2)))
    IN ring_carrier R /\
    ring_add R (ring_add R (ring_mul R a1 b2) (ring_mul R b1 lam))
      (ring_mul R (ring_mul R b1 b2) (ring_matrix_trace R Zz))
    IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN CARR_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MAT2_PENCIL_MUL; RING_1] THEN
  MATCH_MP_TAC PENCIL_EQ THEN CONJ_TAC THENL
   [CJ5_EXP THEN MP_TAC(ASSUME `ring_mul R v (u:D) = ring_1 R`) THEN
    EXPAND_TAC "u" THEN CJ5_TD THEN
    CJ5_CLR THEN RING_TAC;
    CJ5_EXP THEN
    MP_TAC(ASSUME `ring_mul R q y1 =
      ring_add R bt (ring_mul R lam (ring_sub R ((s:D->D) eta) eta))`) THEN
    CJ5_TD THEN EXPAND_TAC "e" THEN
    CJ5_CLR THEN RING_TAC]);;

let LFS_PENCIL_NORMALIZE =
  let GLC = CONJUNCTS GENERAL_LINEAR_GROUP in
  let GL_IDC = el 1 GLC and GL_INVC = el 2 GLC and GL_MULC = el 3 GLC in
  let GL_MAT = prove
   (`!(R:D ring) (P:D^2^2).
        P IN group_carrier(general_linear_group R) ==> ring_matrix R P`,
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) in
  let GL1 = prove
   (`!(R:D ring).
        (ring_matrix_1 R:D^2^2) IN group_carrier(general_linear_group R) /\
        ring_matrix_inv R (ring_matrix_1 R:D^2^2) = ring_matrix_1 R`,
    GEN_TAC THEN
    MP_TAC(ISPEC `general_linear_group R:(D^2^2)group` GROUP_ID) THEN
    MP_TAC(ISPEC `general_linear_group R:(D^2^2)group` GROUP_INV_ID) THEN
    REWRITE_TAC[GL_IDC; GL_INVC] THEN SIMP_TAC[]) in
  let CONJ5 = prove
   (`!(R:D ring) (m1:D^2^2) (m2:D^2^2) (m3:D^2^2) (m4:D^2^2) (m5:D^2^2).
        ring_matrix R m1 /\ ring_matrix R m2 /\ ring_matrix R m3 /\
        ring_matrix R m4 /\ ring_matrix R m5
        ==> ring_matrix_mul R
              (ring_matrix_mul R (ring_matrix_mul R m1 m2) m3)
              (ring_matrix_mul R m4 m5) =
            ring_matrix_mul R
              (ring_matrix_mul R m1
                (ring_matrix_mul R (ring_matrix_mul R m2 m3) m4)) m5`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_MUL])
  in
  let KAP_DIV = prove
   (`!(R:D ring) (L:C ring) (kap:D->C) (q:D) (a:D) (b:D).
        ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
        a IN ring_carrier R /\ b IN ring_carrier R /\
        ring_divides R q (ring_sub R a b)
        ==> kap a = kap b`,
    REPEAT GEN_TAC THEN REWRITE_TAC[ring_divides] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(a:D) = ring_add R b (ring_mul R q x)` SUBST1_TAC THENL
     [UNDISCH_TAC `ring_sub R a b = ring_mul R (q:D) x` THEN
      REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
      RING_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(kap:D->C) b IN ring_carrier L /\ kap x IN ring_carrier L`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
     MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(R:D ring,L:C ring) kap`);
     RING_MUL; RING_MUL_LZERO; RING_ADD_RZERO]) in
  prove
  (`!(R:D ring) (L:C ring) (kap:D->C) (s:D->D) (f:C->C) (q:D) (lam:D) (m:D)
     (bt:D) (Zz:D^2^2) (t:C) (n:num) (d:num) (i0:num) (j0:num).
        integral_domain R /\ field L /\
        q IN ring_carrier R /\ ~(q = ring_0 R) /\
        ring_homomorphism(R,R) s /\ s q = q /\
        (!x. x IN ring_carrier R ==> ITER n s x = x) /\
        (!y. y IN ring_carrier R
             ==> ring_unit R (ring_add R (ring_1 R) (ring_mul R q y))) /\
        ring_homomorphism(R,L) kap /\ kap q = ring_0 L /\
        (!x. x IN ring_carrier R /\ kap x = ring_0 L ==> ring_divides R q x) /\
        (!y. y IN ring_carrier L ==> ?x. x IN ring_carrier R /\ kap x = y) /\
        ring_homomorphism(L,L) f /\
        (!x. x IN ring_carrier R ==> kap(s x) = f(kap x)) /\
        (!x. x IN ring_carrier L ==> ITER n f x = x) /\
        t IN ring_carrier L /\
        ring_sum L {i | i < n} (\i. ITER i f t) = ring_1 L /\
        m IN ring_carrier R /\ lam IN ring_carrier R /\
        ~(kap lam = ring_0 L) /\ bt IN ring_carrier R /\ ring_matrix R Zz /\
        ring_matrix_map s Zz = Zz /\
        ring_divides R q (ring_matrix_trace R Zz) /\
        ring_divides R q (ring_matrix_det R Zz) /\
        1 <= i0 /\ i0 <= 2 /\ 1 <= j0 /\ j0 <= 2 /\ ~(i0 = j0) /\
        ring_unit R (Zz$i0$j0) /\
        ring_matrix_add R (ring_matrix_scalar R lam)
          (ring_matrix_mul R (ring_matrix_scalar R bt) Zz)
        IN group_carrier(general_linear_group R) /\
        sigma_norm_pow (general_linear_group R) (ring_matrix_map s) n
          (ring_matrix_add R (ring_matrix_scalar R lam)
            (ring_matrix_mul R (ring_matrix_scalar R bt) Zz)) =
        ring_matrix_add R (ring_matrix_scalar R m)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Zz)
        ==> ?P lam1 bt1.
              P IN group_carrier(general_linear_group R) /\
              ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) Zz)
                P = Zz /\
              lam1 IN ring_carrier R /\ ~(kap lam1 = ring_0 L) /\
              bt1 IN ring_carrier R /\
              ring_matrix_mul R
                (ring_matrix_mul R (ring_matrix_inv R P)
                  (ring_matrix_add R (ring_matrix_scalar R lam)
                    (ring_matrix_mul R (ring_matrix_scalar R bt) Zz)))
                (ring_matrix_map s P) =
              ring_matrix_add R (ring_matrix_scalar R lam1)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d))
                  (ring_matrix_mul R (ring_matrix_scalar R bt1) Zz))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:D->D)((Zz:D^2^2)$i0$j0) = Zz$i0$j0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:D->D`; `Zz:D^2^2`; `i0:num`; `j0:num`]
      RING_MATRIX_MAP_COMPONENT) THEN
    ASM_REWRITE_TAC[DIMINDEX_2] THEN
    (DISCH_THEN(ACCEPT_TAC o SYM) ORELSE DISCH_THEN ACCEPT_TAC);
    ALL_TAC] THEN
  ABBREV_TAC
   `d0 = ring_matrix_add R (ring_matrix_scalar R (lam:D))
           (ring_matrix_mul R (ring_matrix_scalar R bt) (Zz:D^2^2))` THEN
  SUBGOAL_THEN `ring_matrix R (d0:D^2^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC GL_MAT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (k:num) <= d
        ==> ?P lam1 bt1.
              P IN group_carrier(general_linear_group R) /\
              ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) Zz)
                P = Zz /\
              lam1 IN ring_carrier R /\ ~((kap:D->C) lam1 = ring_0 L) /\
              bt1 IN ring_carrier R /\
              ring_matrix_mul R (ring_matrix_mul R (ring_matrix_inv R P) d0)
                (ring_matrix_map (s:D->D) P) =
              ring_matrix_add R (ring_matrix_scalar R lam1)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
                  (ring_matrix_mul R (ring_matrix_scalar R bt1)
                    (Zz:D^2^2)))`
  (MP_TAC o SPEC `d:num`) THENL
   [ALL_TAC; REWRITE_TAC[LE_REFL]] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_matrix_1 R:D^2^2`; `lam:D`; `bt:D`] THEN
    ASM_REWRITE_TAC[GL1; ring_pow; RING_MATRIX_SCALAR_1] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID; RING_MATRIX_MUL;
      MATCH_MP RING_MATRIX_MAP_1 (ASSUME `ring_homomorphism(R:D ring,R) s`)];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP (ARITH_RULE `SUC k <= (d:num) ==> k + 1 <= d`) th) THEN
    FIRST_X_ASSUM(MP_TAC o C MP
      (MATCH_MP (ARITH_RULE `SUC k <= (d:num) ==> k <= d`) th) o
      check (is_imp o concl))) THEN
  DISCH_THEN(X_CHOOSE_THEN `P:D^2^2` (X_CHOOSE_THEN `lk:D`
    (X_CHOOSE_THEN `bk:D` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `sigma_norm_pow (general_linear_group R) (ring_matrix_map (s:D->D)) n
      (ring_matrix_add R (ring_matrix_scalar R lk)
        (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q k))
          (ring_matrix_mul R (ring_matrix_scalar R bk) (Zz:D^2^2)))) =
    ring_matrix_add R (ring_matrix_scalar R m)
      (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R q d)) Zz)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:D ring`; `s:D->D`; `n:num`; `d0:D^2^2`; `P:D^2^2`;
      `m:D`; `ring_pow R (q:D) d`; `Zz:D^2^2`]
      SIGMA_NORM_POW_SIGMA_CONJ_SCALAR_ADD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?eta. eta IN ring_carrier R /\
          ring_divides R q (ring_add R bk (ring_mul R lk
            (ring_sub R ((s:D->D) eta) eta)))`
  (X_CHOOSE_THEN `eta:D` STRIP_ASSUME_TAC) THENL
   [ASM_CASES_TAC `k = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `1 <= (d:num)` ASSUME_TAC THENL
       [UNDISCH_TAC `0 + 1 <= (d:num)` THEN ARITH_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ring_pow; RING_MATRIX_SCALAR_1]) THEN
      RULE_ASSUM_TAC(SIMP_RULE[RING_MATRIX_MUL_LID; RING_MATRIX_MUL]) THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`;
        `f:C->C`; `q:D`; `lk:D`; `m:D`; `bk:D`; `Zz:D^2^2`; `t:C`;
        `n:num`; `d:num`; `i0:num`; `j0:num`]
        LFS_PENCIL_RESIDUE_ETA_ZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
      SUBGOAL_THEN `1 <= (k:num)` ASSUME_TAC THENL
       [UNDISCH_TAC `~((k:num) = 0)` THEN ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `s:D->D`;
        `f:C->C`; `q:D`; `lk:D`; `m:D`; `bk:D`; `Zz:D^2^2`; `t:C`;
        `n:num`; `k:num`; `d:num`; `i0:num`; `j0:num`]
        LFS_PENCIL_RESIDUE_ETA) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:D ring`; `s:D->D`; `q:D`; `lk:D`; `bk:D`; `eta:D`;
    `Zz:D^2^2`; `k:num`] LFS_PENCIL_CONJ_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:D^2^2` (X_CHOOSE_THEN `l1:D`
    (X_CHOOSE_THEN `b1:D` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`R:D ring`; `L:C ring`; `kap:D->C`; `q:D`; `l1:D`; `lk:D`]
    KAP_DIV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ring_matrix R (P:D^2^2) /\ ring_matrix R (x:D^2^2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GL_MAT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R P (x:D^2^2) IN group_carrier(general_linear_group R) /\
    ring_matrix_inv R (ring_matrix_mul R P (x:D^2^2)) =
    ring_matrix_mul R (ring_matrix_inv R x) (ring_matrix_inv R P)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group R:(D^2^2)group`; `P:D^2^2`;
        `x:D^2^2`] GROUP_MUL);
      MP_TAC(ISPECL [`general_linear_group R:(D^2^2)group`; `P:D^2^2`;
        `x:D^2^2`] GROUP_INV_MUL)] THEN
    ASM_REWRITE_TAC[GL_INVC; GL_MULC];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_mul R (P:D^2^2) (x:D^2^2)`; `l1:D`; `b1:D`] THEN
  ASM_REWRITE_TAC[ADD1] THEN
  ASM_SIMP_TAC[ISPECL [`R:D ring`; `R:D ring`; `s:D->D`] RING_MATRIX_MAP_MUL;
    ISPECL [`R:D ring`; `R:D ring`; `s:D->D`] RING_MATRIX_MAP;
    CONJ5; RING_MATRIX_INV]);;

let LFS_EISENSTEIN_CONJ_PENCIL = prove
 (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B) (d:num) (n:num)
    (f:(D->bool)->(D->bool)) (c:B^2^2) (u:B) (Y:B^2^2) (w:B) (d0:D^2^2).
        DVR R' /\ ring_homomorphism(R,R') j' /\
        ring_homomorphism(R',R') s' /\
        p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
        (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
        (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\ 0 < n /\
        (!x. x IN ring_carrier R' /\
             ~(ring_coset R' (ideal_generated R' {j' p}) x =
               ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
             ==> ring_unit R' x) /\
        ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
                          quotient_ring R' (ideal_generated R' {j' p})) f /\
        (!r. r IN ring_carrier R'
             ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                 ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
        (!x. x IN ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))
             ==> ITER n f x = x) /\
        (!i k. i < n /\ k < n /\
               (!x. x IN ring_carrier
                           (quotient_ring R' (ideal_generated R' {j' p}))
                    ==> ITER i f x = ITER k f x)
               ==> i = k) /\
        c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
        ring_matrix R Y /\
        c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y) /\
        ring_unit R w /\ ring_matrix_det R Y = ring_mul R p w /\
        ring_divides R p (ring_matrix_trace R Y) /\
        d0 IN group_carrier(general_linear_group R') /\
        sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n d0 =
        ring_matrix_map j' c
        ==> ?P dl lam1 bt1.
              P IN group_carrier(general_linear_group R') /\
              ring_matrix_mul R' (ring_matrix_mul R' (ring_matrix_inv R' P) d0)
                (ring_matrix_map s' P) = dl /\
              dl IN group_carrier(general_linear_group R') /\
              lam1 IN ring_carrier R' /\ bt1 IN ring_carrier R' /\
              ring_matrix_add R' (ring_matrix_scalar R' lam1)
                (ring_matrix_mul R'
                  (ring_matrix_scalar R' (ring_pow R' (j' p) d))
                  (ring_matrix_mul R' (ring_matrix_scalar R' bt1)
                    (ring_matrix_map j' Y))) = dl /\
              sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n
                dl =
              ring_matrix_map j' c`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "dv jh sh pc is sr it np ru fh fe fi fd gg ug yg ge ew ed et dg nm"
  THEN
  SUBGOAL_THEN `PID(R':D ring)` ASSUME_TAC THENL
   [USE_THEN "dv" MP_TAC THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                 `f:(D->bool)->(D->bool)`; `n:num`] LFS_TRACE_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `t:D->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `d:num`; `n:num`; `c:B^2^2`; `u:B`; `Y:B^2^2`; `w:B`;
                 `d0:D^2^2`] SIGMA_NORM_POW_EISENSTEIN_PENCIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `b:D`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "de" o SYM))))) THEN
  USE_THEN "ug" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
    check (fun th -> concl th = `ring_unit R' (a:D)`)) THEN
  SUBGOAL_THEN `ring_prime R' ((j':B->D) p) /\ ~ring_unit R' ((j':B->D) p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_EQ_PRIME) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      USE_THEN "is" MP_TAC THEN REWRITE_TAC[ring_irreducible] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix R' (ring_matrix_map (j':B->D) (Y:B^2^2)) /\
    (j':B->D) u IN ring_carrier R' /\
    ring_pow R' ((j':B->D) p) d IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_add R' (ring_matrix_scalar R' ((j':B->D) u))
      (ring_matrix_mul R' (ring_matrix_scalar R' (ring_pow R' (j' p) d))
         (ring_matrix_map j' (Y:B^2^2))) =
    ring_matrix_map j' (c:B^2^2)`
  (LABEL_TAC "nf") THENL
   [USE_THEN "ge" SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (Y:B^2^2)) =
    ring_matrix_map j' Y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `R:B ring` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sr" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det R' (ring_matrix_map (j':B->D) (Y:B^2^2)) =
    ring_mul R' (j' p) (j' w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Y:B^2^2`]
      RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ed" SUBST1_TAC THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(R,R') (j':B->D)`)) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R' ((j':B->D) p)
      (ring_matrix_trace R' (ring_matrix_map j' (Y:B^2^2))) /\
    ring_unit R' ((j':B->D) w)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `Y:B^2^2`]
        RING_MATRIX_TRACE_MAP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_divides R' ((j':B->D) p)
      (ring_matrix_det R' (ring_matrix_map j' (Y:B^2^2)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_DIVIDES_RMUL THEN
    ASM_SIMP_TAC[RING_DIVIDES_REFL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_matrix_map (j':B->D) (Y:B^2^2))$1$2 IN ring_carrier R' /\
    (ring_matrix_map (j':B->D) (Y:B^2^2))$2$1 IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix R' (ring_matrix_map (j':B->D) (Y:B^2^2))` THEN
    SIMP_TAC[RING_MATRIX_2_COMPONENTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`; `(j':B->D) w`;
                 `ring_matrix_map (j':B->D) (Y:B^2^2)`]
    RING_MAT2_EISENSTEIN_OFFDIAG_NDIVIDES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `?i0 j0. 1 <= (i0:num) /\ i0 <= 2 /\ 1 <= (j0:num) /\ j0 <= 2 /\
              ~(i0 = j0) /\
              ring_unit R' ((ring_matrix_map (j':B->D) (Y:B^2^2))$i0$j0)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC th THEN STRIP_TAC THENL
       [MAP_EVERY EXISTS_TAC [`1:num`; `2:num`];
        MAP_EVERY EXISTS_TAC [`2:num`; `1:num`]] THEN
      REWRITE_TAC[ARITH] THEN MATCH_MP_TAC UOC_DVR_NDIVIDES_UNIT THEN
      EXISTS_TAC `(j':B->D) p` THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN
   `!y:D. y IN ring_carrier R'
          ==> ring_unit R'
                (ring_add R' (ring_1 R') (ring_mul R' ((j':B->D) p) y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:D` THEN DISCH_TAC THEN USE_THEN "ru" MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `ring_coset R' (ideal_generated R' {(j':B->D) p}) (y:D) IN
      ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ASSUME
     `ring_homomorphism(R',quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        (ring_coset R' (ideal_generated R' {j' p}))`) THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_ADD th; MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_1 th; RING_MUL_LZERO; RING_ADD_RZERO]) THEN
    MATCH_MP_TAC FIELD_NONTRIVIAL THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_coset R' (ideal_generated R' {(j':B->D) p}) (a:D) =
      ring_0 (quotient_ring R' (ideal_generated R' {j' p})))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        (ring_coset R' (ideal_generated R' {j' p}) (a:D))`
    MP_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[RING_UNIT_0] THEN
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s':D->D)((j':B->D) p) = j' p` ASSUME_TAC THENL
   [USE_THEN "sr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:D. x IN ring_carrier R'
          ==> ring_coset R' (ideal_generated R' {(j':B->D) p}) ((s':D->D) x) =
              (f:(D->bool)->(D->bool))
                (ring_coset R' (ideal_generated R' {j' p}) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:D` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "fe" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`R':D ring`; `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
     `ring_coset R' (ideal_generated R' {(j':B->D) p})`; `s':D->D`;
     `f:(D->bool)->(D->bool)`; `(j':B->D) p`; `a:D`; `(j':B->D) u`; `b:D`;
     `ring_matrix_map (j':B->D) (Y:B^2^2)`; `t:D->bool`; `n:num`; `d:num`;
     `i0:num`; `j0:num`] LFS_PENCIL_NORMALIZE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "de" (fun de ->
    DISCH_THEN(X_CHOOSE_THEN `P:D^2^2` (X_CHOOSE_THEN `lam1:D`
      (X_CHOOSE_THEN `bt1:D` (STRIP_ASSUME_TAC o REWRITE_RULE[de]))))) THEN
  MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `n:num`; `d0:D^2^2`; `P:D^2^2`;
                 `(j':B->D) u`; `ring_pow R' ((j':B->D) p) d`;
                 `ring_matrix_map (j':B->D) (Y:B^2^2)`]
    SIGMA_NORM_POW_SIGMA_CONJ_SCALAR_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R' (ring_matrix_mul R' (ring_matrix_inv R' (P:D^2^2))
      (d0:D^2^2)) (ring_matrix_map (s':D->D) P) IN
    group_carrier(general_linear_group R')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R':D ring`; `R':D ring`; `s':D->D`; `P:D^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP));
                GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`P:D^2^2`;
    `ring_matrix_mul R' (ring_matrix_mul R' (ring_matrix_inv R' (P:D^2^2))
       (d0:D^2^2)) (ring_matrix_map (s':D->D) P)`;
    `lam1:D`; `bt1:D`] THEN
  ASM_REWRITE_TAC[]);;

let SIGMA_NORM_POW_INTEGRAL_DESCENT_EVEN =
  let LFS_EVEN_ROOT_PAIR =
    let LFS_QUADRATIC_HENSEL_STEP = prove
     (`!(r:A ring) (q:A) (t:A) (nu:A) (s:A) (s2:A).
            ring_prime r q /\ t IN ring_carrier r /\ nu IN ring_carrier r /\
            s IN ring_carrier r /\ s2 IN ring_carrier r /\
            ring_divides r q
             (ring_add r (ring_sub r (ring_mul r s s) (ring_mul r t s)) nu) /\
            ring_divides r q
             (ring_add r (ring_sub r (ring_mul r s2 s2) (ring_mul r t s2)) nu)
               /\
            ~ring_divides r q (ring_sub r s s2)
            ==> ?s1 c. s1 IN ring_carrier r /\ c IN ring_carrier r /\
                       ring_divides r q (ring_sub r s1 s) /\
                       ring_add r
                        (ring_sub r (ring_mul r s1 s1) (ring_mul r t s1)) nu =
                       ring_mul r q c /\
                       ~ring_divides r q c`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_PRIME_IN_CARRIER); ALL_TAC] THEN
      SUBGOAL_THEN
       `?g:A. g IN ring_carrier r /\
              ring_sub r (ring_add r s s2) t = ring_mul r q g`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `q:A`; `t:A`; `nu:A`; `s:A`; `s2:A`]
          RING_PRIME_QUADRATIC_ROOTS_DIVIDES) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        REWRITE_TAC[ring_divides] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?c0:A. c0 IN ring_carrier r /\
               ring_add r (ring_sub r (ring_mul r s s) (ring_mul r t s)) nu =
               ring_mul r q c0`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `ring_divides (r:A ring) q
           (ring_add r (ring_sub r (ring_mul r s s) (ring_mul r t s)) nu)` THEN
        REWRITE_TAC[ring_divides] THEN MESON_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `ring_divides (r:A ring) q c0` THENL
       [UNDISCH_TAC `ring_divides (r:A ring) q c0` THEN
        GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN
        DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC o
          CONJUNCT2 o CONJUNCT2) THEN
        EXISTS_TAC `ring_add (r:A ring) s q` THEN
        EXISTS_TAC
         `ring_sub (r:A ring)
           (ring_add r (ring_add r (ring_mul r q c1) (ring_add r s s)) q) t`
             THEN
        REPEAT CONJ_TAC THENL
         [REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                       MATCH_MP_TAC RING_MUL; CONJ_TAC]) THEN
          ASM_REWRITE_TAC[RING_1];
          REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                       MATCH_MP_TAC RING_MUL; CONJ_TAC]) THEN
          ASM_REWRITE_TAC[RING_1];
          SUBGOAL_THEN `ring_sub (r:A ring) (ring_add r s q) s = q`
          SUBST1_TAC THENL
           [RING_TAC; ASM_REWRITE_TAC[RING_DIVIDES_REFL]];
          RING_TAC;
          REWRITE_TAC[ring_divides] THEN
          DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC o
            CONJUNCT2 o CONJUNCT2) THEN
          UNDISCH_TAC `~ring_divides (r:A ring) q (ring_sub r s s2)` THEN
          REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_SUB] THEN
          EXISTS_TAC
           `ring_sub (r:A ring) (ring_sub r (ring_sub r w c1) (ring_1 r)) g`
             THEN
          CONJ_TAC THENL
           [REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                         MATCH_MP_TAC RING_MUL; CONJ_TAC]) THEN
            ASM_REWRITE_TAC[RING_1];
            RING_TAC]];
        EXISTS_TAC `s:A` THEN EXISTS_TAC `c0:A` THEN
        ASM_SIMP_TAC[RING_SUB_REFL; RING_DIVIDES_0]]) in
      let rp_id = RING_RULE
       `!(r:A ring) (a:A) (b:A) (c:A) (d:A).
            a IN ring_carrier r /\ b IN ring_carrier r /\
            c IN ring_carrier r /\ d IN ring_carrier r
            ==> ring_sub r a b =
                ring_add r (ring_sub r (ring_sub r c d) (ring_sub r c a))
                  (ring_sub r d b)` in
      prove
     (`!(r:A ring) (q:A) (sg:A->A) (t:A) (nu:A) (s0:A).
            ring_prime r q /\ ring_homomorphism(r,r) sg /\ sg q = q /\
            t IN ring_carrier r /\ nu IN ring_carrier r /\
            sg t = t /\ sg nu = nu /\
            (!x. x IN ring_carrier r /\ ~ring_divides r q x ==> ring_unit r x)
              /\
            s0 IN ring_carrier r /\
            ring_divides r q
             (ring_add r (ring_sub r (ring_mul r s0 s0) (ring_mul r t s0)) nu)
               /\
            ~ring_divides r q (ring_sub r s0 (sg s0))
            ==> ?s1 c. s1 IN ring_carrier r /\ sg s1 IN ring_carrier r /\
                       ring_unit r c /\ ring_unit r (sg c) /\
                       ring_add r
                        (ring_sub r (ring_mul r s1 s1) (ring_mul r t s1)) nu =
                       ring_mul r q c /\
                       ring_add r
                        (ring_sub r (ring_mul r (sg s1) (sg s1))
                           (ring_mul r t (sg s1))) nu =
                       ring_mul r q (sg c) /\
                       ~ring_divides r q (ring_sub r s1 (sg s1))`,
      REPEAT GEN_TAC THEN
      INTRO_TAC "qp hs sq ht hn st sn hu s0 d0 nd" THEN
      SUBGOAL_THEN
       `!x:A. x IN ring_carrier r
              ==> (sg:A->A)
                   (ring_add r (ring_sub r (ring_mul r x x) (ring_mul r t x))
                     nu) =
                  ring_add r (ring_sub r (ring_mul r (sg x) (sg x))
                                (ring_mul r t (sg x))) nu`
      (LABEL_TAC "sc") THENL
       [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ring_mul r (x:A) x IN ring_carrier r /\
          ring_mul r (t:A) x IN ring_carrier r /\
          ring_sub r (ring_mul r x x) (ring_mul r t x) IN ring_carrier r`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
        USE_THEN "hs" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
          MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP RING_HOMOMORPHISM_MUL
            th]);
        ALL_TAC] THEN
      SUBGOAL_THEN `(q:A) IN ring_carrier r /\ (sg:A->A) s0 IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "qp" (MP_TAC o GEN_REWRITE_RULE I [ring_prime]) THEN
          SIMP_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_divides r q
         (ring_add r (ring_sub r (ring_mul r ((sg:A->A) s0) (sg s0))
                       (ring_mul r t (sg s0))) nu)`
      ASSUME_TAC THENL
       [USE_THEN "sc" (fun th -> USE_THEN "s0" (fun s ->
          REWRITE_TAC[GSYM(MATCH_MP th s)])) THEN
        USE_THEN "sq" (fun th ->
          GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM th]) THEN
        MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`r:A ring`; `q:A`; `t:A`; `nu:A`; `s0:A`; `(sg:A->A) s0`]
        LFS_QUADRATIC_HENSEL_STEP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:A` (X_CHOOSE_THEN `c:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "d1")
           (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "nc"))))))) THEN
      SUBGOAL_THEN `ring_unit r (c:A) /\ (sg:A->A) s1 IN ring_carrier r`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [USE_THEN "hu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      EXISTS_TAC `s1:A` THEN EXISTS_TAC `c:A` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
        USE_THEN "sc" (fun th -> USE_THEN "e1" (fun e1 ->
          REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(s1:A) IN ring_carrier r`));
                      e1])) THEN
        USE_THEN "hs" (fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          th]);
        DISCH_TAC THEN
        USE_THEN "nd" (fun th ->
          MATCH_MP_TAC(MATCH_MP (TAUT `~p ==> p ==> F`) th)) THEN
        MP_TAC(ISPECL [`r:A ring`; `s0:A`; `(sg:A->A) s0`; `s1:A`;
                       `(sg:A->A) s1`] rp_id) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_DIVIDES_ADD THEN CONJ_TAC THENL
         [MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_sub r ((sg:A->A) s1) (sg s0) = sg(ring_sub r s1 s0)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN USE_THEN "hs" (fun th ->
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
          ALL_TAC] THEN
        USE_THEN "sq" (fun th ->
          GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM th]) THEN
        MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]) in
  let LFS_EVEN_PENCIL_DESCENT =
    let LFS_PENCIL_INTEGRAL_SCALE =
      let ring_sq = RING_RULE
       `!(r:A ring) (c:A) (x:A) (y:A) (t:A) (n:A) (hu:A).
            c IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
            t IN ring_carrier r /\ n IN ring_carrier r /\ hu IN ring_carrier r
              /\
            ring_add r (ring_mul r x x)
              (ring_add r (ring_mul r (ring_mul r x y) t)
                (ring_mul r (ring_mul r y y) n)) = hu
            ==> ring_add r (ring_mul r (ring_mul r c x) (ring_mul r c x))
                  (ring_add r
                    (ring_mul r (ring_mul r (ring_mul r c x) (ring_mul r c y))
                      t)
                    (ring_mul r (ring_mul r (ring_mul r c y) (ring_mul r c y))
                      n)) =
                ring_mul r (ring_mul r c c) hu` in
      prove
     (`!(R:D ring) (K:C ring) (h:D->C) (Y:D^2^2) (q:D) (u:D) (a:C) (b:C).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R q /\
            ring_matrix R Y /\ ring_unit R u /\
            a IN ring_carrier K /\ b IN ring_carrier K /\
            ring_matrix_det K
             (ring_matrix_add K (ring_matrix_scalar K a)
               (ring_matrix_mul K (ring_matrix_scalar K b)
                 (ring_matrix_map h Y))) = h u
            ==> ?m a0 b0.
                  a0 IN ring_carrier R /\ b0 IN ring_carrier R /\
                  h a0 = ring_mul K (ring_pow K (h q) m) a /\
                  h b0 = ring_mul K (ring_pow K (h q) m) b /\
                  ring_matrix_det R
                   (ring_matrix_add R (ring_matrix_scalar R a0)
                     (ring_matrix_mul R (ring_matrix_scalar R b0) Y)) =
                  ring_mul R (ring_pow R q (2 * m)) u`,
      REPEAT GEN_TAC THEN INTRO_TAC "dv ff qi yy hu ha hb hdet" THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o
        MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      SUBGOAL_THEN
       `dedekind_domain (R:D ring) /\ prime_ideal R (ideal_generated R {q}) /\
        ~(ideal_generated R {q} = {ring_0 R}) /\
        dedekind_valuation (R,K) (h:D->C) (ideal_generated R {q}) (h q) = &1`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
          DVR_UNIFORMIZER_VALUATION) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(q:D) IN ring_carrier R /\ ~(q = ring_0 R)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_irreducible (R:D ring) q` THEN
        REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(u:D) IN ring_carrier R` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!z. z IN ring_carrier R ==> (h:D->C) z IN ring_carrier K`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:D->C) q IN ring_carrier K /\ ~(h q = ring_0 K)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
          RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `integral_domain (K:C ring)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!m. ring_pow K ((h:D->C) q) m IN ring_carrier K /\
            ~(ring_pow K (h q) m = ring_0 K)`
      ASSUME_TAC THENL
       [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!x. x IN ring_carrier K
            ==> ?k:int. !m. &0 <= &m + k
                            ==> ring_mul K (ring_pow K ((h:D->C) q) m) x IN
                                IMAGE h (ring_carrier R)`
      (LABEL_TAC "sc") THENL
       [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:C = ring_0 K` THENL
         [EXISTS_TAC `&0:int` THEN REPEAT STRIP_TAC THEN
          ASM_SIMP_TAC[RING_MUL_RZERO] THEN
          REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 R:D` THEN
          REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
            (ASSUME `ring_homomorphism(R,K) (h:D->C)`)];
          ALL_TAC] THEN
        EXISTS_TAC
         `dedekind_valuation (R,K) (h:D->C) (ideal_generated R {q}) x` THEN
        REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`;
                       `ring_mul K (ring_pow K ((h:D->C) q) m) x`]
          DVR_IN_IMAGE_VALUATION) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
        DISJ2_TAC THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                       `ideal_generated R {q:D}`;
                       `ring_pow K ((h:D->C) q) m`; `x:C`]
          DEDEKIND_VALUATION_MUL) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                       `ideal_generated R {q:D}`; `(h:D->C) q`; `m:num`]
          DEDEKIND_VALUATION_POW) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[INT_MUL_RID];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?m. ring_mul K (ring_pow K ((h:D->C) q) m) a IN
            IMAGE h (ring_carrier R) /\
            ring_mul K (ring_pow K (h q) m) b IN IMAGE h (ring_carrier R)`
      MP_TAC THENL
       [USE_THEN "sc" (MP_TAC o SPEC `a:C`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `ka:int` (LABEL_TAC
           "ka"))]
        THEN
        USE_THEN "sc" (MP_TAC o SPEC `b:C`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `kb:int` (LABEL_TAC
           "kb"))]
        THEN
        SUBGOAL_THEN `?m:num. &0 <= &m + (ka:int) /\ &0 <= &m + (kb:int)`
        (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
         [DISJ_CASES_THEN (X_CHOOSE_THEN `i:num` SUBST1_TAC)
            (SPEC `ka:int` INT_IMAGE) THEN
          DISJ_CASES_THEN (X_CHOOSE_THEN `j:num` SUBST1_TAC)
            (SPEC `kb:int` INT_IMAGE) THEN
          EXISTS_TAC `i + j:num` THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
          INT_ARITH_TAC;
          ALL_TAC] THEN
        EXISTS_TAC `m:num` THEN CONJ_TAC THENL
         [USE_THEN "ka" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "kb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 MP_TAC MP_TAC)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b0:D`
        (CONJUNCTS_THEN2 (LABEL_TAC "eb") ASSUME_TAC)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a0:D`
        (CONJUNCTS_THEN2 (LABEL_TAC "ea") ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `a0:D`; `b0:D`] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_matrix K (ring_matrix_map (h:D->C) (Y:D^2^2))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_map (h:D->C)
         (ring_matrix_add R (ring_matrix_scalar R a0)
           (ring_matrix_mul R (ring_matrix_scalar R b0) (Y:D^2^2))) =
        ring_matrix_add K
         (ring_matrix_scalar K (ring_mul K (ring_pow K (h q) m) a))
         (ring_matrix_mul K
           (ring_matrix_scalar K (ring_mul K (ring_pow K (h q) m) b))
           (ring_matrix_map h Y))`
      (LABEL_TAC "mh") THENL
       [MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
          (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)) THEN
        STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
        ALL_TAC] THEN
      REMOVE_THEN "ea" (K ALL_TAC) THEN REMOVE_THEN "eb" (K ALL_TAC) THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
        `ring_matrix_det R
          (ring_matrix_add R (ring_matrix_scalar R a0)
            (ring_matrix_mul R (ring_matrix_scalar R b0) (Y:D^2^2)))`;
        `ring_mul R (ring_pow R q (2 * m:num)) (u:D)`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_DET; RING_MUL; RING_POW];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(ISPEC
        `ring_matrix_add R (ring_matrix_scalar R a0)
          (ring_matrix_mul R (ring_matrix_scalar R b0) (Y:D^2^2))`
        (CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(MATCH_MP
          RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
          (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`))))))) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_ADD THEN REWRITE_TAC[RING_MATRIX_MUL] THEN
        MATCH_MP_TAC RING_MATRIX_SCALAR THEN ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1)] THEN
      REMOVE_THEN "mh" SUBST1_TAC THEN
      REMOVE_THEN "hdet" MP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2; RING_MUL; RING_POW;
        RING_UNIT_IN_CARRIER;
        MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`);
        MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)] THEN
      REWRITE_TAC[MULT_2] THEN ASM_SIMP_TAC[RING_POW_ADD] THEN
      DISCH_TAC THEN MATCH_MP_TAC ring_sq THEN
      ASM_SIMP_TAC[RING_POW; RING_MATRIX_DET; RING_MATRIX_TRACE_CARRIER;
                   RING_UNIT_IN_CARRIER]) in
    let LFS_PENCIL_TWIST_FACTOR =
      let LFS_QUADRATIC_ROOTS_PRODUCT = prove
       (`!(r:A ring) (Y:A^2^2) (q:A) (s:A) (s2:A) (c:A) (c2:A).
              integral_domain r /\ ring_prime r q /\ ring_matrix r Y /\
              s IN ring_carrier r /\ s2 IN ring_carrier r /\
              c IN ring_carrier r /\ c2 IN ring_carrier r /\
              ring_add r (ring_sub r (ring_mul r s s)
                            (ring_mul r (ring_matrix_trace r Y) s))
                (ring_matrix_det r Y) = ring_mul r q c /\
              ring_add r (ring_sub r (ring_mul r s2 s2)
                            (ring_mul r (ring_matrix_trace r Y) s2))
                (ring_matrix_det r Y) = ring_mul r q c2 /\
              ~ring_divides r q (ring_sub r s s2)
              ==> ?a b. a IN ring_carrier r /\ b IN ring_carrier r /\
                        ring_matrix_mul r
                         (ring_matrix_add r (ring_matrix_scalar r (ring_neg r
                           s))
                           (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r))
                             Y))
                         (ring_matrix_add r (ring_matrix_scalar r (ring_neg r
                           s2))
                           (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r))
                             Y)) =
                        ring_matrix_mul r (ring_matrix_scalar r q)
                         (ring_matrix_add r (ring_matrix_scalar r a)
                           (ring_matrix_mul r (ring_matrix_scalar r b) Y)) /\
                        ring_matrix_det r
                         (ring_matrix_add r (ring_matrix_scalar r a)
                           (ring_matrix_mul r (ring_matrix_scalar r b) Y)) =
                        ring_mul r c c2`,
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `(q:A) IN ring_carrier r /\
          ring_matrix_trace r (Y:A^2^2) IN ring_carrier r /\
          ring_matrix_det r (Y:A^2^2) IN ring_carrier r`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_PRIME_IN_CARRIER; RING_MATRIX_TRACE_CARRIER;
                       RING_MATRIX_DET];
          ALL_TAC] THEN
        SUBGOAL_THEN `~((q:A) = ring_0 r)` ASSUME_TAC THENL
         [UNDISCH_TAC `ring_prime r (q:A)` THEN SIMP_TAC[ring_prime]; ALL_TAC]
           THEN
        MP_TAC(ISPECL [`r:A ring`; `q:A`; `ring_matrix_trace r (Y:A^2^2)`;
                       `ring_matrix_det r (Y:A^2^2)`; `s:A`; `s2:A`]
               RING_PRIME_QUADRATIC_ROOTS_DIVIDES) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL];
                        ALL_TAC] THEN
        REWRITE_TAC[ring_divides] THEN
        DISCH_THEN(CONJUNCTS_THEN2
          (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)
          (X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2)) THEN
        SUBGOAL_THEN `ring_neg r (g:A) IN ring_carrier r` ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
        EXISTS_TAC `k:A` THEN EXISTS_TAC `ring_neg r (g:A)` THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MAT2_PENCIL_MUL; RING_MAT2_PENCIL_SCALAR_MUL;
           RING_NEG;
                       RING_1] THEN
          BINOP_TAC THENL
           [AP_TERM_TAC THEN RING_TAC;
            AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN RING_TAC];
          ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2] THEN
          MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
          EXISTS_TAC `r:A ring` THEN EXISTS_TAC `ring_mul r q (q:A)` THEN
          CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0]; ALL_TAC] THEN
          CONJ_TAC THENL
           [REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                         MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_NEG;
                         CONJ_TAC]) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
          RING_TAC]) in
      let LFS_PENCIL_FACTOR =
        let LFS_GROUP_POW_COMMUTE_STEP = prove
         (`!(G:A group) (x:A) (y:A) (p:A) (i:num) (j:num).
                x IN group_carrier G /\ y IN group_carrier G /\
                p IN group_carrier G /\ group_mul G x y = group_mul G y x
                ==> (group_mul G x p = group_mul G p x
                     ==> group_mul G x
                          (group_mul G p
                            (group_mul G (group_pow G x i) (group_pow G y j))) =
                         group_mul G p
                          (group_mul G (group_pow G x (SUC i)) (group_pow G y
                            j))) /\
                    (group_mul G y p = group_mul G p y
                     ==> group_mul G y
                          (group_mul G p
                            (group_mul G (group_pow G x i) (group_pow G y j))) =
                         group_mul G p
                          (group_mul G (group_pow G x i) (group_pow G y (SUC
                            j))))`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `group_pow G (x:A) i IN group_carrier G /\
                        group_pow G (y:A) j IN group_carrier G`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
          SUBGOAL_THEN
           `group_mul G (group_pow G (x:A) i) y = group_mul G y (group_pow G x
             i)`
          ASSUME_TAC THENL
           [MATCH_MP_TAC GROUP_COMMUTES_POW THEN ASM_REWRITE_TAC[]; ALL_TAC]
             THEN
          SUBGOAL_THEN
           `!z:A. z IN group_carrier G
                  ==> group_mul G (group_mul G z y) (group_pow G x i) =
                      group_mul G (group_mul G z (group_pow G x i)) y`
          ASSUME_TAC THENL
           [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC]; ALL_TAC]
             THEN
          REWRITE_TAC[group_pow] THEN CONJ_TAC THEN DISCH_TAC THEN
          ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_POW]) in
        let LFS_PENCIL_FACTOR_STEP =
          let LFS_PENCIL_DET_ROOT_DIVIDES = prove
           (`!(r:A ring) (Y:A^2^2) (q:A) (s:A) (s2:A) (c:A) (c2:A) (a:A) (b:A).
                  ring_prime r q /\ ring_matrix r Y /\
                  s IN ring_carrier r /\ s2 IN ring_carrier r /\
                  c IN ring_carrier r /\ c2 IN ring_carrier r /\
                  a IN ring_carrier r /\ b IN ring_carrier r /\
                  ring_add r (ring_sub r (ring_mul r s s)
                                (ring_mul r (ring_matrix_trace r Y) s))
                    (ring_matrix_det r Y) = ring_mul r q c /\
                  ring_add r (ring_sub r (ring_mul r s2 s2)
                                (ring_mul r (ring_matrix_trace r Y) s2))
                    (ring_matrix_det r Y) = ring_mul r q c2 /\
                  ~ring_divides r q (ring_sub r s s2) /\
                  ring_divides r q
                   (ring_matrix_det r
                     (ring_matrix_add r (ring_matrix_scalar r a)
                       (ring_matrix_mul r (ring_matrix_scalar r b) Y)))
                  ==> ring_divides r q (ring_add r a (ring_mul r b s)) \/
                      ring_divides r q (ring_add r a (ring_mul r b s2))`,
            REPEAT STRIP_TAC THEN
            SUBGOAL_THEN
             `(q:A) IN ring_carrier r /\
              ring_matrix_trace r (Y:A^2^2) IN ring_carrier r /\
              ring_matrix_det r (Y:A^2^2) IN ring_carrier r /\
              ring_add r a (ring_mul r b (s:A)) IN ring_carrier r /\
              ring_add r a (ring_mul r b (s2:A)) IN ring_carrier r`
            STRIP_ASSUME_TAC THENL
             [ASM_SIMP_TAC[RING_PRIME_IN_CARRIER; RING_MATRIX_TRACE_CARRIER;
                           RING_MATRIX_DET; RING_ADD; RING_MUL];
              ALL_TAC] THEN
            MP_TAC(ISPECL [`r:A ring`; `q:A`; `ring_matrix_trace r (Y:A^2^2)`;
                           `ring_matrix_det r (Y:A^2^2)`; `s:A`; `s2:A`]
                   RING_PRIME_QUADRATIC_ROOTS_DIVIDES) THEN
            ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIVIDES_RMUL; RING_DIVIDES_REFL];
                            ALL_TAC] THEN
            DISCH_THEN(CONJUNCTS_THEN2
              (X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
               GEN_REWRITE_RULE I [ring_divides])
              (X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o
               GEN_REWRITE_RULE I [ring_divides])) THEN
            MP_TAC(ISPECL [`r:A ring`; `q:A`; `ring_add r a (ring_mul r b
              (s:A))`;
                           `ring_add r a (ring_mul r b (s2:A))`]
                   RING_PRIME_DIVIDES_MUL) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            UNDISCH_TAC
             `ring_divides r (q:A)
               (ring_matrix_det r
                 (ring_matrix_add r (ring_matrix_scalar r a)
                   (ring_matrix_mul r (ring_matrix_scalar r b) (Y:A^2^2))))`
                     THEN
            ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_ADD_SCALAR_MUL_2] THEN DISCH_TAC
              THEN
            SUBGOAL_THEN
             `ring_mul r (ring_add r a (ring_mul r b (s:A)))
                (ring_add r a (ring_mul r b s2)) =
              ring_sub r
               (ring_add r (ring_mul r a a)
                 (ring_add r (ring_mul r (ring_mul r a b) (ring_matrix_trace r
                   Y))
                   (ring_mul r (ring_mul r b b) (ring_matrix_det r (Y:A^2^2)))))
               (ring_mul r q
                 (ring_sub r (ring_neg r (ring_mul r (ring_mul r a b) g))
                   (ring_mul r (ring_mul r b b) k)))`
            SUBST1_TAC THENL [RING_TAC; ALL_TAC] THEN
            MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC RING_DIVIDES_RMUL THEN
              ASM_REWRITE_TAC[RING_DIVIDES_REFL] THEN
            REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                         MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_NEG;
                           CONJ_TAC]) THEN
            ASM_REWRITE_TAC[]) in
          let LFS_PENCIL_DIVIDE_STEP = prove
           (`!(r:A ring) (Y:A^2^2) (q:A) (s:A) (c:A) (a:A) (b:A).
                  ring_matrix r Y /\ q IN ring_carrier r /\ s IN ring_carrier r
                    /\
                  ring_unit r c /\ a IN ring_carrier r /\ b IN ring_carrier r /\
                  ring_add r (ring_sub r (ring_mul r s s)
                                (ring_mul r (ring_matrix_trace r Y) s))
                    (ring_matrix_det r Y) = ring_mul r q c /\
                  ring_divides r q (ring_add r a (ring_mul r b s))
                  ==> ?a1 b1. a1 IN ring_carrier r /\ b1 IN ring_carrier r /\
                              ring_matrix_add r (ring_matrix_scalar r a)
                                (ring_matrix_mul r (ring_matrix_scalar r b) Y) =
                              ring_matrix_mul r
                               (ring_matrix_add r (ring_matrix_scalar r
                                 (ring_neg r s))
                                 (ring_matrix_mul r (ring_matrix_scalar r
                                   (ring_1 r)) Y))
                               (ring_matrix_add r (ring_matrix_scalar r a1)
                                 (ring_matrix_mul r (ring_matrix_scalar r b1)
                                   Y))`,
            REPEAT STRIP_TAC THEN
            SUBGOAL_THEN
             `ring_matrix_trace r (Y:A^2^2) IN ring_carrier r /\
              ring_matrix_det r (Y:A^2^2) IN ring_carrier r /\
              (c:A) IN ring_carrier r /\ ring_inv r (c:A) IN ring_carrier r /\
              ring_mul r c (ring_inv r c) = ring_1 r`
            STRIP_ASSUME_TAC THENL
             [ASM_SIMP_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET;
                           RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
              ALL_TAC] THEN
            UNDISCH_TAC `ring_divides r (q:A) (ring_add r a (ring_mul r b s))`
              THEN
            REWRITE_TAC[ring_divides] THEN
            DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2 o
              CONJUNCT2) THEN
            SUBGOAL_THEN
             `ring_add r b (ring_mul r (ring_mul r e (ring_inv r c))
                (ring_sub r (ring_matrix_trace r (Y:A^2^2)) s)) IN ring_carrier
                  r /\
              ring_neg r (ring_mul r (e:A) (ring_inv r c)) IN ring_carrier r`
            STRIP_ASSUME_TAC THENL
             [CONJ_TAC THEN
              REPEAT(FIRST[MATCH_MP_TAC RING_ADD; MATCH_MP_TAC RING_SUB;
                           MATCH_MP_TAC RING_MUL; MATCH_MP_TAC RING_NEG;
                           CONJ_TAC]) THEN
              ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            EXISTS_TAC
             `ring_add r b (ring_mul r (ring_mul r e (ring_inv r c))
                (ring_sub r (ring_matrix_trace r (Y:A^2^2)) s))` THEN
            EXISTS_TAC `ring_neg r (ring_mul r (e:A) (ring_inv r c))` THEN
            ASM_REWRITE_TAC[] THEN
            ASM_SIMP_TAC[RING_MAT2_PENCIL_MUL; RING_NEG; RING_1] THEN
            BINOP_TAC THENL
             [AP_TERM_TAC THEN RING_TAC;
              AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN RING_TAC]) in
            let ring_cn = RING_RULE
             `!(r:A ring) (q:A) (qm:A) (w:A) (ie:A) (c0:A) (x:A).
                  q IN ring_carrier r /\ qm IN ring_carrier r /\ w IN
                    ring_carrier r /\
                  ie IN ring_carrier r /\ c0 IN ring_carrier r /\ x IN
                    ring_carrier r /\
                  ring_mul r (ring_mul r q w) x = ring_mul r (ring_mul r q qm)
                    c0 /\
                  ring_mul r ie w = ring_1 r
                  ==> ring_mul r q x =
                      ring_mul r q (ring_mul r qm (ring_mul r ie c0))` in
            prove
           (`!(r:A ring) (Y:A^2^2) (q:A) (s:A) (s2:A) (c:A) (c2:A) (a:A) (b:A)
              (qm:A) (c0:A).
                  integral_domain r /\ ring_prime r q /\ ring_matrix r Y /\
                  s IN ring_carrier r /\ s2 IN ring_carrier r /\
                  ring_unit r c /\ ring_unit r c2 /\
                  ring_add r (ring_sub r (ring_mul r s s)
                                (ring_mul r (ring_matrix_trace r Y) s))
                    (ring_matrix_det r Y) = ring_mul r q c /\
                  ring_add r (ring_sub r (ring_mul r s2 s2)
                                (ring_mul r (ring_matrix_trace r Y) s2))
                    (ring_matrix_det r Y) = ring_mul r q c2 /\
                  ~ring_divides r q (ring_sub r s s2) /\
                  a IN ring_carrier r /\ b IN ring_carrier r /\
                  qm IN ring_carrier r /\ ring_unit r c0 /\
                  ring_matrix_det r
                   (ring_matrix_add r (ring_matrix_scalar r a)
                     (ring_matrix_mul r (ring_matrix_scalar r b) Y)) =
                  ring_mul r (ring_mul r q qm) c0
                  ==> ?a2 b2 c1.
                        a2 IN ring_carrier r /\ b2 IN ring_carrier r /\
                        ring_unit r c1 /\
                        ring_matrix_det r
                         (ring_matrix_add r (ring_matrix_scalar r a2)
                           (ring_matrix_mul r (ring_matrix_scalar r b2) Y)) =
                        ring_mul r qm c1 /\
                        (ring_matrix_add r (ring_matrix_scalar r a)
                          (ring_matrix_mul r (ring_matrix_scalar r b) Y) =
                         ring_matrix_mul r
                          (ring_matrix_add r (ring_matrix_scalar r (ring_neg r
                            s))
                            (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r))
                              Y))
                          (ring_matrix_add r (ring_matrix_scalar r a2)
                            (ring_matrix_mul r (ring_matrix_scalar r b2) Y)) \/
                         ring_matrix_add r (ring_matrix_scalar r a)
                          (ring_matrix_mul r (ring_matrix_scalar r b) Y) =
                         ring_matrix_mul r
                          (ring_matrix_add r (ring_matrix_scalar r (ring_neg r
                            s2))
                            (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r))
                              Y))
                          (ring_matrix_add r (ring_matrix_scalar r a2)
                            (ring_matrix_mul r (ring_matrix_scalar r b2) Y)))`,
            REPEAT GEN_TAC THEN
            INTRO_TAC "id qp yy hs hs2 hc hc2 hcs hcs2 hnd ha hb hqm hc0 hdet"
              THEN
            SUBGOAL_THEN `(q:A) IN ring_carrier r /\ ~(q = ring_0 r)`
            STRIP_ASSUME_TAC THENL
             [UNDISCH_TAC `ring_prime r (q:A)` THEN SIMP_TAC[ring_prime];
               ALL_TAC] THEN
            SUBGOAL_THEN
             `!(t:A) (e:A).
                  t IN ring_carrier r /\ ring_unit r e /\
                  ring_add r (ring_sub r (ring_mul r t t)
                                (ring_mul r (ring_matrix_trace r (Y:A^2^2)) t))
                    (ring_matrix_det r Y) = ring_mul r q e /\
                  ring_divides r q (ring_add r a (ring_mul r b t))
                  ==> ?a2 b2 c1.
                        a2 IN ring_carrier r /\ b2 IN ring_carrier r /\
                        ring_unit r c1 /\
                        ring_matrix_det r
                         (ring_matrix_add r (ring_matrix_scalar r a2)
                           (ring_matrix_mul r (ring_matrix_scalar r b2) Y)) =
                        ring_mul r qm c1 /\
                        ring_matrix_add r (ring_matrix_scalar r a)
                         (ring_matrix_mul r (ring_matrix_scalar r b) Y) =
                        ring_matrix_mul r
                         (ring_matrix_add r (ring_matrix_scalar r (ring_neg r
                           t))
                           (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r))
                             Y))
                         (ring_matrix_add r (ring_matrix_scalar r a2)
                           (ring_matrix_mul r (ring_matrix_scalar r b2) Y))`
            (LABEL_TAC "one") THENL
             [X_GEN_TAC `t:A` THEN X_GEN_TAC `e:A` THEN STRIP_TAC THEN
              SUBGOAL_THEN
               `(e:A) IN ring_carrier r /\ ring_inv r e IN ring_carrier r /\
                (c0:A) IN ring_carrier r /\ ring_mul r (ring_inv r e) e = ring_1
                  r`
              STRIP_ASSUME_TAC THENL
               [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_LINV];
                 ALL_TAC] THEN
              MP_TAC(ISPECL [`r:A ring`; `Y:A^2^2`; `q:A`; `t:A`; `e:A`; `a:A`;
                `b:A`]
                LFS_PENCIL_DIVIDE_STEP) THEN
              ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
              DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `b2:A`
                (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                  (LABEL_TAC "hpf"))))) THEN
              SUBGOAL_THEN
               `ring_matrix r
                 (ring_matrix_add r (ring_matrix_scalar r (ring_neg r t))
                   (ring_matrix_mul r (ring_matrix_scalar r (ring_1 r))
                     (Y:A^2^2))) /\
                ring_matrix r
                 (ring_matrix_add r (ring_matrix_scalar r a2)
                   (ring_matrix_mul r (ring_matrix_scalar r b2) (Y:A^2^2)))`
              STRIP_ASSUME_TAC THENL
               [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
                REWRITE_TAC[RING_MATRIX_MUL] THEN MATCH_MP_TAC
                  RING_MATRIX_SCALAR THEN
                ASM_SIMP_TAC[RING_NEG];
                ALL_TAC] THEN
              SUBGOAL_THEN
               `ring_mul r (ring_mul r q e)
                  (ring_matrix_det r
                    (ring_matrix_add r (ring_matrix_scalar r a2)
                      (ring_matrix_mul r (ring_matrix_scalar r b2) (Y:A^2^2))))
                        =
                ring_mul r (ring_mul r q qm) c0`
              ASSUME_TAC THENL
               [REMOVE_THEN "hdet" (SUBST1_TAC o SYM) THEN
                USE_THEN "hpf" SUBST1_TAC THEN
                ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MAT2_PENCIL_DET];
                ALL_TAC] THEN
              MAP_EVERY EXISTS_TAC
               [`a2:A`; `b2:A`; `ring_mul r (ring_inv r e) (c0:A)`] THEN
              ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
              MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
              MAP_EVERY EXISTS_TAC [`r:A ring`; `q:A`] THEN
              ASM_SIMP_TAC[RING_MATRIX_DET; RING_MUL] THEN
              MATCH_MP_TAC ring_cn THEN EXISTS_TAC `e:A` THEN
              ASM_SIMP_TAC[RING_MATRIX_DET];
              ALL_TAC] THEN
            MP_TAC(ISPECL [`r:A ring`; `Y:A^2^2`; `q:A`; `s:A`; `s2:A`; `c:A`;
              `c2:A`;
                           `a:A`; `b:A`] LFS_PENCIL_DET_ROOT_DIVIDES) THEN
            ANTS_TAC THENL
             [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
              MATCH_MP_TAC RING_DIVIDES_RMUL THEN
                ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
              MATCH_MP_TAC RING_DIVIDES_RMUL THEN
                ASM_REWRITE_TAC[RING_DIVIDES_REFL];
              ALL_TAC] THEN
            DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
             [REMOVE_THEN "one" (MP_TAC o SPECL [`s:A`; `c:A`]);
              REMOVE_THEN "one" (MP_TAC o SPECL [`s2:A`; `c2:A`])] THEN
            (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SMT_TAC[]])) in
        prove
         (`!(R:D ring) (K:C ring) (h:D->C) (Y:D^2^2) (q:D) (s:D) (s2:D) (c:D)
            (c2:D).
                field_of_fractions (R,K) h /\ ring_prime R q /\ ring_matrix R Y
                  /\
                s IN ring_carrier R /\ s2 IN ring_carrier R /\
                ring_unit R c /\ ring_unit R c2 /\
                ring_add R (ring_sub R (ring_mul R s s)
                              (ring_mul R (ring_matrix_trace R Y) s))
                  (ring_matrix_det R Y) = ring_mul R q c /\
                ring_add R (ring_sub R (ring_mul R s2 s2)
                              (ring_mul R (ring_matrix_trace R Y) s2))
                  (ring_matrix_det R Y) = ring_mul R q c2 /\
                ~ring_divides R q (ring_sub R s s2)
                ==> !(m:num) (a:D) (b:D) (c0:D).
                      a IN ring_carrier R /\ b IN ring_carrier R /\ ring_unit R
                        c0 /\
                      ring_matrix_det R
                       (ring_matrix_add R (ring_matrix_scalar R a)
                         (ring_matrix_mul R (ring_matrix_scalar R b) Y)) =
                      ring_mul R (ring_pow R q m) c0
                      ==> ?(i:num) (j:num) (a1:D) (b1:D).
                            i + j = m /\ a1 IN ring_carrier R /\
                            b1 IN ring_carrier R /\
                            ring_unit R
                             (ring_matrix_det R
                               (ring_matrix_add R (ring_matrix_scalar R a1)
                                 (ring_matrix_mul R (ring_matrix_scalar R b1)
                                   Y))) /\
                            ring_matrix_map h
                             (ring_matrix_add R (ring_matrix_scalar R a)
                               (ring_matrix_mul R (ring_matrix_scalar R b) Y)) =
                            group_mul (general_linear_group K)
                             (ring_matrix_map h
                               (ring_matrix_add R (ring_matrix_scalar R a1)
                                 (ring_matrix_mul R (ring_matrix_scalar R b1)
                                   Y)))
                             (group_mul (general_linear_group K)
                               (group_pow (general_linear_group K)
                                 (ring_matrix_map h
                                   (ring_matrix_add R
                                     (ring_matrix_scalar R (ring_neg R s))
                                     (ring_matrix_mul R
                                       (ring_matrix_scalar R (ring_1 R)) Y))) i)
                               (group_pow (general_linear_group K)
                                 (ring_matrix_map h
                                   (ring_matrix_add R
                                     (ring_matrix_scalar R (ring_neg R s2))
                                     (ring_matrix_mul R
                                       (ring_matrix_scalar R (ring_1 R)) Y)))
                                         j))`,
          REPEAT GEN_TAC THEN
          INTRO_TAC "ff qp yy hs hs2 hc hc2 hcs hcs2 hnd" THEN
          FIRST_ASSUM(STRIP_ASSUME_TAC o
            MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
          SUBGOAL_THEN
           `(q:D) IN ring_carrier R /\ ~(q = ring_0 R) /\
            (c:D) IN ring_carrier R /\ (c2:D) IN ring_carrier R`
          STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_PRIME_IN_CARRIER] THEN
            UNDISCH_TAC `ring_prime R (q:D)` THEN SIMP_TAC[ring_prime];
            ALL_TAC] THEN
          SUBGOAL_THEN `!x:D. ring_unit R x ==> ~(x = ring_0 R)` (LABEL_TAC
            "unz")
          THENL
           [GEN_TAC THEN ASM_CASES_TAC `x:D = ring_0 R` THEN
            ASM_REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
            UNDISCH_TAC `integral_domain(R:D ring)` THEN
              SIMP_TAC[integral_domain];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!x y. x IN ring_carrier R /\ y IN ring_carrier R
                  ==> ring_matrix R
                       (ring_matrix_add R (ring_matrix_scalar R x)
                         (ring_matrix_mul R (ring_matrix_scalar R y)
                           (Y:D^2^2)))`
          (LABEL_TAC "pfm") THENL
           [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
            REWRITE_TAC[RING_MATRIX_MUL] THEN MATCH_MP_TAC RING_MATRIX_SCALAR
              THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!M:D^2^2. ring_matrix R M /\ ~(ring_matrix_det R M = ring_0 R)
                      ==> ring_matrix_map (h:D->C) M IN
                          group_carrier(general_linear_group(K:C ring))`
          (LABEL_TAC "gl") THENL
           [REPEAT STRIP_TAC THEN
            SUBGOAL_THEN `(h:D->C) (ring_matrix_det R (M:D^2^2)) IN ring_carrier
              K`
            ASSUME_TAC THENL
             [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:D
               ring` THEN
              ASM_REWRITE_TAC[RING_MATRIX_DET];
              ALL_TAC] THEN
            MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
              (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)) THEN
            STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
            ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET] THEN
            MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
                           `ring_matrix_det R (M:D^2^2)`]
                             RING_MONOMORPHISM_EQ_0) THEN
            ASM_REWRITE_TAC[RING_MATRIX_DET];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!x y u v. x IN ring_carrier R /\ y IN ring_carrier R /\
                      u IN ring_carrier R /\ v IN ring_carrier R
                      ==> group_mul (general_linear_group(K:C ring))
                           (ring_matrix_map (h:D->C)
                             (ring_matrix_add R (ring_matrix_scalar R x)
                               (ring_matrix_mul R (ring_matrix_scalar R y)
                                 (Y:D^2^2))))
                           (ring_matrix_map h
                             (ring_matrix_add R (ring_matrix_scalar R u)
                               (ring_matrix_mul R (ring_matrix_scalar R v) Y)))
                                 =
                          group_mul (general_linear_group K)
                           (ring_matrix_map h
                             (ring_matrix_add R (ring_matrix_scalar R u)
                               (ring_matrix_mul R (ring_matrix_scalar R v) Y)))
                           (ring_matrix_map h
                             (ring_matrix_add R (ring_matrix_scalar R x)
                               (ring_matrix_mul R (ring_matrix_scalar R y) Y)))`
          (LABEL_TAC "com") THENL
           [REPEAT STRIP_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
            MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP
              RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
              (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)))) THEN
            DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th]) THEN
            AP_TERM_TAC THEN MATCH_MP_TAC RING_MAT2_PENCIL_MUL_SYM THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2)))
                 IN
            group_carrier(general_linear_group(K:C ring)) /\
            ring_matrix_map h
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) Y)) IN
            group_carrier(general_linear_group K)`
          STRIP_ASSUME_TAC THENL
           [CONJ_TAC THEN USE_THEN "gl" MATCH_MP_TAC THEN
            ASM_SIMP_TAC[RING_NEG; RING_1; RING_MAT2_PENCIL_DET;
                         INTEGRAL_DOMAIN_MUL_EQ_0];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `group_mul (general_linear_group(K:C ring))
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                   (Y:D^2^2))))
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) Y))) =
            group_mul (general_linear_group K)
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) Y)))
             (ring_matrix_map h
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) Y)))`
          ASSUME_TAC THENL
           [USE_THEN "com" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
            ALL_TAC] THEN
          MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
           [REPEAT STRIP_TAC THEN
            SUBGOAL_THEN
             `ring_unit R
               (ring_matrix_det R
                 (ring_matrix_add R (ring_matrix_scalar R a)
                   (ring_matrix_mul R (ring_matrix_scalar R b) (Y:D^2^2))))`
            ASSUME_TAC THENL
             [ASM_REWRITE_TAC[ring_pow] THEN
              ASM_SIMP_TAC[RING_MUL_LID; RING_UNIT_IN_CARRIER];
              ALL_TAC] THEN
            SUBGOAL_THEN
             `ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R a)
                 (ring_matrix_mul R (ring_matrix_scalar R b) (Y:D^2^2))) IN
              group_carrier(general_linear_group(K:C ring))`
            ASSUME_TAC THENL
             [USE_THEN "gl" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
            MAP_EVERY EXISTS_TAC [`0`; `0`; `a:D`; `b:D`] THEN
            ASM_SIMP_TAC[ADD_CLAUSES; group_pow; GROUP_MUL_LID; GROUP_MUL_RID;
                         GROUP_ID];
            ALL_TAC] THEN
          X_GEN_TAC `m:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
          MAP_EVERY X_GEN_TAC [`a:D`; `b:D`; `c0:D`] THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`R:D ring`; `Y:D^2^2`; `q:D`; `s:D`; `s2:D`; `c:D`;
            `c2:D`;
                         `a:D`; `b:D`; `ring_pow R (q:D) m`; `c0:D`]
            LFS_PENCIL_FACTOR_STEP) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[RING_POW; ring_pow]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `a2:D` (X_CHOOSE_THEN `b2:D`
            (X_CHOOSE_THEN `c1:D` (CONJUNCTS_THEN2 ASSUME_TAC
              (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dj")))))))) THEN
          REMOVE_THEN "ih" (MP_TAC o SPECL [`a2:D`; `b2:D`; `c1:D`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `i0:num` (X_CHOOSE_THEN `j0:num`
            (X_CHOOSE_THEN `a3:D` (X_CHOOSE_THEN `b3:D`
              (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                  (LABEL_TAC "fac"))))))))) THEN
          SUBGOAL_THEN
           `ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a3)
               (ring_matrix_mul R (ring_matrix_scalar R b3) (Y:D^2^2))) IN
            group_carrier(general_linear_group(K:C ring))`
          ASSUME_TAC THENL
           [USE_THEN "gl" MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
          MP_TAC(ISPECL
           [`general_linear_group(K:C ring):(C^2^2)group`;
            `ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                  (Y:D^2^2)))`;
            `ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                  (Y:D^2^2)))`;
            `ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R a3)
                (ring_matrix_mul R (ring_matrix_scalar R b3) (Y:D^2^2)))`;
            `i0:num`; `j0:num`] LFS_GROUP_POW_COMMUTE_STEP) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "st1") (LABEL_TAC "st2")) THEN
          REMOVE_THEN "dj" (DISJ_CASES_THEN (LABEL_TAC "ee")) THENL
           [MAP_EVERY EXISTS_TAC [`SUC i0`; `j0:num`; `a3:D`; `b3:D`] THEN
            ASM_REWRITE_TAC[ADD_CLAUSES] THEN
            REMOVE_THEN "st1" MP_TAC THEN ANTS_TAC THENL
             [USE_THEN "com" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
              DISCH_THEN(SUBST1_TAC o SYM)] THEN
            REMOVE_THEN "fac" (SUBST1_TAC o SYM) THEN
            REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
            MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP
              RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
              (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)))) THEN
            ASM_SIMP_TAC[RING_NEG; RING_1];
            MAP_EVERY EXISTS_TAC [`i0:num`; `SUC j0`; `a3:D`; `b3:D`] THEN
            ASM_REWRITE_TAC[ADD_CLAUSES] THEN
            REMOVE_THEN "st2" MP_TAC THEN ANTS_TAC THENL
             [USE_THEN "com" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_1];
              DISCH_THEN(SUBST1_TAC o SYM)] THEN
            REMOVE_THEN "fac" (SUBST1_TAC o SYM) THEN
            REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
            MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP
              RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
              (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)))) THEN
            ASM_SIMP_TAC[RING_NEG; RING_1]]) in
      let LFS_GROUP_TWIST_SOLVE = prove
       (`!(G:A group) (sc:A) (x:A) (p:A) (v:A) (n1:A) (ai:A) (bj:A) (bz:A)
          (am:A) (bm:A).
              sc IN group_carrier G /\ x IN group_carrier G /\
              p IN group_carrier G /\ v IN group_carrier G /\
              n1 IN group_carrier G /\ ai IN group_carrier G /\
              bj IN group_carrier G /\ bz IN group_carrier G /\
              am IN group_carrier G /\ bm IN group_carrier G /\
              group_mul G sc n1 = group_mul G n1 sc /\
              group_mul G sc p = group_mul G p sc /\
              group_mul G n1 p = group_mul G p n1 /\
              group_mul G sc x = group_mul G p (group_mul G ai bj) /\
              group_mul G n1 ai = am /\ group_mul G bj bz = bm /\
              group_mul G am bm = group_mul G sc v
              ==> group_mul G n1 (group_mul G x bz) = group_mul G p v`,
        REPEAT GEN_TAC THEN
        INTRO_TAC "gs gx gp gv gn ga gb gz gam gbm c1 c2 np hx ha hb hab" THEN
        REMOVE_THEN "ha" (SUBST_ALL_TAC o SYM) THEN
        REMOVE_THEN "hb" (SUBST_ALL_TAC o SYM) THEN
        MP_TAC(ISPECL [`G:A group`; `sc:A`;
                       `group_mul G n1 (group_mul G x bz):A`;
                       `group_mul G p v:A`] GROUP_MUL_LCANCEL) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN(SUBST1_TAC o SYM)]
          THEN
        TRANS_TAC EQ_TRANS
         `group_mul G n1 (group_mul G sc (group_mul G x bz)):A` THEN
        CONJ_TAC THENL [REMOVE_THEN "c1" MP_TAC THEN GROUP_TAC; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `group_mul G n1 (group_mul G p (group_mul G ai (group_mul G bj bz))):A`
        THEN CONJ_TAC THENL [REMOVE_THEN "hx" MP_TAC THEN GROUP_TAC; ALL_TAC]
          THEN
        TRANS_TAC EQ_TRANS
         `group_mul G p (group_mul G n1 (group_mul G ai (group_mul G bj bz))):A`
        THEN CONJ_TAC THENL [REMOVE_THEN "np" MP_TAC THEN GROUP_TAC; ALL_TAC]
          THEN
        TRANS_TAC EQ_TRANS `group_mul G p (group_mul G sc v):A` THEN
        CONJ_TAC THENL [REMOVE_THEN "hab" MP_TAC THEN GROUP_TAC; ALL_TAC] THEN
        REMOVE_THEN "c2" MP_TAC THEN GROUP_TAC) in
      let LFS_GL_POW_SCALAR = prove
       (`!(K:A ring) (c:A) (m:num).
              c IN ring_carrier K
              ==> group_pow (general_linear_group K)
                            (ring_matrix_scalar K c:A^N^N) m =
                  ring_matrix_scalar K (ring_pow K c m)`,
        REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC
          THEN
        INDUCT_TAC THEN
        ASM_REWRITE_TAC[group_pow; ring_pow; GENERAL_LINEAR_GROUP;
                        RING_MATRIX_SCALAR_1] THEN
        ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_POW]) in
      prove
       (`!(R:D ring) (K:C ring) (h:D->C) (Y:D^2^2) (q:D) (s:D) (s2:D) (c:D)
          (c2:D) (u:D) (a:C) (b:C) (a0:D) (b0:D) (m:num).
              field_of_fractions (R,K) h /\ ring_prime R q /\ ring_matrix R Y /\
              s IN ring_carrier R /\ s2 IN ring_carrier R /\
              ring_unit R c /\ ring_unit R c2 /\
              ring_add R (ring_sub R (ring_mul R s s)
                            (ring_mul R (ring_matrix_trace R Y) s))
                (ring_matrix_det R Y) = ring_mul R q c /\
              ring_add R (ring_sub R (ring_mul R s2 s2)
                            (ring_mul R (ring_matrix_trace R Y) s2))
                (ring_matrix_det R Y) = ring_mul R q c2 /\
              ~ring_divides R q (ring_sub R s s2) /\
              ring_unit R u /\ a IN ring_carrier K /\ b IN ring_carrier K /\
              ring_matrix_add K (ring_matrix_scalar K a)
               (ring_matrix_mul K (ring_matrix_scalar K b) (ring_matrix_map h
                 Y)) IN
              group_carrier(general_linear_group K) /\
              a0 IN ring_carrier R /\ b0 IN ring_carrier R /\
              h a0 = ring_mul K (ring_pow K (h q) m) a /\
              h b0 = ring_mul K (ring_pow K (h q) m) b /\
              ring_matrix_det R
               (ring_matrix_add R (ring_matrix_scalar R a0)
                 (ring_matrix_mul R (ring_matrix_scalar R b0) Y)) =
              ring_mul R (ring_pow R q (2 * m)) u
              ==> ?(z:int) (y0:D^2^2).
                    y0 IN group_carrier(general_linear_group R) /\
                    ring_matrix_map h y0 =
                    group_mul (general_linear_group K)
                    (group_zpow (general_linear_group K)
                     (ring_matrix_map h
                      (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                       (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) Y)))
                     (--z))
                    (group_mul (general_linear_group K)
                     (ring_matrix_add K (ring_matrix_scalar K a)
                      (ring_matrix_mul K (ring_matrix_scalar K b)
                       (ring_matrix_map h Y)))
                     (group_zpow (general_linear_group K)
                      (ring_matrix_map h
                       (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                        (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                          Y)))
                      z))`,
        REPEAT GEN_TAC THEN
        INTRO_TAC
         "ff qp yy hs hs2 hc hc2 hcs hcs2 hnd hu ha hb hxg ha0 hb0 ea eb hd"
           THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o
          MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
        SUBGOAL_THEN
         `(q:D) IN ring_carrier R /\ ~(q = ring_0 R) /\
          (c:D) IN ring_carrier R /\ (c2:D) IN ring_carrier R /\
          (u:D) IN ring_carrier R`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_PRIME_IN_CARRIER] THEN
          UNDISCH_TAC `ring_prime R (q:D)` THEN SIMP_TAC[ring_prime];
          ALL_TAC] THEN
        SUBGOAL_THEN `(h:D->C) q IN ring_carrier K /\ ~(h q = ring_0 K)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `R:D ring` THEN ASM_REWRITE_TAC[];
            MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `q:D`]
              RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN `!x:D. ring_unit R x ==> ~(x = ring_0 R)` (LABEL_TAC "unz")
        THENL
         [GEN_TAC THEN ASM_CASES_TAC `x:D = ring_0 R` THEN
          ASM_REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
          UNDISCH_TAC `integral_domain(R:D ring)` THEN
            SIMP_TAC[integral_domain];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!x y. x IN ring_carrier R /\ y IN ring_carrier R
                ==> ring_matrix R
                     (ring_matrix_add R (ring_matrix_scalar R x)
                       (ring_matrix_mul R (ring_matrix_scalar R y) (Y:D^2^2)))`
        (LABEL_TAC "pfm") THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_ADD THEN
          REWRITE_TAC[RING_MATRIX_MUL] THEN MATCH_MP_TAC RING_MATRIX_SCALAR THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_matrix K (ring_matrix_map (h:D->C) (Y:D^2^2))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:D ring` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!M:C^2^2. M IN group_carrier(general_linear_group(K:C ring))
                    ==> ring_matrix K M`
        (LABEL_TAC "glm") THENL
         [SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `Y:D^2^2`; `q:D`;
          `s:D`;
                       `s2:D`; `c:D`; `c2:D`] LFS_PENCIL_FACTOR) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`2 * m:num`; `a0:D`; `b0:D`; `u:D`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
          (X_CHOOSE_THEN `a1:D` (X_CHOOSE_THEN `b1:D`
            (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
              (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
                (LABEL_TAC "fac"))))))))) THEN
        MP_TAC(ISPECL [`R:D ring`; `Y:D^2^2`; `q:D`; `s:D`; `s2:D`; `c:D`;
                       `c2:D`] LFS_QUADRATIC_ROOTS_PRODUCT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e0:D` (X_CHOOSE_THEN `f0:D`
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 (LABEL_TAC "wp") (LABEL_TAC "wd")))))) THEN
        SUBGOAL_THEN
         `ring_matrix_add R (ring_matrix_scalar R a1)
           (ring_matrix_mul R (ring_matrix_scalar R b1)
            (Y:D^2^2)) IN
          group_carrier(general_linear_group R) /\
          ring_matrix_add R (ring_matrix_scalar R e0)
           (ring_matrix_mul R (ring_matrix_scalar R f0)
            (Y:D^2^2)) IN
          group_carrier(general_linear_group R)`
        STRIP_ASSUME_TAC THENL
         [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
          ASM_SIMP_TAC[RING_UNIT_MUL];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_map (h:D->C)
           (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
            (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
             (Y:D^2^2))) IN
          group_carrier(general_linear_group K) /\
          ring_matrix_map (h:D->C)
           (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
            (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
             (Y:D^2^2))) IN
          group_carrier(general_linear_group K) /\
          ring_matrix_map (h:D->C)
           (ring_matrix_add R (ring_matrix_scalar R a1)
            (ring_matrix_mul R (ring_matrix_scalar R b1)
             (Y:D^2^2))) IN
          group_carrier(general_linear_group K) /\
          ring_matrix_map (h:D->C)
           (ring_matrix_add R (ring_matrix_scalar R e0)
            (ring_matrix_mul R (ring_matrix_scalar R f0)
             (Y:D^2^2))) IN
          group_carrier(general_linear_group K)`
        STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THEN MATCH_MP_TAC FIELD_OF_FRACTIONS_MATRIX_MAP_GL
           THEN
          EXISTS_TAC `R:D ring` THEN
          ASM_SIMP_TAC[RING_NEG; RING_1; RING_MAT2_PENCIL_DET;
                       INTEGRAL_DOMAIN_MUL_EQ_0; RING_UNIT_MUL];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_unit K ((h:D->C) q)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(ring_matrix_scalar K ((h:D->C) q):C^2^2) IN
          group_carrier(general_linear_group K)`
        ASSUME_TAC THENL
         [REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
          ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_DET_SCALAR;
            RING_UNIT_POW;
                       RING_UNIT_IN_CARRIER];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (group_pow (general_linear_group K)
             (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)
           (ring_matrix_add K (ring_matrix_scalar K a)
             (ring_matrix_mul K (ring_matrix_scalar K b)
              (ring_matrix_map (h:D->C) (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2))))
           (group_mul (general_linear_group K)
             (group_pow (general_linear_group K)
               (ring_matrix_map (h:D->C)
                 (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                   (Y:D^2^2)))) i)
             (group_pow (general_linear_group K)
               (ring_matrix_map (h:D->C)
                 (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                   (Y:D^2^2)))) j))`
        ASSUME_TAC THENL
         [REMOVE_THEN "fac" (SUBST1_TAC o SYM) THEN
          ASM_SIMP_TAC[LFS_GL_POW_SCALAR] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]
            THEN
          ASM_SIMP_TAC[RING_MAT2_PENCIL_SCALAR_MUL; RING_POW] THEN
          CONV_TAC SYM_CONV THEN
          MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
            (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)) THEN
          STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2))))
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_scalar K ((h:D->C) q):C^2^2)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R e0)
              (ring_matrix_mul R (ring_matrix_scalar R f0)
               (Y:D^2^2))))`
        (LABEL_TAC "e") THENL
         [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
          TRANS_TAC EQ_TRANS
           `ring_matrix_map (h:D->C)
             (ring_matrix_mul R
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2))))` THEN
          CONJ_TAC THENL [ALL_TAC; USE_THEN "wp" SUBST1_TAC] THEN
          MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
            (ASSUME `ring_homomorphism(R:D ring,K:C ring) h`)) THEN
          STRIP_TAC THEN
          ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL; RING_NEG; RING_1];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2))))
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2))))
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2)))) /\
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2))))
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2))))
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2))))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_PENCIL_COMMUTE THEN
          ASM_SIMP_TAC[RING_NEG; RING_1];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (ring_matrix_scalar K ((h:D->C) q):C^2^2)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R e0)
              (ring_matrix_mul R (ring_matrix_scalar R f0)
               (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R e0)
              (ring_matrix_mul R (ring_matrix_scalar R f0)
               (Y:D^2^2))))
           (ring_matrix_scalar K ((h:D->C) q):C^2^2)`
        ASSUME_TAC THENL
         [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
          MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (group_pow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) m)
           (group_pow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) m) =
          group_mul (general_linear_group K)
           (group_pow (general_linear_group K)
             (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)
           (group_pow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R e0)
                (ring_matrix_mul R (ring_matrix_scalar R f0)
                 (Y:D^2^2)))) m)`
        ASSUME_TAC THENL
         [MP_TAC(ISPECL
           [`general_linear_group(K:C ring):(C^2^2)group`;
            `ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))`;
            `ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))`; `m:num`] GROUP_MUL_POW) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN(SUBST1_TAC o SYM)] THEN
          MP_TAC(ISPECL
           [`general_linear_group(K:C ring):(C^2^2)group`;
            `ring_matrix_scalar K ((h:D->C) q):C^2^2`;
            `ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R e0)
               (ring_matrix_mul R (ring_matrix_scalar R f0)
                (Y:D^2^2)))`; `m:num`] GROUP_MUL_POW) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN(SUBST1_TAC o SYM)] THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN USE_THEN "e" ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!M:C^2^2. M IN group_carrier(general_linear_group K) ==>
           group_mul (general_linear_group K)
            (group_pow (general_linear_group K)
              (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)
            (M) =
           group_mul (general_linear_group K)
            (M)
            (group_pow (general_linear_group K)
              (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)`
        (LABEL_TAC "cen") THENL
         [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LFS_GL_POW_SCALAR] THEN
          REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
          MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_SIMP_TAC[RING_POW];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (group_pow (general_linear_group K)
             (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)
           (group_zpow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) (--(&i - &m))) =
          group_mul (general_linear_group K)
           (group_zpow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) (--(&i - &m)))
           (group_pow (general_linear_group K)
             (ring_matrix_scalar K ((h:D->C) q):C^2^2) m) /\
          group_mul (general_linear_group K)
           (group_pow (general_linear_group K)
             (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2))))
           (group_pow (general_linear_group K)
             (ring_matrix_scalar K ((h:D->C) q):C^2^2) m)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "cen" MATCH_MP_TAC THEN
           ASM_SIMP_TAC[GROUP_ZPOW];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (group_zpow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) (--(&i - &m)))
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2)))) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2))))
           (group_zpow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) (--(&i - &m)))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (group_zpow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) (--(&i - &m)))
           (group_pow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) i) =
          group_pow (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2)))) m`
        ASSUME_TAC THENL
         [REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
          ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group K)
           (group_pow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) j)
           (group_zpow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
                (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                 (Y:D^2^2)))) (&i - &m)) =
          group_pow (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
               (Y:D^2^2)))) m`
        ASSUME_TAC THENL
         [REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
          ASM_SIMP_TAC[GSYM GROUP_ZPOW_ADD] THEN AP_TERM_TAC THEN
          SUBGOAL_THEN `&i + &j:int = &2 * &m` MP_TAC THENL
           [ASM_REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_MUL; INT_OF_NUM_EQ];
            INT_ARITH_TAC];
          ALL_TAC] THEN
        EXISTS_TAC `&i - &m:int` THEN
        EXISTS_TAC
         `group_mul (general_linear_group R)
           (ring_matrix_add R (ring_matrix_scalar R a1)
             (ring_matrix_mul R (ring_matrix_scalar R b1)
              (Y:D^2^2)))
           (group_pow (general_linear_group R)
             (ring_matrix_add R (ring_matrix_scalar R e0)
               (ring_matrix_mul R (ring_matrix_scalar R f0)
                (Y:D^2^2))) m)` THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
        SUBGOAL_THEN
         `group_homomorphism (general_linear_group R:(D^2^2)group,
                              general_linear_group K)
                             (ring_matrix_map (h:D->C))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
        SUBGOAL_THEN
         `ring_matrix_map (h:D->C)
           (group_mul (general_linear_group R)
             (ring_matrix_add R (ring_matrix_scalar R a1)
               (ring_matrix_mul R (ring_matrix_scalar R b1)
                (Y:D^2^2)))
             (group_pow (general_linear_group R)
               (ring_matrix_add R (ring_matrix_scalar R e0)
                 (ring_matrix_mul R (ring_matrix_scalar R f0)
                  (Y:D^2^2))) m)) =
          group_mul (general_linear_group K)
           (ring_matrix_map (h:D->C)
             (ring_matrix_add R (ring_matrix_scalar R a1)
              (ring_matrix_mul R (ring_matrix_scalar R b1)
               (Y:D^2^2))))
           (group_pow (general_linear_group K)
             (ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R e0)
                (ring_matrix_mul R (ring_matrix_scalar R f0)
                 (Y:D^2^2)))) m)`
        SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(ISPECL
         [`general_linear_group(K:C ring):(C^2^2)group`;
          `group_pow (general_linear_group K)
            (ring_matrix_scalar K ((h:D->C) q):C^2^2) m`;
          `ring_matrix_add K (ring_matrix_scalar K a)
            (ring_matrix_mul K (ring_matrix_scalar K b)
             (ring_matrix_map (h:D->C) (Y:D^2^2)))`;
          `ring_matrix_map (h:D->C)
            (ring_matrix_add R (ring_matrix_scalar R a1)
             (ring_matrix_mul R (ring_matrix_scalar R b1)
              (Y:D^2^2)))`;
          `group_pow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R e0)
               (ring_matrix_mul R (ring_matrix_scalar R f0)
                (Y:D^2^2)))) m`;
          `group_zpow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))) (--(&i - &m))`;
          `group_pow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))) i`;
          `group_pow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))) j`;
          `group_zpow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))) (&i - &m)`;
          `group_pow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))) m`;
          `group_pow (general_linear_group K)
            (ring_matrix_map (h:D->C)
              (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s2))
               (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                (Y:D^2^2)))) m`]
         LFS_GROUP_TWIST_SOLVE) THEN
        REPEAT CONJ_TAC THEN
        (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_SIMP_TAC[GROUP_POW; GROUP_ZPOW])) in
    let LFS_TWIST_ZPOW_DESCENT =
      let LFS_TWIST_CONJ_DESCENT = prove
       (`!(R:D ring) (K:C ring) (h:D->C) (s:C->C) (s':D->D) (n:num)
          (P:C^2^2) (dl:C^2^2) (y0:D^2^2) (M0:D^2^2).
              field_of_fractions (R,K) h /\ lattice_integral_aut ((R,K),h)
                (s,s') /\
              (!x. x IN ring_carrier K ==> ITER n s x = x) /\
              P IN group_carrier(general_linear_group K) /\
              dl IN group_carrier(general_linear_group K) /\
              y0 IN group_carrier(general_linear_group R) /\
              M0 IN group_carrier(general_linear_group R) /\
              ring_matrix_map h y0 =
              group_mul (general_linear_group K)
               (group_inv (general_linear_group K) P)
               (group_mul (general_linear_group K) dl (ring_matrix_map s P)) /\
              sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n dl =
              ring_matrix_map h M0 /\
              group_mul (general_linear_group K) P (ring_matrix_map h M0) =
              group_mul (general_linear_group K) (ring_matrix_map h M0) P
              ==> twisted_unit_orbital_count (R,K) h dl s =
                  twisted_unit_orbital_count (R,K) h (ring_matrix_map h y0) s /\
                  sigma_norm_pow (general_linear_group R) (ring_matrix_map s') n
                    y0 =
                  M0`,
        REPEAT GEN_TAC THEN
        INTRO_TAC "ff aut itn gp gd gy gm hy hn hc" THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o
          MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
        SUBGOAL_THEN `ring_homomorphism(K:C ring,K) s` ASSUME_TAC THENL
         [UNDISCH_TAC
           `lattice_integral_aut ((R:D ring,K:C ring),(h:D->C)) (s,s')` THEN
          REWRITE_TAC[lattice_integral_aut] THEN
          MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix K (P:C^2^2) /\ ring_matrix K (dl:C^2^2) /\
          ring_matrix R (M0:D^2^2) /\ ring_unit R (ring_matrix_det R M0)`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `(P:C^2^2) IN group_carrier(general_linear_group K)` THEN
          UNDISCH_TAC `(dl:C^2^2) IN group_carrier(general_linear_group K)` THEN
          UNDISCH_TAC `(M0:D^2^2) IN group_carrier(general_linear_group R)` THEN
          REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_matrix K (ring_matrix_map (s:C->C) (P:C^2^2))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `K:C ring` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_homomorphism (general_linear_group K:(C^2^2)group,
                              general_linear_group K)
                             (ring_matrix_map (s:C->C))`
        ASSUME_TAC THENL
         [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ITER n (ring_matrix_map (s:C->C)) (P:C^2^2) = P`
        ASSUME_TAC THENL
         [SUBGOAL_THEN
           `!k. ITER k (ring_matrix_map (s:C->C)) (P:C^2^2) =
                (lambda i j. ITER k s (P$i$j))`
          (fun th -> REWRITE_TAC[th]) THENL
           [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER; ring_matrix_map] THEN
            SIMP_TAC[CART_EQ; LAMBDA_BETA];
            ALL_TAC] THEN
          SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN
          UNDISCH_TAC `ring_matrix K (P:C^2^2)` THEN
          UNDISCH_TAC `!x. x IN ring_carrier K ==> ITER n (s:C->C) x = x` THEN
          REWRITE_TAC[ring_matrix] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_map (h:D->C) (M0:D^2^2) IN
          group_carrier(general_linear_group K)`
        ASSUME_TAC THENL
         [MATCH_MP_TAC FIELD_OF_FRACTIONS_MATRIX_MAP_GL THEN EXISTS_TAC `R:D
           ring` THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          UNDISCH_TAC `ring_unit R (ring_matrix_det R (M0:D^2^2))` THEN
          ASM_REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN
          UNDISCH_TAC `integral_domain(R:D ring)` THEN
            SIMP_TAC[integral_domain];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [USE_THEN "hy" SUBST1_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
          SUBGOAL_THEN
           `ring_matrix_mul K (ring_matrix_inv K P)
              (ring_matrix_mul K dl (ring_matrix_map s P)) =
            ring_matrix_mul K (ring_matrix_mul K (ring_matrix_inv K (P:C^2^2))
              dl)
              (ring_matrix_map (s:C->C) P)`
          SUBST1_TAC THENL
           [MATCH_MP_TAC RING_MATRIX_MUL_ASSOC THEN
            ASM_REWRITE_TAC[RING_MATRIX_INV];
            ALL_TAC] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC
            TWISTED_UNIT_ORBITAL_COUNT_SIGMA_CONJ THEN
          EXISTS_TAC `s':D->D` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `s:C->C`; `s':D->D`;
                       `n:num`; `y0:D^2^2`] SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP)
                         THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`;
          `sigma_norm_pow (general_linear_group R) (ring_matrix_map (s':D->D)) n
             (y0:D^2^2)`; `M0:D^2^2`] RING_MATRIX_MAP_INJECTIVE) THEN
        ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          UNDISCH_TAC
           `sigma_norm_pow (general_linear_group R) (ring_matrix_map (s':D->D))
             n
              (y0:D^2^2) IN group_carrier(general_linear_group R)` THEN
          SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`general_linear_group(K:C ring):(C^2^2)group`;
                       `ring_matrix_map (s:C->C):C^2^2->C^2^2`; `n:num`;
                       `P:C^2^2`; `dl:C^2^2`] SIGMA_NORM_POW_SIGMA_CONJ) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        REMOVE_THEN "hc" (fun th -> REWRITE_TAC[GSYM th]) THEN
        ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID; GROUP_INV])
          in
      prove
       (`!(R:D ring) (K:C ring) (h:D->C) (s:C->C) (s':D->D) (n:num)
          (T1:C^2^2) (T2:C^2^2) (X:C^2^2) (y0:D^2^2) (M0:D^2^2) (z:int).
              field_of_fractions (R,K) h /\ lattice_integral_aut ((R,K),h)
                (s,s') /\
              (!x. x IN ring_carrier K ==> ITER n s x = x) /\
              T1 IN group_carrier(general_linear_group K) /\
              X IN group_carrier(general_linear_group K) /\
              y0 IN group_carrier(general_linear_group R) /\
              M0 IN group_carrier(general_linear_group R) /\
              ring_matrix_map s T1 = T2 /\
              group_mul (general_linear_group K) T1 (ring_matrix_map h M0) =
              group_mul (general_linear_group K) (ring_matrix_map h M0) T1 /\
              ring_matrix_map h y0 =
              group_mul (general_linear_group K)
               (group_zpow (general_linear_group K) T1 (--z))
               (group_mul (general_linear_group K) X
                 (group_zpow (general_linear_group K) T2 z)) /\
              sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n X =
              ring_matrix_map h M0
              ==> twisted_unit_orbital_count (R,K) h X s =
                  twisted_unit_orbital_count (R,K) h (ring_matrix_map h y0) s /\
                  sigma_norm_pow (general_linear_group R) (ring_matrix_map s') n
                    y0 =
                  M0`,
        REPEAT GEN_TAC THEN
        INTRO_TAC "ff la it t1 xg yg mg st cm hy nm" THEN
        USE_THEN "la"
         (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
        USE_THEN "ff"
         (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
        SUBGOAL_THEN `ring_homomorphism(K,K) (s:C->C)` ASSUME_TAC THENL
         [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
          ASM_REWRITE_TAC[GSYM ring_automorphism];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_homomorphism (general_linear_group K:(C^2^2)group,
                              general_linear_group K) (ring_matrix_map (s:C->C))
                                /\
          group_homomorphism (general_linear_group R:(D^2^2)group,
                              general_linear_group K) (ring_matrix_map
                                (h:D->C))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP
           THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_map (h:D->C) (M0:D^2^2) IN
          group_carrier(general_linear_group K)`
        ASSUME_TAC THENL
         [UNDISCH_TAC
           `group_homomorphism (general_linear_group R:(D^2^2)group,
                                general_linear_group K)
                               (ring_matrix_map (h:D->C))` THEN
          REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `group_zpow (general_linear_group K) (T1:C^2^2) z IN
          group_carrier(general_linear_group K) /\
          group_mul (general_linear_group K)
           (group_zpow (general_linear_group K) T1 z)
           (ring_matrix_map (h:D->C) M0) =
          group_mul (general_linear_group K) (ring_matrix_map h M0)
           (group_zpow (general_linear_group K) T1 z)`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_ZPOW] THEN MATCH_MP_TAC GROUP_COMMUTES_ZPOW THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MATCH_MP_TAC LFS_TWIST_CONJ_DESCENT THEN
        EXISTS_TAC `group_zpow (general_linear_group K) (T1:C^2^2) z` THEN
        REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        USE_THEN "hy" SUBST1_TAC THEN
        ASM_SIMP_TAC[GROUP_ZPOW_NEG; MATCH_MP GROUP_HOMOMORPHISM_ZPOW
         (ASSUME `group_homomorphism (general_linear_group K:(C^2^2)group,
                                      general_linear_group K)
                                     (ring_matrix_map (s:C->C))`)]) in
    prove
     (`!(R:D ring) (K:C ring) (h:D->C) (s:C->C) (s':D->D) (n:num) (Y:D^2^2)
        (q:D) (s1:D) (c:D) (u:D) (a:C) (b:C) (x:D) (y:D) (M0:D^2^2).
            DVR R /\ field_of_fractions (R,K) h /\
            lattice_integral_aut ((R,K),h) (s,s') /\
            (!v. v IN ring_carrier K ==> ITER n s v = v) /\
            ring_irreducible R q /\ ring_matrix R Y /\ ring_matrix_map s' Y = Y
              /\
            s1 IN ring_carrier R /\ s' s1 IN ring_carrier R /\
            ring_unit R c /\ ring_unit R (s' c) /\
            ring_add R (ring_sub R (ring_mul R s1 s1)
                          (ring_mul R (ring_matrix_trace R Y) s1))
              (ring_matrix_det R Y) = ring_mul R q c /\
            ring_add R (ring_sub R (ring_mul R (s' s1) (s' s1))
                          (ring_mul R (ring_matrix_trace R Y) (s' s1)))
              (ring_matrix_det R Y) = ring_mul R q (s' c) /\
            ~ring_divides R q (ring_sub R s1 (s' s1)) /\
            ring_unit R u /\ a IN ring_carrier K /\ b IN ring_carrier K /\
            ring_matrix_add K (ring_matrix_scalar K a)
             (ring_matrix_mul K (ring_matrix_scalar K b) (ring_matrix_map h Y))
               IN
            group_carrier(general_linear_group K) /\
            ring_matrix_det K
             (ring_matrix_add K (ring_matrix_scalar K a)
               (ring_matrix_mul K (ring_matrix_scalar K b)
                 (ring_matrix_map h Y))) = h u /\
            x IN ring_carrier R /\ y IN ring_carrier R /\
            M0 IN group_carrier(general_linear_group R) /\
            M0 = ring_matrix_add R (ring_matrix_scalar R x)
                   (ring_matrix_mul R (ring_matrix_scalar R y) Y) /\
            sigma_norm_pow (general_linear_group K) (ring_matrix_map s) n
             (ring_matrix_add K (ring_matrix_scalar K a)
               (ring_matrix_mul K (ring_matrix_scalar K b)
                 (ring_matrix_map h Y))) =
            ring_matrix_map h M0
            ==> ?y0. y0 IN group_carrier(general_linear_group R) /\
                     twisted_unit_orbital_count (R,K) h
                      (ring_matrix_add K (ring_matrix_scalar K a)
                        (ring_matrix_mul K (ring_matrix_scalar K b)
                          (ring_matrix_map h Y))) s =
                     twisted_unit_orbital_count (R,K) h (ring_matrix_map h y0) s
                       /\
                     sigma_norm_pow (general_linear_group R) (ring_matrix_map
                       s')
                       n y0 = M0`,
      REPEAT GEN_TAC THEN
      INTRO_TAC
      "dv ff la it qi yy sy s1 s2 cu cv e1 e2 nd uu ha hb xg hd hx hy mg me nm"
        THEN
      USE_THEN "dv" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
      USE_THEN "ff"
       (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
      USE_THEN "la"
       (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
      SUBGOAL_THEN `ring_homomorphism(R,R) (s':D->D)` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[GSYM ring_automorphism];
        ALL_TAC] THEN
      SUBGOAL_THEN `~trivial_ring (R:D ring)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING]; ALL_TAC] THEN
      SUBGOAL_THEN `!w:D. ring_unit R w ==> ~(w = ring_0 R)` (LABEL_TAC "un")
      THENL
       [GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_unit R (ring_0 R:D)` THEN
        ASM_REWRITE_TAC[RING_UNIT_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `(q:D) IN ring_carrier R /\ ~(q = ring_0 R)`
      STRIP_ASSUME_TAC THENL
       [USE_THEN "qi" (MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
        SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_prime R (q:D)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`R:D ring`; `q:D`] PID_IRREDUCIBLE_EQ_PRIME) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_neg R (s1:D) IN ring_carrier R /\
        ring_neg R ((s':D->D) s1) IN ring_carrier R`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG]; ALL_TAC] THEN
      REMOVE_THEN "me" (fun me ->
       SUBGOAL_THEN
        `group_mul (general_linear_group K)
          (ring_matrix_map (h:D->C)
            (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s1))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2))))
          (ring_matrix_map h (M0:D^2^2)) =
         group_mul (general_linear_group K) (ring_matrix_map h M0)
          (ring_matrix_map h
            (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s1))
              (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2))))`
       (LABEL_TAC "cm") THENL
        [SUBST1_TAC me THEN MATCH_MP_TAC RING_MATRIX_MAP_PENCIL_COMMUTE THEN
         ASM_SIMP_TAC[RING_1];
         ALL_TAC]) THEN
      SUBGOAL_THEN
       `!(t:D) (c0:D).
          t IN ring_carrier R /\ ring_unit R c0 /\
          ring_add R (ring_sub R (ring_mul R t t)
                        (ring_mul R (ring_matrix_trace R Y) t))
            (ring_matrix_det R Y) = ring_mul R q c0
          ==> ring_matrix_map (h:D->C)
               (ring_matrix_add R (ring_matrix_scalar R (ring_neg R t))
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R))
                   (Y:D^2^2))) IN
              group_carrier(general_linear_group K)`
      (LABEL_TAC "tg") THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_OF_FRACTIONS_MATRIX_MAP_GL THEN
        EXISTS_TAC `R:D ring` THEN
        SUBGOAL_THEN
         `ring_neg R (t:D) IN ring_carrier R /\ (c0:D) IN ring_carrier R /\
          ~(c0 = ring_0 R)`
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_NEG; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MAT2_PENCIL_DET; RING_MATRIX_ADD; RING_MATRIX_SCALAR;
                     RING_MATRIX_MUL; RING_1; INTEGRAL_DOMAIN_MUL_EQ_0];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `Y:D^2^2`; `q:D`; `u:D`;
                     `a:C`; `b:C`] LFS_PENCIL_INTEGRAL_SCALE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a0:D`
        (X_CHOOSE_THEN `b0:D` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`R:D ring`; `K:C ring`; `h:D->C`; `Y:D^2^2`; `q:D`; `s1:D`;
                     `(s':D->D) s1`; `c:D`; `(s':D->D) c`; `u:D`; `a:C`; `b:C`;
                     `a0:D`; `b0:D`; `m:num`] LFS_PENCIL_TWIST_FACTOR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:int` (X_CHOOSE_THEN `y0:D^2^2`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `y0:D^2^2` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC LFS_TWIST_ZPOW_DESCENT THEN
      MAP_EVERY EXISTS_TAC
       [`ring_matrix_map (h:D->C)
          (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s1))
            (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2)))`;
        `ring_matrix_map (h:D->C)
          (ring_matrix_add R (ring_matrix_scalar R (ring_neg R ((s':D->D) s1)))
            (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2)))`;
        `z:int`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [USE_THEN "tg" MATCH_MP_TAC THEN EXISTS_TAC `c:D` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_matrix_map (h:D->C) (ring_matrix_map (s':D->D)
          (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s1))
            (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2))))`
              THEN
      CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_matrix_map (\w. (h:D->C) ((s':D->D) w))
           (ring_matrix_add R (ring_matrix_scalar R (ring_neg R s1))
             (ring_matrix_mul R (ring_matrix_scalar R (ring_1 R)) (Y:D^2^2)))`
               THEN
        CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
        MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
        EXISTS_TAC `R:D ring` THEN
        ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_SCALAR; RING_MATRIX_MUL;
                     RING_1];
        AP_TERM_TAC] THEN
      MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
        (ASSUME `ring_homomorphism(R:D ring,R) (s':D->D)`)) THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR; RING_MATRIX_MUL; RING_1;
        MATCH_MP RING_HOMOMORPHISM_NEG
         (ASSUME `ring_homomorphism(R:D ring,R) (s':D->D)`);
        MATCH_MP RING_HOMOMORPHISM_1
         (ASSUME `ring_homomorphism(R:D ring,R) (s':D->D)`)]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (d:num) (n:num)
      (gm:B^2^2) (ug:B) (Yg:B^2^2) (dl:C^2^2).
          DVR R /\ field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          ring_irreducible R p /\ ring_irreducible R' (j' p) /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ 0 < n /\
          (!x. x IN ring_carrier R /\
               ~(ring_coset R (ideal_generated R {p}) x =
                 ring_0 (quotient_ring R (ideal_generated R {p})))
               ==> ring_unit R x) /\
          (!x. x IN ring_carrier R' /\
               ~(ring_coset R' (ideal_generated R' {j' p}) x =
                 ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
               ==> ring_unit R' x) /\
          gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
          ring_matrix R Yg /\
          gm = ring_matrix_add R (ring_matrix_scalar R ug)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                   /\
          (!(t:B->bool) (v:(B->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
              ring_vector (quotient_ring R (ideal_generated R {p})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {p}))) /\
          (?s0. s0 IN ring_carrier R' /\
                ring_divides R' (j' p)
                 (ring_add R'
                   (ring_sub R' (ring_mul R' s0 s0)
                     (ring_mul R'
                       (ring_matrix_trace R' (ring_matrix_map j' Yg)) s0))
                   (ring_matrix_det R' (ring_matrix_map j' Yg))) /\
                ~ring_divides R' (j' p) (ring_sub R' s0 (s' s0))) /\
          dl IN group_carrier(general_linear_group K') /\
          sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n dl =
          ring_matrix_map j (ring_matrix_map h gm)
          ==> ?d0. d0 IN group_carrier(general_linear_group R') /\
                   twisted_unit_orbital_count (R',K') h' dl s =
                   twisted_unit_orbital_count (R',K') h'
                     (ring_matrix_map h' d0) s /\
                   sigma_norm_pow (general_linear_group R') (ring_matrix_map s')
                     n d0 =
                   ring_matrix_map j' gm`,
    REPEAT GEN_TAC THEN
    INTRO_TAC
     "db ff dv fs lh la ir is sr sj it np hb hu gg ug yg ge ha hs dg nm" THEN
    USE_THEN "lh"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom]) THEN
    USE_THEN "la"
     (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut]) THEN
    USE_THEN "dv" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
    USE_THEN "ff"
     (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    USE_THEN "fs"
     (STRIP_ASSUME_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    USE_THEN "db" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
    SUBGOAL_THEN `ring_homomorphism(K',K') (s:C->C)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(p:B) IN ring_carrier R /\ (j':B->D) p IN ring_carrier R' /\
      ~((j':B->D) p = ring_0 R')`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "ir" MP_TAC THEN USE_THEN "is" MP_TAC THEN
      REWRITE_TAC[ring_irreducible] THEN STRIP_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "ug" (ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    SUBGOAL_THEN `ring_matrix R (gm:B^2^2) /\ ring_matrix K' (dl:C^2^2)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "gg" MP_TAC THEN USE_THEN "dg" MP_TAC THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2)) /\
      ring_matrix K' (ring_matrix_map (h':D->C) (ring_matrix_map j' Yg)) /\
      ring_matrix K (ring_matrix_map (h:B->A) (gm:B^2^2)) /\
      ring_matrix R' (ring_matrix_map j' gm)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THENL
       [EXISTS_TAC `R:B ring`; EXISTS_TAC `R':D ring`; EXISTS_TAC `R:B ring`;
        EXISTS_TAC `R:B ring`] THEN
      CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(j':B->D) ug IN ring_carrier R' /\
      (h':D->C) (j' ug) IN ring_carrier K' /\
      (h':D->C) (j' p) IN ring_carrier K' /\
      ~((h':D->C) (j' p) = ring_0 K')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `R':D ring` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_pow K' ((h':D->C) ((j':B->D) p)) d IN ring_carrier K' /\
      ~(ring_pow K' ((h':D->C) ((j':B->D) p)) d = ring_0 K')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0;
                   FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (gm:B^2^2)) =
      ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) gm)`
    (LABEL_TAC "jh") THENL
     [TRANS_TAC EQ_TRANS
       `ring_matrix_map (\x. (h':D->C) ((j':B->D) x)) (gm:B^2^2)` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN
      (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:C->C) (ring_matrix_map (j:A->C)
         (ring_matrix_map (h:B->A) (gm:B^2^2))) =
      ring_matrix_map j (ring_matrix_map h gm)`
    (LABEL_TAC "sjh") THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `K:A ring` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sj" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (ring_matrix_map (h:B->A) (gm:B^2^2)) =
      ring_matrix_add K' (ring_matrix_scalar K' ((h':D->C) ((j':B->D) ug)))
        (ring_matrix_mul K'
           (ring_matrix_scalar K' (ring_pow K' (h' (j' p)) d))
           (ring_matrix_map h' (ring_matrix_map j' (Yg:B^2^2))))`
    (LABEL_TAC "nf") THENL
     [USE_THEN "jh" SUBST1_TAC THEN USE_THEN "ge" SUBST1_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `p:B`; `Yg:B^2^2`;
                     `ug:B`; `d:num`] UOC_MAP_DEPTH_FORM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ge" (fun ge ->
     SUBGOAL_THEN
      `ring_matrix_map (j':B->D) (gm:B^2^2) =
       ring_matrix_add R' (ring_matrix_scalar R' (j' ug))
         (ring_matrix_mul R' (ring_matrix_scalar R' (ring_pow R' (j' p) d))
            (ring_matrix_map j' (Yg:B^2^2)))`
     (LABEL_TAC "mf") THENL
      [SUBST1_TAC ge THEN MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN
       ASM_REWRITE_TAC[];
       ALL_TAC]) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                   `n:num`; `gm:B^2^2`; `dl:C^2^2`]
                     LATTICE_INTEGRAL_DET_UNIT_OF_NORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:D`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw"))) THEN
    SUBGOAL_THEN `ring_unit R ((Yg:B^2^2)$1$2) /\ ~(Yg$1$2 = ring_0 R)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MAT2_ANISOTROPIC_OFFDIAG THEN
      EXISTS_TAC `p:B` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit R' ((ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2) /\
      ~((ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2 = ring_0 R')`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`j':B->D`; `Yg:B^2^2`; `1:num`; `2:num`]
        RING_MATRIX_MAP_COMPONENT) THEN
      REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `ring_unit R' ((j':B->D) ((Yg:B^2^2)$1$2))` ASSUME_TAC
      THENL
       [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]] THEN
      DISCH_THEN(fun th -> UNDISCH_TAC
        `ring_unit R' ((j':B->D) ((Yg:B^2^2)$1$2))` THEN
        REWRITE_TAC[th; RING_UNIT_0]) THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~((ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2)))$1$2 =
        ring_0 K')`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h':D->C`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`;
                     `1:num`; `2:num`] RING_MATRIX_MAP_COMPONENT) THEN
      REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`;
                     `(ring_matrix_map (j':B->D) (Yg:B^2^2))$1$2`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul K' (dl:C^2^2)
        (ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))) =
      ring_matrix_mul K' (ring_matrix_map h' (ring_matrix_map j' Yg)) dl`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`K':C ring`; `s:C->C`; `n:num`; `dl:C^2^2`;
        `(h':D->C) ((j':B->D) ug)`; `ring_pow K' ((h':D->C) ((j':B->D) p)) d`;
        `ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))`]
        SIGMA_NORM_POW_PENCIL_COMMUTE) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "sjh" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "nf" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`K':C ring`;
      `ring_matrix_map (h':D->C) (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
      `dl:C^2^2`] RING_MAT2_COMMUTANT_OFFDIAG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "de"))))) THEN
    SUBGOAL_THEN
     `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))
        IN ring_carrier R' /\
      ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))
        IN ring_carrier R'`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[RING_MATRIX_DET; ring_matrix_trace; RING_SUM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (Yg:B^2^2)) =
      ring_matrix_map j' Yg`
    (LABEL_TAC "sy") THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "sr" ACCEPT_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(R',R') (s':D->D)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[GSYM ring_automorphism];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s':D->D)
        (ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))) =
      ring_matrix_trace R' (ring_matrix_map j' Yg) /\
      s' (ring_matrix_det R' (ring_matrix_map j' Yg)) =
      ring_matrix_det R' (ring_matrix_map j' Yg) /\
      s' (j' p) = j' p /\ ring_prime R' (j' p)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`R':D ring`; `R':D ring`; `s':D->D`;
                       `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
          RING_MATRIX_TRACE_MAP) THEN
        USE_THEN "sy" (fun th -> ASM_REWRITE_TAC[th]) THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        MP_TAC(ISPECL [`R':D ring`; `R':D ring`; `s':D->D`;
                       `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
          RING_MATRIX_DET_MAP) THEN
        USE_THEN "sy" (fun th -> ASM_REWRITE_TAC[th]) THEN
        DISCH_THEN(ACCEPT_TAC o SYM);
        USE_THEN "sr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_EQ_PRIME)
          THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:D. x IN ring_carrier R' /\ ~ring_divides R' ((j':B->D) p) x
            ==> ring_unit R' x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "hu" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
                   RING_COSET_EQ_IDEAL] THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "hs" (X_CHOOSE_THEN `s0:D` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`; `s':D->D`;
       `ring_matrix_trace R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
       `ring_matrix_det R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`;
       `s0:D`] LFS_EVEN_ROOT_PAIR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:D` (X_CHOOSE_THEN `c:D` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_matrix_map (j':B->D) (gm:B^2^2) IN
      group_carrier(general_linear_group R')`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `group_homomorphism (general_linear_group R:(B^2^2)group,
                            general_linear_group R')
                           (ring_matrix_map (j':B->D))`
      MP_TAC THENL
       [MATCH_MP_TAC GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_add K' (ring_matrix_scalar K' a)
       (ring_matrix_mul K' (ring_matrix_scalar K' b)
         (ring_matrix_map (h':D->C)
           (ring_matrix_map (j':B->D) (Yg:B^2^2)))) IN
      group_carrier(general_linear_group K') /\
      ring_matrix_det K'
       (ring_matrix_add K' (ring_matrix_scalar K' a)
         (ring_matrix_mul K' (ring_matrix_scalar K' b)
           (ring_matrix_map h' (ring_matrix_map j' Yg)))) = h' (w:D) /\
      sigma_norm_pow (general_linear_group K') (ring_matrix_map (s:C->C)) n
       (ring_matrix_add K' (ring_matrix_scalar K' a)
         (ring_matrix_mul K' (ring_matrix_scalar K' b)
           (ring_matrix_map h' (ring_matrix_map j' Yg)))) =
      ring_matrix_map h' (ring_matrix_map j' (gm:B^2^2)) /\
      ring_pow R' (j' p) d IN ring_carrier R'`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "de" (SUBST1_TAC o SYM) THEN USE_THEN "dg" ACCEPT_TAC;
        USE_THEN "de" (SUBST1_TAC o SYM) THEN USE_THEN "hw" ACCEPT_TAC;
        USE_THEN "de" (SUBST1_TAC o SYM) THEN USE_THEN "nm" SUBST1_TAC THEN
        USE_THEN "jh" ACCEPT_TAC;
        ASM_SIMP_TAC[RING_POW]];
      ALL_TAC] THEN
    USE_THEN "de" SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `n:num`;
      `ring_matrix_map (j':B->D) (Yg:B^2^2)`; `(j':B->D) p`; `s1:D`; `c:D`;
      `w:D`; `a:C`; `b:C`; `(j':B->D) ug`; `ring_pow R' ((j':B->D) p) d`;
      `ring_matrix_map (j':B->D) (gm:B^2^2)`] LFS_EVEN_PENCIL_DESCENT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The depth-zero count.                                                     *)
(* ------------------------------------------------------------------------- *)

let TWISTED_UNIT_ORBITAL_COUNT_DEPTH_ZERO =
  let LFS_TWISTED_BALL_ZERO =
    let LFS_DEPTH0_NBR_GAL =
      let LFS_DEPTH0_ROOT_FIXED =
        let LFS_DEPTH0_IDENT = RING_RULE
         `!(r:A ring) t u d11 d12 d21 d22 z11 z12 z21 z22.
            t IN ring_carrier r /\ u IN ring_carrier r /\
            d11 IN ring_carrier r /\ d12 IN ring_carrier r /\
            d21 IN ring_carrier r /\ d22 IN ring_carrier r /\
            z11 IN ring_carrier r /\ z12 IN ring_carrier r /\
            z21 IN ring_carrier r /\ z22 IN ring_carrier r /\
            ring_add r (ring_mul r z21 d11) (ring_mul r z22 d21) =
            ring_add r (ring_mul r d21 z11) (ring_mul r d22 z21) /\
            ring_add r (ring_mul r z21 d12) (ring_mul r z22 d22) =
            ring_add r (ring_mul r d21 z12) (ring_mul r d22 z22)
            ==> ring_mul r (ring_mul r (ring_add r (ring_mul r d21 u) d22) z21)
                           (ring_sub r u t) =
                ring_sub r
                 (ring_mul r z21
                   (ring_sub r (ring_add r (ring_mul r d11 u) d12)
                      (ring_mul r t (ring_add r (ring_mul r d21 u) d22))))
                 (ring_mul r d21
                   (ring_sub r (ring_add r (ring_mul r z11 u) z12)
                      (ring_mul r u (ring_add r (ring_mul r z21 u) z22))))` in
        let LFS_DEPTH0_DET_IDENT = RING_RULE
         `!(r:A ring) t u d11 d12 d21 d22.
            t IN ring_carrier r /\ u IN ring_carrier r /\
            d11 IN ring_carrier r /\ d12 IN ring_carrier r /\
            d21 IN ring_carrier r /\ d22 IN ring_carrier r
            ==> ring_sub r (ring_mul r d11 d22) (ring_mul r d12 d21) =
                ring_sub r
                 (ring_mul r (ring_add r (ring_mul r d21 u) d22)
                    (ring_sub r d11 (ring_mul r d21 t)))
                 (ring_mul r d21
                   (ring_sub r (ring_add r (ring_mul r d11 u) d12)
                      (ring_mul r t (ring_add r (ring_mul r d21 u) d22))))` in
        prove
         (`!(r:A ring) q sg t d11 d12 d21 d22 z11 z12 z21 z22.
            ring_prime r q /\ ring_homomorphism(r,r) sg /\ sg q = q /\
            t IN ring_carrier r /\
            d11 IN ring_carrier r /\ d12 IN ring_carrier r /\
            d21 IN ring_carrier r /\ d22 IN ring_carrier r /\
            z11 IN ring_carrier r /\ z12 IN ring_carrier r /\
            z21 IN ring_carrier r /\ z22 IN ring_carrier r /\
            sg z11 = z11 /\ sg z12 = z12 /\ sg z21 = z21 /\ sg z22 = z22 /\
            ring_unit r (ring_sub r (ring_mul r d11 d22) (ring_mul r d12 d21))
              /\
            ring_add r (ring_mul r z21 d11) (ring_mul r z22 d21) =
            ring_add r (ring_mul r d21 z11) (ring_mul r d22 z21) /\
            ring_add r (ring_mul r z21 d12) (ring_mul r z22 d22) =
            ring_add r (ring_mul r d21 z12) (ring_mul r d22 z22) /\
            ~ring_divides r q z21 /\
            ring_divides r q
             (ring_sub r (ring_add r (ring_mul r d11 (sg t)) d12)
                (ring_mul r t (ring_add r (ring_mul r d21 (sg t)) d22))) /\
            ring_divides r q
             (ring_sub r (ring_add r (ring_mul r z11 t) z12)
                (ring_mul r t (ring_add r (ring_mul r z21 t) z22)))
            ==> ring_divides r q (ring_sub r (sg t) t)`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `(sg:A->A) t IN ring_carrier r` ASSUME_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_mul (r:A ring) z11 t IN ring_carrier r /\
            ring_mul r z21 t IN ring_carrier r /\
            ring_add r (ring_mul r z11 t) z12 IN ring_carrier r /\
            ring_add r (ring_mul r z21 t) z22 IN ring_carrier r /\
            ring_mul r t (ring_add r (ring_mul r z21 t) z22) IN ring_carrier r
              /\
            ring_add r (ring_mul r d21 ((sg:A->A) t)) d22 IN ring_carrier r /\
            ring_sub r ((sg:A->A) t) t IN ring_carrier r`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB];
                                  ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_divides (r:A ring) q
             (ring_sub r (ring_add r (ring_mul r z11 ((sg:A->A) t)) z12)
                (ring_mul r (sg t) (ring_add r (ring_mul r z21 (sg t)) z22)))`
          ASSUME_TAC THENL
           [SUBGOAL_THEN
             `(sg:A->A) (ring_sub (r:A ring) (ring_add r (ring_mul r z11 t) z12)
                (ring_mul r t (ring_add r (ring_mul r z21 t) z22))) =
              ring_sub r (ring_add r (ring_mul r z11 (sg t)) z12)
                (ring_mul r (sg t) (ring_add r (ring_mul r z21 (sg t)) z22))`
            (SUBST1_TAC o SYM) THENL
             [FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
               th;
                MATCH_MP RING_HOMOMORPHISM_SUB th; MATCH_MP
                  RING_HOMOMORPHISM_MUL th]);
              ALL_TAC] THEN
            FIRST_ASSUM(MP_TAC o MATCH_MP RING_DIVIDES_HOMOMORPHIC_IMAGE o
              CONJ (ASSUME `ring_homomorphism(r:A ring,r) sg`)) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_divides (r:A ring) q
             (ring_mul r (ring_mul r (ring_add r (ring_mul r d21 ((sg:A->A) t))
               d22)
                            z21) (ring_sub r (sg t) t))`
          MP_TAC THENL
           [MP_TAC(ISPECL [`r:A ring`; `t:A`; `(sg:A->A) t`; `d11:A`; `d12:A`;
              `d21:A`; `d22:A`; `z11:A`; `z12:A`; `z21:A`; `z22:A`]
              LFS_DEPTH0_IDENT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
            MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THEN
            MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          ASM_SIMP_TAC[RING_PRIME_DIVIDES_MUL; RING_MUL] THEN
          DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ACCEPT_TAC) THEN
          SUBGOAL_THEN `ring_unit (r:A ring) q` ASSUME_TAC THENL
           [MP_TAC(ISPECL [`r:A ring`;
              `ring_sub (r:A ring) (ring_mul r d11 d22) (ring_mul r d12 d21)`;
              `q:A`] RING_DIVIDES_UNIT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            MP_TAC(ISPECL [`r:A ring`; `t:A`; `(sg:A->A) t`; `d11:A`; `d12:A`;
              `d21:A`; `d22:A`] LFS_DEPTH0_DET_IDENT) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
            MATCH_MP_TAC RING_DIVIDES_SUB THEN CONJ_TAC THENL
             [MATCH_MP_TAC RING_DIVIDES_RMUL THEN ASM_SIMP_TAC[RING_SUB;
               RING_MUL];
              MATCH_MP_TAC RING_DIVIDES_LMUL THEN ASM_REWRITE_TAC[]];
            ASM_SMT_TAC[ring_prime]]) in
      let LFS_DEPTH0_TWIST_FORM =
        let LFS_DEPTH0_DETG_IDENT = RING_RULE
         `!(r:A ring) w d11 d12 d21 d22.
            w IN ring_carrier r /\ d11 IN ring_carrier r /\ d12 IN ring_carrier
              r /\
            d21 IN ring_carrier r /\ d22 IN ring_carrier r
            ==> ring_sub r (ring_mul r d11 (ring_add r (ring_mul r d21 w) d22))
                  (ring_mul r (ring_add r (ring_mul r d11 w) d12) d21) =
                ring_sub r (ring_mul r d11 d22) (ring_mul r d12 d21)` in
        let LFS_DEPTH0_FORMG_IDENT = RING_RULE
         `!(r:A ring) t u d11 d12 d21 d22.
            t IN ring_carrier r /\ u IN ring_carrier r /\
            d11 IN ring_carrier r /\ d12 IN ring_carrier r /\
            d21 IN ring_carrier r /\ d22 IN ring_carrier r
            ==> ring_sub r
                 (ring_add r (ring_mul r d11 t)
                    (ring_add r (ring_mul r d11 (ring_sub r u t)) d12))
                 (ring_mul r t
                    (ring_add r (ring_mul r d21 t)
                       (ring_add r (ring_mul r d21 (ring_sub r u t)) d22))) =
                ring_sub r (ring_add r (ring_mul r d11 u) d12)
                  (ring_mul r t (ring_add r (ring_mul r d21 u) d22))` in
        let LFS_DEPTH0_SHEAR_MUL = prove
         (`!(r:A ring) t u q d11 d12 d21 d22.
            t IN ring_carrier r /\ u IN ring_carrier r /\ q IN ring_carrier r /\
            d11 IN ring_carrier r /\ d12 IN ring_carrier r /\
            d21 IN ring_carrier r /\ d22 IN ring_carrier r
            ==> ring_matrix_mul r (ring_mat2 d11 d12 d21 d22)
                  (ring_mat2 u q (ring_1 r) (ring_0 r)) =
                ring_matrix_mul r
                  (ring_mat2 d11 (ring_add r (ring_mul r d11 (ring_sub r u t))
                    d12)
                     d21 (ring_add r (ring_mul r d21 (ring_sub r u t)) d22))
                  (ring_mat2 t q (ring_1 r) (ring_0 r))`,
          REPEAT STRIP_TAC THEN
          SUBGOAL_THEN `ring_sub (r:A ring) u t IN ring_carrier r` ASSUME_TAC
            THENL
           [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_add (r:A ring) (ring_mul r d11 (ring_sub r u t)) d12 IN
             ring_carrier
               r /\ ring_add r (ring_mul r d21 (ring_sub r u t)) d22 IN
                 ring_carrier r`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_MUL]; ALL_TAC]
            THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_1; RING_0] THEN
          MATCH_MP_TAC(MESON[]
           `(a:A) = a' /\ b = b' /\ c = c' /\ d = d'
            ==> ring_mat2 a b c d = ring_mat2 a' b' c' d'`) THEN
          REPEAT CONJ_TAC THEN RING_TAC) in
        prove
         (`!(R:B ring) (K:A ring) (h:B->A) (s:A->A) (s':B->B) (q:B) (t:B)
            (d11:B) (d12:B) (d21:B) (d22:B).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R q /\
            lattice_integral_aut ((R,K),h) (s,s') /\ s' q = q /\
            t IN ring_carrier R /\
            ring_mat2 (d11:B) d12 d21 d22 IN group_carrier(general_linear_group
              R) /\
            lattice_vertex_twisted_action K (ring_matrix_map (h:B->A) (ring_mat2
                (d11:B) d12 d21 d22)) s
              (lattice_vertex_action K (ring_matrix_map (h:B->A) (ring_mat2
                (t:B) q
                  (ring_1 R) (ring_0 R))) (standard_lattice_vertex (R,K)
                    (h:B->A))) =
            lattice_vertex_action K (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q
                (ring_1 R) (ring_0 R))) (standard_lattice_vertex (R,K) (h:B->A))
            ==> ring_divides R q
                 (ring_sub R (ring_add R (ring_mul R d11 (s' t)) d12)
                    (ring_mul R t (ring_add R (ring_mul R d21 (s' t)) d22)))`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN
           `ring_homomorphism(R,K) (h:B->A) /\ ring_monomorphism(R,K) h /\
            field (K:A ring)`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[field_of_fractions;
             RING_MONOMORPHISM_IMP_HOMOMORPHISM];
            ALL_TAC] THEN
          FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
            [lattice_integral_aut])
              THEN
          SUBGOAL_THEN
           `ring_homomorphism(K:A ring,K) s /\ ring_homomorphism(R:B ring,R) s'`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
            ALL_TAC] THEN
          SUBGOAL_THEN `(q:B) IN ring_carrier R /\ ~(q = ring_0 R)`
          STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
          SUBGOAL_THEN
           `(d11:B) IN ring_carrier R /\ (d12:B) IN ring_carrier R /\
            (d21:B) IN ring_carrier R /\ (d22:B) IN ring_carrier R /\
            ring_unit R (ring_sub R (ring_mul R d11 d22) (ring_mul R (d12:B)
              d21))`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
          SUBGOAL_THEN `(s':B->B) t IN ring_carrier R` ASSUME_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_sub R ((s':B->B) t) t IN ring_carrier R /\ ring_add R (ring_mul
             R
               d11 (ring_sub R ((s':B->B) t) t)) d12 IN ring_carrier R /\
                 ring_add R
               (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22 IN ring_carrier
                 R`
          STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix R (ring_mat2 (d11:B) d12 d21 d22) /\ ring_matrix R
             (ring_mat2
               d11 (ring_add R (ring_mul R d11 (ring_sub R ((s':B->B) t) t))
                 d12) d21
               (ring_add R (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22))
                 /\
               ring_matrix R (ring_mat2 (t:B) q (ring_1 R) (ring_0 R)) /\
                 ring_matrix
               R (ring_mat2 ((s':B->B) t) q (ring_1 R) (ring_0 R))`
          STRIP_ASSUME_TAC THENL
           [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_1; RING_0]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_map (h:B->A) (ring_mat2 (d11:B) d12 d21 d22) IN
               group_carrier(general_linear_group K) /\
            ring_matrix_map (h:B->A) (ring_mat2 d11 (ring_add R (ring_mul R d11
                (ring_sub R ((s':B->B) t) t)) d12) d21 (ring_add R (ring_mul R
                  d21
                (ring_sub R ((s':B->B) t) t)) d22)) IN
                group_carrier(general_linear_group K) /\
            ring_matrix_det K (ring_matrix_map (h:B->A) (ring_mat2 d11 (ring_add
              R
                (ring_mul R d11 (ring_sub R ((s':B->B) t) t)) d12) d21 (ring_add
                  R
                (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22))) =
                  h(ring_sub R
                (ring_mul R d11 d22) (ring_mul R d12 d21))`
          STRIP_ASSUME_TAC THENL
           [SUBGOAL_THEN
             `ring_matrix_det R (ring_mat2 d11 (ring_add R (ring_mul R d11
               (ring_sub
                 R ((s':B->B) t) t)) d12) d21 (ring_add R (ring_mul R d21
                   (ring_sub R
                 ((s':B->B) t) t)) d22)) = ring_sub R (ring_mul R d11 d22)
                   (ring_mul
                 R d12 d21)`
            ASSUME_TAC THENL
             [ASM_SIMP_TAC[RING_MATRIX_DET_MAT2] THEN
              MATCH_MP_TAC LFS_DEPTH0_DETG_IDENT THEN ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            REPEAT CONJ_TAC THENL
             [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R:B ring`
               THEN
              ASM_SIMP_TAC[RING_MATRIX_DET_MAT2];
              MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R:B ring`
                THEN
              ASM_REWRITE_TAC[];
              MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_mat2 d11
                  (ring_add R (ring_mul R d11 (ring_sub R ((s':B->B) t) t)) d12)
                    d21
                  (ring_add R (ring_mul R d21 (ring_sub R ((s':B->B) t) t))
                    d22)`]
                RING_MATRIX_DET_MAP) THEN
              ASM_REWRITE_TAC[]];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!x. x IN ring_carrier R ==> ring_matrix_map (h:B->A) (ring_mat2 x q
               (ring_1 R) (ring_0 R)) IN group_carrier(general_linear_group K)`
          (LABEL_TAC "mgl") THENL
           [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
            SUBGOAL_THEN
             `(h:B->A) x IN ring_carrier K /\ h q IN ring_carrier K /\
              ~(h q = ring_0 K)`
            STRIP_ASSUME_TAC THENL
             [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
               RING_MONOMORPHISM_EQ_0];
              ALL_TAC] THEN
            REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
              `ring_homomorphism(R:B
                ring,K:A ring) h`);
                         MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                           `ring_homomorphism(R:B
                             ring,K:A ring) h`)] THEN
            ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0;
              RING_1;
                         RING_MUL_RZERO; RING_MUL_RID; RING_SUB_LZERO;
                         RING_NEG_EQ_0; RING_NEG; RING_MUL; RING_SUB];
            ALL_TAC] THEN
          SUBGOAL_THEN `standard_lattice_vertex (R,K) (h:B->A) IN
            lattice_vertices
              (R,K) h` ASSUME_TAC THENL
           [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC]
             THEN
          SUBGOAL_THEN
           `lattice_vertex_gal_action (s:A->A) (lattice_vertex_action K
               (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
                 R)))
               (standard_lattice_vertex (R,K) (h:B->A))) = lattice_vertex_action
                 K
               (ring_matrix_map (h:B->A) (ring_mat2 ((s':B->B) t) q (ring_1 R)
               (ring_0 R))) (standard_lattice_vertex (R,K) (h:B->A))`
          (LABEL_TAC "gy") THENL
           [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`;
              `ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
                R))`;
                  `standard_lattice_vertex (R,K) (h:B->A)`]
                  LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MATRIX_MAP];
              DISCH_THEN SUBST1_TAC] THEN
            MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`;
              `s':B->B`]
              LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
            AP_THM_TAC THEN AP_TERM_TAC THEN
            REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
            ASM_SIMP_TAC[RING_1; RING_0; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
                `ring_homomorphism(R:B ring,R) (s':B->B)`);
                         MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                           `ring_homomorphism(R:B
                             ring,R) (s':B->B)`)];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `lattice_vertex_action K (ring_matrix_map (h:B->A) (ring_mat2 d11
               (ring_add R (ring_mul R d11 (ring_sub R ((s':B->B) t) t)) d12)
                 d21
               (ring_add R (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22)))
               (lattice_vertex_action K (ring_matrix_map (h:B->A) (ring_mat2
                 (t:B) q
               (ring_1 R) (ring_0 R))) (standard_lattice_vertex (R,K) (h:B->A)))
                 =
               lattice_vertex_action K (ring_matrix_map (h:B->A) (ring_mat2
                 (t:B) q
               (ring_1 R) (ring_0 R))) (standard_lattice_vertex (R,K) (h:B->A))`
          ASSUME_TAC THENL
           [UNDISCH_TAC
             `lattice_vertex_twisted_action K (ring_matrix_map (h:B->A)
               (ring_mat2
                 (d11:B) d12 d21 d22)) s (lattice_vertex_action K
                   (ring_matrix_map
                 (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0 R)))
                 (standard_lattice_vertex (R,K) (h:B->A))) =
                   lattice_vertex_action K
                 (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
                   R)))
                 (standard_lattice_vertex (R,K) (h:B->A))` THEN
            REWRITE_TAC[lattice_vertex_twisted_action] THEN
            USE_THEN "gy" SUBST1_TAC THEN
            DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
            MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_matrix_map
                (h:B->A) (ring_mat2 d11 (ring_add R (ring_mul R d11 (ring_sub R
                ((s':B->B) t) t)) d12) d21 (ring_add R (ring_mul R d21 (ring_sub
                  R
                ((s':B->B) t) t)) d22))`;
              `ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
                R))`;
                  `standard_lattice_vertex (R,K) (h:B->A)`]
                  LATTICE_VERTEX_ACTION_MUL) THEN
            ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
            MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_matrix_map
                (h:B->A) (ring_mat2 (d11:B) d12 d21 d22)`;
              `ring_matrix_map (h:B->A) (ring_mat2 ((s':B->B) t) q (ring_1 R)
                (ring_0
                  R))`; `standard_lattice_vertex (R,K) (h:B->A)`]
                  LATTICE_VERTEX_ACTION_MUL) THEN
            ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
            AP_THM_TAC THEN AP_TERM_TAC THEN
            MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_mat2 d11
              (ring_add
                R (ring_mul R d11 (ring_sub R ((s':B->B) t) t)) d12) d21
                  (ring_add R
                (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22)`; `ring_mat2
                  (t:B)
                q (ring_1 R) (ring_0 R)`]
              RING_MATRIX_MAP_MUL) THEN
            MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_mat2 (d11:B)
              d12
                d21 d22`; `ring_mat2 ((s':B->B) t) q (ring_1 R) (ring_0 R)`]
              RING_MATRIX_MAP_MUL) THEN
            ASM_REWRITE_TAC[] THEN
            DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
            AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC LFS_DEPTH0_SHEAR_MUL THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `full_lattice (R,K) h (IMAGE (ring_matrix_vector_mul K
             (ring_matrix_map
               (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0 R))))
                 (standard_lattice
               (R:B ring,K:A ring) (h:B->A)))`
          ASSUME_TAC THENL
           [MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
            ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `lattice_vertex (R,K) h (IMAGE (ring_matrix_vector_mul K
             (ring_matrix_map
               (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0 R))))
                 (standard_lattice
               (R:B ring,K:A ring) (h:B->A))) = lattice_vertex_action K
               (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
                 R)))
               (standard_lattice_vertex (R,K) (h:B->A))`
          ASSUME_TAC THENL
           [REWRITE_TAC[standard_lattice_vertex] THEN CONV_TAC SYM_CONV THEN
            MATCH_MP_TAC LATTICE_VERTEX_ACTION_VERTEX THEN
            ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A) (ring_mat2
             d11
               (ring_add R (ring_mul R d11 (ring_sub R ((s':B->B) t) t)) d12)
                 d21
               (ring_add R (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22))))
               (IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A)
                 (ring_mat2
               (t:B) q (ring_1 R) (ring_0 R)))) (standard_lattice (R:B ring,K:A
                 ring)
               (h:B->A))) SUBSET IMAGE (ring_matrix_vector_mul K
                 (ring_matrix_map
               (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0 R))))
                 (standard_lattice
               (R:B ring,K:A ring) (h:B->A))`
          MP_TAC THENL
           [MATCH_MP_TAC LATTICE_VERTEX_FIXED_UNIT_DET_STABLE THEN
            MAP_EVERY EXISTS_TAC
             [`R:B ring`; `h:B->A`; `q:B`;
              `ring_sub R (ring_mul R d11 d22) (ring_mul R (d12:B) d21)`] THEN
            ASM_REWRITE_TAC[fixed_vertex_set; IN_ELIM_THM] THEN
            MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
              `IMAGE (ring_matrix_vector_mul K (ring_matrix_map (h:B->A)
                (ring_mat2
                  (t:B) q (ring_1 R) (ring_0 R)))) (standard_lattice (R:B
                    ring,K:A
                  ring) (h:B->A))`]
              LATTICE_VERTEX_IN_LATTICE_VERTICES) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
            `ring_homomorphism(R:B
              ring,K:A ring) h`);
                       MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                         `ring_homomorphism(R:B
                           ring,K:A ring) h`)] THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `q:B`; `d11:B`;
            `ring_add R (ring_mul R d11 (ring_sub R ((s':B->B) t) t)) d12`;
              `d21:B`;
                `ring_add R (ring_mul R d21 (ring_sub R ((s':B->B) t) t)) d22`]
                LATTICE_NEIGHBOUR_STABLE_DIVIDES) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[]
            THEN
          DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
          MP_TAC(ISPECL [`R:B ring`; `t:B`; `(s':B->B) t`; `d11:B`; `d12:B`;
            `d21:B`; `d22:B`] LFS_DEPTH0_FORMG_IDENT) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]) in
      prove
       (`!(R:B ring) (K:A ring) (h:B->A) (s:A->A) (s':B->B) (q:B)
          (d0:B^2^2) (Z:B^2^2) (Y:A^2->bool).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R q /\
          lattice_integral_aut ((R,K),h) (s,s') /\ s' q = q /\
          d0 IN group_carrier(general_linear_group R) /\ ring_matrix R Z /\
          ring_matrix_mul R d0 Z = ring_matrix_mul R Z d0 /\
          ring_matrix_map s' Z = Z /\ ~ring_divides R q (Z$2$1) /\
          full_lattice (R,K) h Y /\
          {standard_lattice_vertex (R,K) h, lattice_vertex (R,K) h Y} IN
          bruhat_tits_edges (R,K) h /\
          IMAGE (ring_matrix_vector_mul K (ring_matrix_map h Z)) Y SUBSET Y /\
          lattice_vertex_twisted_action K (ring_matrix_map h d0) s
            (lattice_vertex (R,K) h Y) = lattice_vertex (R,K) h Y
          ==> lattice_vertex_gal_action s (lattice_vertex (R,K) h Y) =
              lattice_vertex (R,K) h Y`,
        REPEAT GEN_TAC THEN
        SUBGOAL_THEN `?d11 d12 d21 d22:B. (d0:B^2^2) = ring_mat2 d11 d12 d21
          d22`
        (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THENL
         [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
        SUBGOAL_THEN `?z11 z12 z21 z22:B. (Z:B^2^2) = ring_mat2 z11 z12 z21 z22`
        (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) THENL
         [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
        REWRITE_TAC[RING_MAT2_COMPONENT] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `ring_homomorphism(R,K) (h:B->A) /\ ring_monomorphism(R,K) h /\
          field (K:A ring)`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
          [lattice_integral_aut])
            THEN
        SUBGOAL_THEN
         `ring_homomorphism(K:A ring,K) s /\ ring_homomorphism(R:B ring,R) s'`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        SUBGOAL_THEN `(q:B) IN ring_carrier R /\ ~(q = ring_0 R)`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_prime R (q:B)` ASSUME_TAC THENL
         [ASM_SMT_TAC[DVR; PID_IRREDUCIBLE_EQ_PRIME]; ALL_TAC] THEN
        SUBGOAL_THEN `(h:B->A) q IN ring_carrier K /\ ~(h q = ring_0 K)`
        STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(d11:B) IN ring_carrier R /\ (d12:B) IN ring_carrier R /\
          (d21:B) IN ring_carrier R /\ (d22:B) IN ring_carrier R /\
          ring_unit R (ring_sub R (ring_mul R d11 d22) (ring_mul R (d12:B)
            d21))`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(z11:B) IN ring_carrier R /\ (z12:B) IN ring_carrier R /\
          (z21:B) IN ring_carrier R /\ (z22:B) IN ring_carrier R`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[RING_MATRIX_MAT2]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(s':B->B) z11 = z11 /\ s' z12 = z12 /\ s' z21 = z21 /\ s' z22 = z22`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `ring_matrix_map (s':B->B) (ring_mat2 (z11:B) z12 z21 z22)
           =
             ring_mat2 (z11:B) z12 z21 z22` THEN
          REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_add R (ring_mul R z21 d11) (ring_mul R z22 d21) =
          ring_add R (ring_mul R d21 z11) (ring_mul R (d22:B) z21) /\
          ring_add R (ring_mul R z21 d12) (ring_mul R z22 d22) =
          ring_add R (ring_mul R d21 z12) (ring_mul R (d22:B) z22)`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC
           `ring_matrix_mul R (ring_mat2 (d11:B) d12 d21 d22) (ring_mat2 (z11:B)
               z12 z21 z22) = ring_matrix_mul R (ring_mat2 (z11:B) z12 z21 z22)
               (ring_mat2 (d11:B) d12 d21 d22)` THEN
          ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `standard_lattice_vertex (R,K) (h:B->A) IN lattice_vertices
            (R,K) h` ASSUME_TAC THENL
         [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC]
           THEN
        SUBGOAL_THEN
         `!x:B. x IN ring_carrier R
                ==> ring_matrix_mul K
                      (ring_mat2 ((h:B->A) x) (ring_1 K) (ring_1 K) (ring_0 K))
                      (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) q))
                        =
                    ring_matrix_map (h:B->A) (ring_mat2 x q (ring_1 R) (ring_0
                      R))`
        (LABEL_TAC "mn") THENL
         [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(h:B->A) x IN ring_carrier K` ASSUME_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
            `ring_homomorphism(R:B
              ring,K:A ring) h`);
                       MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                         `ring_homomorphism(R:B
                           ring,K:A ring) h`);
                       RING_MATRIX_MUL_MAT2; RING_1; RING_0; RING_MUL_LID;
                       RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
                       RING_ADD_LZERO; RING_ADD_RZERO];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `q:B`; `ring_mat2
          (ring_1
            K) (ring_0 K) (ring_0 K) ((h:B->A) q)`;
          `\x:B. ring_mat2 ((h:B->A) x) (ring_1 K) (ring_1 K) (ring_0 K)`]
          BRUHAT_TITS_ADJACENT_STANDARD_VERTEX) THEN
        BETA_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
          (CONJUNCTS_THEN2 (MP_TAC o SPEC `lattice_vertex (R,K) (h:B->A) Y`)
            (CONJUNCTS_THEN2 (LABEL_TAC "c4") (K ALL_TAC))))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
          (X_CHOOSE_THEN `t:B` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "yv"))))
            THENL
         [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`; `ring_mat2
             (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) q)`;
            `standard_lattice_vertex (R,K) (h:B->A)`]
                LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_1; RING_0];
            DISCH_THEN SUBST1_TAC] THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`; `s':B->B`]
            LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
            `ring_homomorphism(K:A
              ring,K) (s:A->A)`);
                       MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                         `ring_homomorphism(K:A
                           ring,K) (s:A->A)`)];
          ALL_TAC] THEN
        SUBGOAL_THEN `(s':B->B) t IN ring_carrier R /\ (h:B->A) t IN
          ring_carrier
            K` STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_matrix R (ring_mat2 (t:B) q (ring_1 R) (ring_0 R)) /\
            ring_matrix R (ring_mat2 ((s':B->B) t) q (ring_1 R) (ring_0 R))`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_1; RING_0]; ALL_TAC] THEN
        SUBGOAL_THEN `lattice_vertex (R,K) (h:B->A) Y = lattice_vertex_action K
            (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0 R)))
            (standard_lattice_vertex (R,K) (h:B->A))`
        (LABEL_TAC "yw") THENL
         [REMOVE_THEN "yv" SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          USE_THEN "mn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        REMOVE_THEN "yv" (K ALL_TAC) THEN
        SUBGOAL_THEN `ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R)
            (ring_0 R)) IN group_carrier(general_linear_group K)`
        ASSUME_TAC THENL
         [REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
            `ring_homomorphism(R:B
              ring,K:A ring) h`);
                       MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                         `ring_homomorphism(R:B
                           ring,K:A ring) h`)] THEN
          ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; FIELD_UNIT; RING_0; RING_1;
                       RING_MUL_RZERO; RING_MUL_RID; RING_SUB_LZERO;
                       RING_NEG_EQ_0; RING_NEG; RING_MUL; RING_SUB];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `lattice_vertex_gal_action (s:A->A) (lattice_vertex_action K
             (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
               R)))
             (standard_lattice_vertex (R,K) (h:B->A))) = lattice_vertex_action K
             (ring_matrix_map (h:B->A) (ring_mat2 ((s':B->B) t) q (ring_1 R)
             (ring_0 R))) (standard_lattice_vertex (R,K) (h:B->A))`
        (LABEL_TAC "gy") THENL
         [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`;
            `ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
              R))`;
                `standard_lattice_vertex (R,K) (h:B->A)`]
                LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MATRIX_MAP];
            DISCH_THEN SUBST1_TAC] THEN
          MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`; `s':B->B`]
            LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
          ASM_SIMP_TAC[RING_1; RING_0; MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
              `ring_homomorphism(R:B ring,R) (s':B->B)`);
                       MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
                         `ring_homomorphism(R:B
                           ring,R) (s':B->B)`)];
          ALL_TAC] THEN
        USE_THEN "yw" SUBST1_TAC THEN USE_THEN "gy" SUBST1_TAC THEN
        USE_THEN "mn" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(s':B->B)
          t
            IN ring_carrier R`));
          GSYM(MATCH_MP th (ASSUME `(t:B) IN ring_carrier R`))]) THEN
        USE_THEN "c4" (fun th -> REWRITE_TAC[MATCH_MP th
          (CONJ (ASSUME `(s':B->B) t IN ring_carrier R`) (ASSUME `(t:B) IN
              ring_carrier R`))]) THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `s:A->A`; `s':B->B`;
          `q:B`; `t:B`; `d11:B`; `d12:B`; `d21:B`; `d22:B`]
          LFS_DEPTH0_TWIST_FORM) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN USE_THEN "yw" (SUBST1_TAC o SYM) THEN
          FIRST_ASSUM ACCEPT_TAC;
          DISCH_TAC] THEN
        SUBGOAL_THEN `full_lattice (R,K) h (IMAGE (ring_matrix_vector_mul K
            (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
              R))))
            (standard_lattice (R:B ring,K:A ring) (h:B->A)))` ASSUME_TAC THENL
         [MATCH_MP_TAC FULL_LATTICE_IMAGE THEN
          ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
          ALL_TAC] THEN
        SUBGOAL_THEN `lattice_vertex (R,K) h (IMAGE (ring_matrix_vector_mul K
            (ring_matrix_map (h:B->A) (ring_mat2 (t:B) q (ring_1 R) (ring_0
              R))))
            (standard_lattice (R:B ring,K:A ring) (h:B->A))) = lattice_vertex
              (R,K)
            (h:B->A) Y` ASSUME_TAC THENL
         [USE_THEN "yw" SUBST1_TAC THEN
          REWRITE_TAC[standard_lattice_vertex] THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC LATTICE_VERTEX_ACTION_VERTEX THEN
          ASM_SIMP_TAC[FULL_LATTICE_STANDARD_LATTICE];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_matrix_map
          (h:B->A)
            (ring_mat2 (z11:B) z12 z21 z22)`;
          `Y:A^2->bool`; `IMAGE (ring_matrix_vector_mul K (ring_matrix_map
            (h:B->A)
              (ring_mat2 (t:B) q (ring_1 R) (ring_0 R)))) (standard_lattice (R:B
              ring,K:A ring) (h:B->A))`] LATTICE_VERTEX_EQ_MATRIX_STABLE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
        REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME `ring_homomorphism(R:B
            ring,K:A ring) h`);
                     MATCH_MP RING_HOMOMORPHISM_0 (ASSUME `ring_homomorphism(R:B
                         ring,K:A ring) h`)] THEN
        DISCH_TAC THEN
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `q:B`; `z11:B`;
          `z12:B`;
          `z21:B`; `z22:B`] LATTICE_NEIGHBOUR_STABLE_DIVIDES) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `t:B` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN
        MATCH_MP_TAC LFS_DEPTH0_ROOT_FIXED THEN
        MAP_EVERY EXISTS_TAC [`d11:B`; `d12:B`; `d21:B`; `d22:B`; `z11:B`;
          `z12:B`; `z21:B`; `z22:B`] THEN
        ASM_REWRITE_TAC[]) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
        (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num)
        (d0:D^2^2) (nu:D) (Z:D^2^2).
            field_of_fractions (R,K) h /\
            DVR R' /\ field_of_fractions (R',K') h' /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            lattice_integral_aut ((R',K'),h') (s,s') /\
            (!x. x IN ring_carrier K ==> s(j x) = j x) /\
            p IN ring_carrier R /\ ring_irreducible R' (j' p) /\
            s' (j' p) = j' p /\
            (!t. t IN ring_carrier R' /\
                 ring_divides R' (j' p) (ring_sub R' (s' t) t)
                 ==> ?t0. t0 IN ring_carrier R /\
                          ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
            (!y. y IN ring_carrier K' ==> ITER n s y = y) /\
            d0 IN group_carrier(general_linear_group R') /\
            nu IN ring_carrier R' /\ ring_matrix R' Z /\
            ring_matrix_add R' (ring_matrix_scalar R' nu)
              (ring_matrix_mul R'
                (ring_matrix_scalar R' (ring_pow R' (j' p) 0)) Z) IN
            group_carrier(general_linear_group R') /\
            sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n
              (ring_matrix_map h' d0) =
            ring_matrix_map h'
              (ring_matrix_add R' (ring_matrix_scalar R' nu)
                (ring_matrix_mul R'
                  (ring_matrix_scalar R' (ring_pow R' (j' p) 0)) Z)) /\
            ring_matrix_mul R' d0 Z = ring_matrix_mul R' Z d0 /\
            ring_matrix_map s' Z = Z /\
            ~ring_divides R' (j' p) (Z$2$1) /\
            (!t. t IN ring_carrier R
                 ==> ~ring_divides R' (j' p)
                       (ring_sub R'
                         (ring_add R' (ring_mul R' (Z$1$1) (j' t)) (Z$1$2))
                         (ring_mul R' (j' t)
                           (ring_add R' (ring_mul R' (Z$2$1) (j' t))
                             (Z$2$2)))))
            ==> !v. v IN twisted_fixed_vertex_set (R',K') h'
                           (ring_matrix_map h' d0) s
                    ==> v = standard_lattice_vertex (R',K') h'`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(R':D ring,K':C ring) h'` ASSUME_TAC THENL
       [ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_aut])
          THEN
      SUBGOAL_THEN `ring_homomorphism(K':C ring,K') s` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `(j':B->D) p IN ring_carrier R'` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix R' (d0:D^2^2) /\ ring_unit R' (ring_matrix_det R' d0)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `(d0:D^2^2) IN group_carrier(general_linear_group(R':D ring))` THEN
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_map (h':D->C) (d0:D^2^2) IN
          group_carrier(general_linear_group (K':C ring))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R':D ring` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix K' (ring_matrix_map (h':D->C) (d0:D^2^2))`
          ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_MATRIX_MAP]; ALL_TAC] THEN
      SUBGOAL_THEN `lattice_vertex_action K' (ring_matrix_map (h':D->C)
          (d0:D^2^2)) (standard_lattice_vertex (R':D ring,K':C ring) (h':D->C))
            =
          standard_lattice_vertex (R':D ring,K':C ring) (h':D->C)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
        EXISTS_TAC `ring_matrix_det R' (d0:D^2^2)` THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_map] THEN
          ASM_SIMP_TAC[LAMBDA_BETA] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_SMT_TAC[ring_matrix];
          MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `d0:D^2^2`]
            RING_MATRIX_DET_MAP) THEN
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `lattice_vertex_twisted_action K' (ring_matrix_map (h':D->C) (d0:D^2^2))
           (s:C->C) (standard_lattice_vertex (R':D ring,K':C ring) (h':D->C)) =
           standard_lattice_vertex (R':D ring,K':C ring) (h':D->C)`
      ASSUME_TAC THENL
       [REWRITE_TAC[lattice_vertex_twisted_action] THEN
        MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
          `s':D->D`] LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      X_GEN_TAC `v:(C^2->bool)->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `v IN fixed_vertex_set (R',K') (h':D->C) (ring_matrix_map h'
           (ring_matrix_add R' (ring_matrix_scalar R' (nu:D)) (ring_matrix_mul
             R'
           (ring_matrix_scalar R' (ring_pow R' ((j':B->D) p) 0)) (Z:D^2^2))))`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `ring_matrix_map
           (h':D->C) (d0:D^2^2)`; `s:C->C`;
          `n:num`] TWISTED_FIXED_SUBSET_FIXED) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `v IN lattice_vertices (R',K') (h':D->C) /\
        lattice_vertex_twisted_action K' (ring_matrix_map (h':D->C) (d0:D^2^2))
          s
            v = v`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `v IN twisted_fixed_vertex_set (R',K') (h':D->C) (ring_matrix_map
             (h':D->C) (d0:D^2^2)) s` THEN
        REWRITE_TAC[twisted_fixed_vertex_set; IN_ELIM_THM] THEN SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_LATTICE_VERTICES]) THEN
      DISCH_THEN(X_CHOOSE_THEN `M:C^2->bool`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
        `nu:D`; `Z:D^2^2`; `0:num`; `M:C^2->bool`]
          FIXED_VERTEX_SCALAR_ADD_POW_STABLE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      REFUTE_THEN ASSUME_TAC THEN
      SUBGOAL_THEN `0 < graph_distance (bruhat_tits_edges (R':D ring,K':C ring)
          (h':D->C)) (standard_lattice_vertex (R':D ring,K':C ring) (h':D->C))
          (lattice_vertex (R':D ring,K':C ring) (h':D->C) M)` ASSUME_TAC THENL
       [REWRITE_TAC[LT_NZ] THEN
        MP_TAC(ISPECL [`bruhat_tits_edges (R':D ring,K':C ring) (h':D->C)`;
            `standard_lattice_vertex (R':D ring,K':C ring) (h':D->C)`;
            `lattice_vertex (R':D ring,K':C ring) (h':D->C) M`]
            GRAPH_DISTANCE_EQ_0) THEN
        ANTS_TAC THENL
         [MATCH_MP_TAC BRUHAT_TITS_REACHABLE THEN
          ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
                       LATTICE_VERTEX_IN_LATTICE_VERTICES];
          DISCH_THEN SUBST1_TAC] THEN
        ASM_SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
        `Z:D^2^2`; `0:num`; `M:C^2->bool`]
          LATTICE_VERTEX_STABLE_FIRST_STEP_EXISTS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Y:C^2->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`lattice_vertices (R':D ring,K':C ring) h'`; `bruhat_tits_edges (R':D
           ring,K':C ring) (h':D->C)`;
        `lattice_vertex_twisted_action K' (ring_matrix_map (h':D->C) (d0:D^2^2))
            (s:C->C)`;
        `standard_lattice_vertex (R':D ring,K':C ring) (h':D->C)`;
            `lattice_vertex (R':D ring,K':C ring) (h':D->C) Y`; `lattice_vertex
            (R':D ring,K':C ring) (h':D->C) M`; `graph_distance
            (bruhat_tits_edges (R':D ring,K':C ring) (h':D->C))
            (standard_lattice_vertex (R':D ring,K':C ring) (h':D->C))
            (lattice_vertex (R':D ring,K':C ring) (h':D->C) M)`]
       GRAPH_TREE_ISOMETRY_FIXED_FIRST_STEP) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[BRUHAT_TITS_TREE; BRUHAT_TITS_REACHABLE;
          STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES;
          LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
        REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
        TRY(MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
            EXISTS_TAC `s':D->D` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        TRY(MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_DISTANCE THEN
            EXISTS_TAC `s':D->D` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
        ASM_ARITH_TAC;
        DISCH_TAC] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
        `(j':B->D) p`; `d0:D^2^2`; `Z:D^2^2`; `Y:C^2->bool`]
        LFS_DEPTH0_NBR_GAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
        `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
        `Z:D^2^2`; `Y:C^2->bool`] LATTICE_VERTEX_GAL_FIXED_NEIGHBOUR_NOT_STABLE)
          THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
      (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B)
      (e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)) (d:num) (n:num)
      (gm:B^2^2) (ug:B) (Yg:B^2^2) (d0:D^2^2).
          DVR R /\ field_of_fractions (R,K) h /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          ring_irreducible R p /\ ring_irreducible R' (j' p) /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!x. x IN ring_carrier K ==> s(j x) = j x) /\
          (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
               ==> x IN IMAGE h (ring_carrier R)) /\
          (!z. ring_unit K' z
               ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                         z = ring_mul K' (j w) (h' u)) /\
          (!t. t IN ring_carrier R' /\
               ring_divides R' (j' p) (ring_sub R' (s' t) t)
               ==> ?t0. t0 IN ring_carrier R /\
                        ring_divides R' (j' p) (ring_sub R' t (j' t0))) /\
          (!y. y IN ring_carrier K' ==> ITER n s y = y) /\ d = 0 /\
          (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\ 0 < n /\
          (!x. x IN ring_carrier R' /\
               ~(ring_coset R' (ideal_generated R' {j' p}) x =
                 ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
               ==> ring_unit R' x) /\
          ring_homomorphism(quotient_ring R (ideal_generated R {p}),
                            quotient_ring R' (ideal_generated R' {j' p})) e /\
          (!r. r IN ring_carrier R
               ==> e(ring_coset R (ideal_generated R {p}) r) =
                   ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
          ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
                            quotient_ring R' (ideal_generated R' {j' p})) f /\
          (!r. r IN ring_carrier R'
               ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                   ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
          (!x. x IN ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))
               ==> ITER n f x = x) /\
          (!i k. i < n /\ k < n /\
                 (!x. x IN ring_carrier
                             (quotient_ring R' (ideal_generated R' {j' p}))
                      ==> ITER i f x = ITER k f x)
                 ==> i = k) /\
          (!m. m IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
               ~(m = ring_0(quotient_ring R (ideal_generated R {p})))
               ==> ?l. l IN ring_carrier
                              (quotient_ring R' (ideal_generated R' {j' p})) /\
                       ~(l = ring_0
                               (quotient_ring R' (ideal_generated R' {j' p})))
                                 /\
                       ring_product
                         (quotient_ring R' (ideal_generated R' {j' p}))
                         {i | i < n} (\i. ITER i f l) = e m) /\
          gm IN group_carrier(general_linear_group R) /\ ring_unit R ug /\
          ring_matrix R Yg /\
          gm = ring_matrix_add R (ring_matrix_scalar R ug)
                 (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Yg)
                     /\
          (!(t:B->bool) (v:(B->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
              ring_vector (quotient_ring R (ideal_generated R {p})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {p}))) /\
          d0 IN group_carrier(general_linear_group R') /\
          sigma_norm_pow (general_linear_group R') (ring_matrix_map s') n d0 =
          ring_matrix_map j' gm
          ==> twisted_unit_orbital_count (R',K') h' (ring_matrix_map h' d0) s =
              unit_orbital_count (R,K) h (ring_matrix_map h gm)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `(d:num) = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(R',K') (h':D->C)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_of_fractions (R',K') (h':D->C)` THEN
      MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(R,K) (h:B->A)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_of_fractions (R,K) (h:B->A)` THEN
      MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(R,R') (j':B->D)` ASSUME_TAC THENL
     [UNDISCH_TAC `lattice_integral_hom ((R,K),h) ((R',K'),h')
                     ((j:A->C),(j':B->D))` THEN
      SIMP_TAC[lattice_integral_hom];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(R',R') (s':D->D)` ASSUME_TAC THENL
     [UNDISCH_TAC `lattice_integral_aut ((R',K'),h') ((s:C->C),(s':D->D))` THEN
      REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `PID(R:B ring) /\ PID(R':D ring)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `DVR(R:B ring)`; UNDISCH_TAC `DVR(R':D ring)`] THEN
      SIMP_TAC[DVR];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_irreducible R (p:B)` THEN
      MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s':D->D)((j':B->D) p) = j' p` ASSUME_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_RESIDUE_FIELD)
      THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ring_unit R' ((j':B->D) ug)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ug:B) IN ring_carrier R /\ (j':B->D) ug IN ring_carrier R' /\
      ring_pow R' ((j':B->D) p) 0 IN ring_carrier R' /\
      ~(ring_pow R' ((j':B->D) p) 0 = ring_0 R')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_POW; INTEGRAL_DOMAIN_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix R (gm:B^2^2)` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (gm:B^2^2)) =
      ring_matrix_map j' gm /\
      ring_matrix_map (s':D->D) (ring_matrix_map (j':B->D) (Yg:B^2^2)) =
          ring_matrix_map (j':B->D) (Yg:B^2^2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix R' (ring_matrix_map (j':B->D) (Yg:B^2^2))`
        ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (s':D->D) (sigma_norm_pow
        (general_linear_group R') (ring_matrix_map (s':D->D)) n (d0:D^2^2)) =
        sigma_norm_pow (general_linear_group R') (ring_matrix_map (s':D->D)) n
        (d0:D^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[ASSUME `sigma_norm_pow (general_linear_group R')
         (ring_matrix_map (s':D->D)) n (d0:D^2^2) = ring_matrix_map (j':B->D)
         gm`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sigma_norm_pow (general_linear_group R') (ring_matrix_map
        (s':D->D)) n (d0:D^2^2) = ring_matrix_add R' (ring_matrix_scalar R'
        ((j':B->D) ug)) (ring_matrix_mul R' (ring_matrix_scalar R' (ring_pow R'
        ((j':B->D) p) 0)) (ring_matrix_map (j':B->D) (Yg:B^2^2)))` ASSUME_TAC
        THENL
     [REWRITE_TAC[ASSUME `sigma_norm_pow (general_linear_group R')
         (ring_matrix_map (s':D->D)) n (d0:D^2^2) = ring_matrix_map (j':B->D)
         gm`] THEN
      REWRITE_TAC[ASSUME
       `(gm:B^2^2) = ring_matrix_add R (ring_matrix_scalar R ug)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p 0)) Yg)`] THEN
      MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `s':D->D`; `n:num`; `d0:D^2^2`;
                   `(j':B->D) ug`; `ring_pow R' ((j':B->D) p) 0`;
                   `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
                     SIGMA_NORM_POW_PENCIL_COMMUTE) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `n:num`; `d0:D^2^2`] SIGMA_NORM_POW_INTEGRAL_MATRIX_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `sigma_norm_pow (general_linear_group R')
        (ring_matrix_map (s':D->D)) n (d0:D^2^2) = ring_matrix_add R'
        (ring_matrix_scalar R' ((j':B->D) ug)) (ring_matrix_mul R'
        (ring_matrix_scalar R' (ring_pow R' ((j':B->D) p) 0)) (ring_matrix_map
        (j':B->D) (Yg:B^2^2)))`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism(R,quotient_ring R (ideal_generated R {p:B}))
         (ring_coset R (ideal_generated R {p:B}))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R:B ring`; `ideal_generated R {p:B}`]
        RING_HOMOMORPHISM_RING_COSET) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D)
        p})) (ring_matrix_map (j':B->D) (Yg:B^2^2)) = ring_matrix_map
        (e:(B->bool)->(D->bool)) (ring_matrix_map (ring_coset R
        (ideal_generated R {p:B})) (Yg:B^2^2))` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_matrix_map
          (\x:B. ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' x))
          (Yg:B^2^2)` THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
      EXISTS_TAC `R:B ring` THEN BETA_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (f:(D->bool)->(D->bool)) (ring_matrix_map (ring_coset R'
         (ideal_generated R' {(j':B->D) p})) (ring_matrix_map (j':B->D)
         (Yg:B^2^2))) =
      ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D) p}))
          (ring_matrix_map (j':B->D) (Yg:B^2^2))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`R':D ring`; `\x:D. ring_coset R' (ideal_generated R'
         {(j':B->D) p}) ((s':D->D) x)`; `ring_coset R' (ideal_generated R'
         {(j':B->D) p})`; `s':D->D`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
        RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
      MP_TAC(ISPECL [`R':D ring`; `\x:D. ring_coset R' (ideal_generated R'
          {(j':B->D) p}) ((s':D->D) x)`; `f:(D->bool)->(D->bool)`; `ring_coset
          R' (ideal_generated R' {(j':B->D) p})`;
        `ring_matrix_map (j':B->D) (Yg:B^2^2)`] RING_MATRIX_MAP_MAP_COMPATIBLE)
            THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ring_matrix_1 (quotient_ring R' (ideal_generated R'
        {(j':B->D) p})):(D->bool)^2^2) IN group_carrier(general_linear_group
        (quotient_ring R' (ideal_generated R' {(j':B->D) p})))`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_ACCEPT_TAC GROUP_ID;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_inv (quotient_ring R' (ideal_generated R'
        {(j':B->D) p})) (ring_matrix_1 (quotient_ring R' (ideal_generated R'
        {(j':B->D) p})):(D->bool)^2^2) = (ring_matrix_1 (quotient_ring R'
        (ideal_generated R' {(j':B->D) p})):(D->bool)^2^2)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM(el 1 (CONJUNCTS GENERAL_LINEAR_GROUP));
                  GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_ACCEPT_TAC GROUP_INV_ID;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix (quotient_ring R' (ideal_generated R' {(j':B->D)
        p})) (ring_matrix_map (e:(B->bool)->(D->bool)) (ring_matrix_map
        (ring_coset R (ideal_generated R {p:B})) (Yg:B^2^2)))` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `quotient_ring R (ideal_generated R {p:B})` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                   `e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`;
                   `Yg:B^2^2`; `(ring_matrix_1 (quotient_ring R'
                       (ideal_generated R' {(j':B->D) p})):(D->bool)^2^2)`;
                       `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
                         LATTICE_RESIDUE_ANISOTROPIC_LIFT) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_LID; RING_MATRIX_MUL_RID];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix R' (d0:D^2^2) /\ ring_unit R' (ring_matrix_det R' d0)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `(d0:D^2^2) IN group_carrier(general_linear_group(R':D ring))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (h':D->C) (d0:D^2^2) IN
        group_carrier(general_linear_group (K':C ring))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R':D ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
      `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`;
      `d0:D^2^2`; `(j':B->D) ug`; `ring_matrix_map (j':B->D) (Yg:B^2^2)`]
          LFS_TWISTED_BALL_ZERO) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `twisted_fixed_vertex_set (R',K') (h':D->C) (ring_matrix_map (h':D->C)
         (d0:D^2^2)) s = {standard_lattice_vertex (R':D ring,K':C ring)
         (h':D->C)}`
    (fun th -> REWRITE_TAC[twisted_unit_orbital_count; th; FINITE_SING;
                           CARD_SING]) THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `x:(C^2->bool)->bool` THEN
      REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
       [FIRST_ASSUM MATCH_ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[twisted_fixed_vertex_set; IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES]; ALL_TAC] THEN
      REWRITE_TAC[lattice_vertex_twisted_action] THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`;
        `s':D->D`] LATTICE_VERTEX_GAL_ACTION_STANDARD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
      EXISTS_TAC `ring_matrix_det R' (d0:D^2^2)` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_matrix_map] THEN
        ASM_SIMP_TAC[LAMBDA_BETA] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        UNDISCH_TAC `ring_matrix R' (d0:D^2^2)` THEN
        REWRITE_TAC[ring_matrix] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `d0:D^2^2`]
          RING_MATRIX_DET_MAP) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    UNDISCH_TAC
     `(gm:B^2^2) = ring_matrix_add R (ring_matrix_scalar R ug)
        (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p 0)) Yg)` THEN
    ASM_SIMP_TAC[RING_POW_0; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `ring_unit R (ring_matrix_det R (ring_matrix_add R
        (ring_matrix_scalar R ug) (Yg:B^2^2)))` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix_add R (ring_matrix_scalar R ug) (Yg:B^2^2) IN
         group_carrier(general_linear_group R)` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (h:B->A) (ring_matrix_add R (ring_matrix_scalar R ug)
         (Yg:B^2^2)) IN group_carrier(general_linear_group K)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC UOC_MAP_GENERAL_LINEAR THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (h:B->A) (ring_matrix_add R (ring_matrix_scalar R ug)
         (Yg:B^2^2)) =
      ring_matrix_add K (ring_matrix_scalar K (h ug)) (ring_matrix_map h Yg)`
    ASSUME_TAC THENL
     [MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2
        (ASSUME `ring_homomorphism(R:B ring,K:A ring) h`)) THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_SCALAR];
      ALL_TAC] THEN
    MATCH_MP_TAC UOC_DEPTH_ZERO_ANISO THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `Yg:B^2^2`; `ug:B`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Residue Galois facts and the anisotropic count.                           *)
(* ------------------------------------------------------------------------- *)

let DVR_RESIDUE_NONZERO_IMP_UNIT = prove
 (`!(R:D ring) (q:D) (x:D).
        DVR R /\ ring_irreducible R q /\ x IN ring_carrier R /\
        ~(ring_coset R (ideal_generated R {q}) x =
          ring_0 (quotient_ring R (ideal_generated R {q})))
        ==> ring_unit R x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(q:D) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_irreducible]; ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_coset R (ideal_generated R {q}) (x:D) =
      ring_0 (quotient_ring R (ideal_generated R {q})))` THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_IDEAL_IDEAL_GENERATED;
               RING_COSET_EQ_IDEAL; IN_IDEAL_GENERATED_SING_EQ] THEN
  ASM_CASES_TAC `ring_unit R (x:D)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:D ring`; `q:D`; `x:D`] DVR_NONUNIT_MULTIPLE) THEN
  ASM_REWRITE_TAC[ring_divides] THEN MESON_TAC[]);;

let RESIDUE_RING_INDUCED_HOMOMORPHISMS =
  let LFS_RESIDUE_HOMS = prove
   (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B).
          ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
          p IN ring_carrier R /\ s'(j' p) = j' p
          ==> ?(e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)).
                ring_homomorphism(quotient_ring R (ideal_generated R {p}),
                                  quotient_ring R' (ideal_generated R' {j' p}))
                  e /\
                (!r. r IN ring_carrier R
                     ==> e(ring_coset R (ideal_generated R {p}) r) =
                         ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
                ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
                                  quotient_ring R' (ideal_generated R' {j' p}))
                  f /\
                (!r. r IN ring_carrier R'
                     ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                         ring_coset R' (ideal_generated R' {j' p}) (s' r))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(j':B->D) p IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (j':B->D) (ideal_generated R {p}) SUBSET
      ideal_generated R' {j' p}` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IDEAL_GENERATED_SING; SUBSET; FORALL_IN_IMAGE;
                   IN_ELIM_THM] THEN
      REWRITE_TAC[ring_divides] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (s':D->D) (ideal_generated R' {(j':B->D) p}) SUBSET
      ideal_generated R' {j' p}` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IDEAL_GENERATED_SING; SUBSET; FORALL_IN_IMAGE;
                   IN_ELIM_THM] THEN
      REWRITE_TAC[ring_divides] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`;
                   `ideal_generated R {p:B}`;
                   `ideal_generated R' {(j':B->D) p}`]
          QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`R':D ring`; `R':D ring`; `s':D->D`;
                   `ideal_generated R' {(j':B->D) p}`;
                   `ideal_generated R' {(j':B->D) p}`]
          QUOTIENT_RING_HOMOMORPHISM_EXISTS) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`]
      THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B).
          ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
          p IN ring_carrier R /\ s'(j' p) = j' p
          ==> ?(e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)).
                ring_homomorphism(quotient_ring R (ideal_generated R {p}),
                                  quotient_ring R' (ideal_generated R' {j' p}))
                  e /\
                (!r. r IN ring_carrier R
                     ==> e(ring_coset R (ideal_generated R {p}) r) =
                         ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
                ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
                                  quotient_ring R' (ideal_generated R' {j' p}))
                  f /\
                (!r. r IN ring_carrier R'
                     ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                         ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
                (!x. ~(x IN ring_carrier
                             (quotient_ring R' (ideal_generated R' {j' p})))
                     ==> f x = x)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP LFS_RESIDUE_HOMS) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->(D->bool)`
     (X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `e:(B->bool)->(D->bool)` THEN
    EXISTS_TAC
     `\x:D->bool. if x IN
                     ring_carrier(quotient_ring R' (ideal_generated R'
                       {(j':B->D) p}))
                  then (f:(D->bool)->(D->bool)) x else x` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
      EXISTS_TAC `f:(D->bool)->(D->bool)` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `r:D` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN
       `ring_coset R' (ideal_generated R' {(j':B->D) p}) r IN
        ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D) p}))`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      SIMP_TAC[]]);;

let LATTICE_INTEGRAL_RESIDUE_GALOIS_ORDER =
  let LFS_PRODUCT_LT_ROTATE = prove
   (`!(L:C ring) (v:num->C) (n:num).
          (!i. v i IN ring_carrier L) /\ v n = v 0
          ==> ring_product L {i | i < n} (\i. v(SUC i)) =
              ring_product L {i | i < n} v`,
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[CONJUNCT1 NUMSEG_CLAUSES_LT; CONJUNCT1 RING_PRODUCT_CLAUSES]
      THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!m. ring_product L {i | i < SUC m} (v:num->C) =
          ring_mul L (v 0) (ring_product L {i | i < m} (\i. v(SUC i)))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC[NUMSEG_CLAUSES_LT; CONJUNCT1 RING_PRODUCT_CLAUSES] THEN
        ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_RULES; NOT_IN_EMPTY];
        ALL_TAC] THEN
      REWRITE_TAC[SPEC `SUC m` (CONJUNCT2 NUMSEG_CLAUSES_LT)] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]
        THEN
      REWRITE_TAC[SPEC `m:num` (CONJUNCT2 NUMSEG_CLAUSES_LT)] THEN
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL]
        THEN
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(ISPEC `L:C ring` RING_MUL_AC))) THEN
      ASM_REWRITE_TAC[RING_PRODUCT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT2 NUMSEG_CLAUSES_LT] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL])
      in
  prove
   (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B) (n:num)
      (e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)).
          DVR R /\ ring_irreducible R p /\
          DVR R' /\ ring_irreducible R' (j' p) /\
          FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D)
              p}))) /\
          CARD(ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D)
              p}))) = CARD(ring_carrier(quotient_ring R (ideal_generated R
              {p:B}))) EXP n /\
          ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
          (!x. x IN ring_carrier R' /\ s' x = x
               ==> x IN IMAGE j' (ring_carrier R)) /\
          ring_homomorphism(quotient_ring R (ideal_generated R
              {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) e /\
          (!r. r IN ring_carrier R ==> e(ring_coset R (ideal_generated R {p:B})
              r) = ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' r)) /\
          ring_homomorphism(quotient_ring R' (ideal_generated R' {(j':B->D)
              p}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) f /\
          (!r. r IN ring_carrier R' ==> f(ring_coset R' (ideal_generated R'
              {(j':B->D) p}) r) = ring_coset R' (ideal_generated R' {(j':B->D)
              p}) (s' r)) /\
          (!x. ~(x IN ring_carrier(quotient_ring R' (ideal_generated R'
              {(j':B->D) p}))) ==> f x = x)
          ==> field_extension(quotient_ring R (ideal_generated R
              {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) e /\
              f IN group_carrier(galois_group(quotient_ring R (ideal_generated
                  R {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
                  e) /\
              group_element_order (galois_group(quotient_ring R
                  (ideal_generated R {p:B}),quotient_ring R' (ideal_generated
                  R' {(j':B->D) p})) e) f = n /\
              0 < n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!r:B. r IN ring_carrier R ==> (j':B->D) r IN ring_carrier R'`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!x:D. x IN ring_carrier R' ==> (s':D->D) x IN ring_carrier R'`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `PID(R:B ring) /\ PID(R':D ring)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `DVR(R:B ring)`; UNDISCH_TAC `DVR(R':D ring)`] THEN
      SIMP_TAC[DVR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `p:B` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_RESIDUE_FIELD)
      THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `(j':B->D) p`
        THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    SUBGOAL_THEN `field_extension(quotient_ring R (ideal_generated R
        {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        (e:(B->bool)->(D->bool))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[field_extension] THEN
      MP_TAC(ISPECL [`quotient_ring R (ideal_generated R {p:B})`;
          `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
          `(e:(B->bool)->(D->bool))`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1(quotient_ring R (ideal_generated R
          {p:B}))`) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(quotient_ring R (ideal_generated R
            {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
            (e:(B->bool)->(D->bool))`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism(quotient_ring R' (ideal_generated R'
        {(j':B->D) p}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        (f:(D->bool)->(D->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
         `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
         `(f:(D->bool)->(D->bool))`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1(quotient_ring R' (ideal_generated R'
          {(j':B->D) p}))`) THEN
      ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(quotient_ring R' (ideal_generated R'
            {(j':B->D) p}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
            (f:(D->bool)->(D->bool))`)];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:(D->bool)->(D->bool)) permutes ring_carrier(quotient_ring
        R' (ideal_generated R' {(j':B->D) p}))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PERMUTES_FINITE_INJECTIVE] THEN
      UNDISCH_TAC `ring_monomorphism(quotient_ring R' (ideal_generated R'
          {(j':B->D) p}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
          (f:(D->bool)->(D->bool))` THEN
      REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(f:(D->bool)->(D->bool)) IN
        group_carrier(galois_group(quotient_ring R (ideal_generated R
        {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
        (e:(B->bool)->(D->bool)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism; RING_ISOMORPHISM] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC PERMUTES_IMAGE THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC `ring_monomorphism(quotient_ring R' (ideal_generated R'
            {(j':B->D) p}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
            (f:(D->bool)->(D->bool))` THEN
        REWRITE_TAC[ring_monomorphism] THEN MESON_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?r:B. r IN ring_carrier R /\ ring_coset R (ideal_generated
          R {p:B}) r = x`
       (X_CHOOSE_THEN `r:B` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
      THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i:num y:D. y IN ring_carrier R'
                  ==> ITER i (s':D->D) y IN ring_carrier R' /\
                      ITER i (f:(D->bool)->(D->bool)) (ring_coset R'
                          (ideal_generated R' {(j':B->D) p}) y) = ring_coset R'
                          (ideal_generated R' {(j':B->D) p}) (ITER i s' y)`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D) p}))
          ==> ring_product (quotient_ring R' (ideal_generated R' {(j':B->D)
              p})) {i:num | i < n} (\i. ITER i (f:(D->bool)->(D->bool)) x) IN
              IMAGE (e:(B->bool)->(D->bool)) (ring_carrier(quotient_ring R
                  (ideal_generated R {p:B})))`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:D->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?y:D. y IN ring_carrier R' /\ ring_coset R'
          (ideal_generated R' {(j':B->D) p}) y = x`
       (X_CHOOSE_THEN `y:D` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
      THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`\i:num. ITER i (s':D->D) y`; `{i:num | i < n}`]
        (MATCH_MP RING_HOMOMORPHISM_PRODUCT
          (ASSUME `ring_homomorphism(R',quotient_ring R' (ideal_generated R'
              {(j':B->D) p})) (ring_coset R' (ideal_generated R' {(j':B->D)
              p}))`))) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; o_DEF; IN_ELIM_THM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `(s':D->D)(ring_product R' {i:num | i < n} (\i. ITER i
          (s':D->D) y)) = ring_product R' {i:num | i < n} (\i. ITER i (s':D->D)
          y)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`\i:num. ITER i (s':D->D) y`; `{i:num | i < n}`]
          (MATCH_MP RING_HOMOMORPHISM_PRODUCT
            (ASSUME `ring_homomorphism(R':D ring,R') (s':D->D)`))) THEN
        ASM_SIMP_TAC[FINITE_NUMSEG_LT; o_DEF; IN_ELIM_THM] THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`R':D ring`; `\i:num. ITER i (s':D->D) y`; `n:num`]
          LFS_PRODUCT_LT_ROTATE) THEN
        BETA_TAC THEN ASM_SIMP_TAC[ITER];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_product R' {i:num | i < n} (\i. ITER i (s':D->D) y) IN
          IMAGE (j':B->D) (ring_carrier R)` MP_TAC THENL
       [UNDISCH_TAC
         `!x:D. x IN ring_carrier R' /\ (s':D->D) x = x
                ==> x IN IMAGE (j':B->D) (ring_carrier R)` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_PRODUCT];
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:B` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_coset R (ideal_generated R {p:B})
          r` THEN ASM_SIMP_TAC[] THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_element_order (galois_group(quotient_ring R
        (ideal_generated R {p:B}),quotient_ring R' (ideal_generated R'
        {(j':B->D) p})) (e:(B->bool)->(D->bool))) (f:(D->bool)->(D->bool)) = n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_FINITE_FIELD_NORM_ORDER THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `CARD(ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D) p}))) =
         CARD(ring_carrier(quotient_ring R (ideal_generated R {p:B}))) EXP n`
         THEN
    ASM_REWRITE_TAC[EXP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`{ring_1(quotient_ring R' (ideal_generated R' {(j':B->D)
        p})), ring_0(quotient_ring R' (ideal_generated R' {(j':B->D) p}))}`;
        `ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D) p}))`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; RING_0; RING_1] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; FIELD_NONTRIVIAL] THEN
    ARITH_TAC);;

let LATTICE_INTEGRAL_RESIDUE_GALOIS_FACTS =
  let LFS_RESIDUE_FIXED_FIELD = prove
   (`!(h:A->B) (k:A ring) (l:B ring) (n:num) (f:B->B).
          field_extension(k,l) h /\ FINITE(ring_carrier l) /\
          CARD(ring_carrier l) = CARD(ring_carrier k) EXP n /\
          f IN group_carrier(galois_group(k,l) h) /\
          group_element_order (galois_group(k,l) h) f = n
          ==> !a. a IN ring_carrier l /\ f a = a
                  ==> a IN IMAGE h (ring_carrier k)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `a:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      FINITE_FIELD_GALOIS_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`]
      FIXED_FIELD_GALOIS_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `f:B->B`]
      GALOIS_GROUP_FINITE_FIELD_ITER_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN(K ALL_TAC) THEN
    SPEC_TAC(`i:num`,`i:num`) THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ITER]) in
  prove
   (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B) (n:num)
      (e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)).
          DVR R /\ ring_irreducible R p /\
          DVR R' /\ ring_irreducible R' (j' p) /\
          FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D)
              p}))) /\
          CARD(ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D)
              p}))) = CARD(ring_carrier(quotient_ring R (ideal_generated R
              {p:B}))) EXP n /\
          ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
          ring_homomorphism(quotient_ring R (ideal_generated R
              {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) e /\
          (!r. r IN ring_carrier R ==> e(ring_coset R (ideal_generated R {p:B})
              r) = ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' r)) /\
          (!r. r IN ring_carrier R' ==> f(ring_coset R' (ideal_generated R'
              {(j':B->D) p}) r) = ring_coset R' (ideal_generated R' {(j':B->D)
              p}) (s' r)) /\
          field_extension(quotient_ring R (ideal_generated R
              {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) e /\
          f IN group_carrier(galois_group(quotient_ring R (ideal_generated R
              {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) e) /\
          group_element_order (galois_group(quotient_ring R (ideal_generated R
              {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p})) e) f
              = n
          ==> (!x. x IN ring_carrier(quotient_ring R (ideal_generated R {p:B}))
              ==> f(e x) = e x) /\
              (!a. a IN ring_carrier(quotient_ring R' (ideal_generated R'
                  {(j':B->D) p})) /\ f a = a
                   ==> a IN IMAGE e (ring_carrier(quotient_ring R
                       (ideal_generated R {p:B})))) /\
              (!x. x IN ring_carrier(quotient_ring R' (ideal_generated R'
                  {(j':B->D) p})) ==> ITER n f x = x) /\
              (!i k. i < n /\ k < n /\
                     (!x. x IN ring_carrier(quotient_ring R' (ideal_generated
                         R' {(j':B->D) p})) ==> ITER i f x = ITER k f x)
                     ==> i = k) /\
              (!m. m IN ring_carrier(quotient_ring R (ideal_generated R {p:B}))
                  /\ ~(m = ring_0(quotient_ring R (ideal_generated R {p:B})))
                   ==> ?l. l IN ring_carrier(quotient_ring R' (ideal_generated
                       R' {(j':B->D) p})) /\ ~(l = ring_0(quotient_ring R'
                       (ideal_generated R' {(j':B->D) p}))) /\
                           ring_product(quotient_ring R' (ideal_generated R'
                               {(j':B->D) p})) {i | i < n} (\i. ITER i f l) =
                           e m) /\
              (!t. t IN ring_carrier R' /\
                   ring_divides R' (j' p) (ring_sub R' (s' t) t)
                   ==> ?t0. t0 IN ring_carrier R /\
                            ring_divides R' (j' p) (ring_sub R' t (j' t0)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!r:B. r IN ring_carrier R ==> (j':B->D) r IN ring_carrier R'`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!r:D. r IN ring_carrier R' ==> (s':D->D) r IN ring_carrier R'`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier(quotient_ring R (ideal_generated R
        {p:B})) ==> (f:(D->bool)->(D->bool)) ((e:(B->bool)->(D->bool)) x) = e x`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GALOIS_GROUP]) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a. a IN ring_carrier(quotient_ring R' (ideal_generated R'
        {(j':B->D) p})) /\ (f:(D->bool)->(D->bool)) a = a
                      ==> a IN IMAGE (e:(B->bool)->(D->bool))
                          (ring_carrier(quotient_ring R (ideal_generated R
                          {p:B})))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`(e:(B->bool)->(D->bool))`; `quotient_ring R
         (ideal_generated R {p:B})`; `quotient_ring R' (ideal_generated R'
         {(j':B->D) p})`; `n:num`; `(f:(D->bool)->(D->bool))`]
        LFS_RESIDUE_FIXED_FIELD) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN ring_carrier(quotient_ring R' (ideal_generated R'
        {(j':B->D) p})) ==> ITER n (f:(D->bool)->(D->bool)) x = x`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`galois_group(quotient_ring R (ideal_generated R
         {p:B}),quotient_ring R' (ideal_generated R' {(j':B->D) p}))
         (e:(B->bool)->(D->bool))`; `(f:(D->bool)->(D->bool))`]
         GROUP_POW_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GALOIS_GROUP_POW_EQ_ITER; GALOIS_GROUP; BETA_THM] THEN
      REWRITE_TAC[FUN_EQ_THM; I_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i k. i < n /\ k < n /\
                        (!x. x IN ring_carrier(quotient_ring R'
                            (ideal_generated R' {(j':B->D) p}))
                             ==> ITER i (f:(D->bool)->(D->bool)) x = ITER k f x)
                        ==> i = k`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`(e:(B->bool)->(D->bool))`; `quotient_ring R
          (ideal_generated R {p:B})`; `quotient_ring R' (ideal_generated R'
          {(j':B->D) p})`; `n:num`; `(f:(D->bool)->(D->bool))`]
        GALOIS_GROUP_ITER_EQ_IMP_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!m. m IN ring_carrier(quotient_ring R (ideal_generated R
        {p:B})) /\ ~(m = ring_0(quotient_ring R (ideal_generated R {p:B})))
                      ==> ?l. l IN ring_carrier(quotient_ring R'
                          (ideal_generated R' {(j':B->D) p})) /\ ~(l =
                          ring_0(quotient_ring R' (ideal_generated R'
                          {(j':B->D) p}))) /\
                              ring_product(quotient_ring R' (ideal_generated R'
                                  {(j':B->D) p})) {i | i < n}
                                (\i. ITER i (f:(D->bool)->(D->bool)) l) =
                                    (e:(B->bool)->(D->bool)) m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`(e:(B->bool)->(D->bool))`; `quotient_ring R
          (ideal_generated R {p:B})`; `quotient_ring R' (ideal_generated R'
          {(j':B->D) p})`; `n:num`; `(f:(D->bool)->(D->bool))`; `m:B->bool`]
        GALOIS_GROUP_FINITE_FIELD_ITER_NORM_SURJECTIVE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    SUBGOAL_THEN `PID(R:B ring) /\ PID(R':D ring)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `DVR(R:B ring)`; UNDISCH_TAC `DVR(R':D ring)`] THEN
      SIMP_TAC[DVR];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `p:B`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `p:B` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`] PID_IRREDUCIBLE_RESIDUE_FIELD)
      THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `(j':B->D) p`
        THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC] THEN
    X_GEN_TAC `t:D` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s':D->D) t IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset R' (ideal_generated R' {(j':B->D) p}) t IN
        ring_carrier(quotient_ring R' (ideal_generated R' {(j':B->D) p}))`
        ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`R':D ring`; `quotient_ring R' (ideal_generated R'
         {(j':B->D) p})`; `ring_coset R' (ideal_generated R' {(j':B->D) p})`;
         `t:D`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset R' (ideal_generated R' {(j':B->D) p}) ((s':D->D)
        t) = ring_coset R' (ideal_generated R' {(j':B->D) p}) t` ASSUME_TAC
          THENL
     [MP_TAC(ISPECL [`R':D ring`; `ideal_generated R' {(j':B->D) p}`;
                     `(s':D->D) t`; `t:D`] RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset R' (ideal_generated R' {(j':B->D) p}) t IN IMAGE
        (e:(B->bool)->(D->bool)) (ring_carrier(quotient_ring R (ideal_generated
        R {p:B})))` MP_TAC THENL
     [UNDISCH_TAC `!a. a IN ring_carrier(quotient_ring R' (ideal_generated R'
         {(j':B->D) p})) /\ (f:(D->bool)->(D->bool)) a = a
                       ==> a IN IMAGE (e:(B->bool)->(D->bool))
                           (ring_carrier(quotient_ring R (ideal_generated R
                           {p:B})))` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:B->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `!y. y IN ring_carrier(quotient_ring R (ideal_generated R
        {p:B})) ==> ?x. x IN ring_carrier R /\
                     ring_coset R (ideal_generated R {p:B}) x = y` THEN
    DISCH_THEN(MP_TAC o SPEC `m:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t0:B` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset R' (ideal_generated R' {(j':B->D) p}) ((j':B->D)
        t0) = ring_coset R' (ideal_generated R' {(j':B->D) p}) t` ASSUME_TAC
        THENL
     [UNDISCH_TAC `!r. r IN ring_carrier R ==>
         (e:(B->bool)->(D->bool))(ring_coset R (ideal_generated R {p:B}) r) =
         ring_coset R' (ideal_generated R' {(j':B->D) p}) ((j':B->D) r)` THEN
      DISCH_THEN(MP_TAC o SPEC `t0:B`) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `!x. x IN ring_carrier R' /\ ring_coset R' (ideal_generated R'
        {(j':B->D) p}) x = ring_0(quotient_ring R' (ideal_generated R'
        {(j':B->D) p}))
                     ==> ring_divides R' ((j':B->D) p) x` THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`t:D`; `(j':B->D) t0`] (MATCH_MP RING_HOMOMORPHISM_SUB
      (ASSUME `ring_homomorphism(R',quotient_ring R' (ideal_generated R'
          {(j':B->D) p})) (ring_coset R' (ideal_generated R' {(j':B->D)
          p}))`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ASSUME `ring_coset R' (ideal_generated R' {(j':B->D) p})
        ((j':B->D) t0) = ring_coset R' (ideal_generated R' {(j':B->D) p}) t`]
        THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_REWRITE_TAC[]);;

let LATTICE_INTEGRAL_AUT_FIX_FRACTIONS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D).
        field_of_fractions (R,K) h /\ field_of_fractions (R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        lattice_integral_aut ((R',K'),h') (s,s') /\
        (!r. r IN ring_carrier R ==> s'(j' r) = j' r)
        ==> !x. x IN ring_carrier K ==> s(j x) = j x`,
  REWRITE_TAC[lattice_integral_hom; lattice_integral_aut; ring_automorphism;
              field_of_fractions] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(K',K') (s:C->C) /\ ring_homomorphism(R,K) (h:B->A) /\
    ring_homomorphism(R',K') (h':D->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!r:B. r IN ring_carrier R ==> (j':B->D) r IN ring_carrier R'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r:B. r IN ring_carrier R
          ==> (s:C->C)((j:A->C)((h:B->A) r)) = j(h r)`
  (LABEL_TAC "sjh") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(K,K') (j:A->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 K:A`) THEN
    REWRITE_TAC[RING_1; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(K,K') (j:A->C)`)] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  UNDISCH_TAC
   `!x:A. x IN ring_carrier K
          ==> ?a b. a IN ring_carrier R /\ b IN ring_carrier R /\
                    ~(b = ring_0 R) /\ ring_mul K ((h:B->A) b) x = h a` THEN
  DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(h:B->A) b IN ring_carrier K` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->C) x IN ring_carrier K' /\
    (j:A->C)((h:B->A) b) IN ring_carrier K'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((j:A->C)((h:B->A) b) = ring_0 K')` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `(h:B->A) b`]
      RING_MONOMORPHISM_EQ_0) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `b:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul K' ((j:A->C)((h:B->A) b)) ((j:A->C) x) = j(h a)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_mul K ((h:B->A) b) x = h a` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism(K,K') (j:A->C)`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC [`K':C ring`; `(j:A->C)((h:B->A) b)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `K':C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(s:C->C)(ring_mul K' ((j:A->C)((h:B->A) b)) ((j:A->C) x))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(K',K') (s:C->C)`))
       (CONJ (ASSUME `(j:A->C)((h:B->A) b) IN ring_carrier K'`)
             (ASSUME `(j:A->C) x IN ring_carrier K'`))] THEN
    USE_THEN "sjh" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(b:B) IN ring_carrier R`)]);
    REWRITE_TAC[ASSUME
     `ring_mul K' ((j:A->C)((h:B->A) b)) ((j:A->C) x) = j(h a)`] THEN
    USE_THEN "sjh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let LATTICE_INTEGRAL_HOM_DVR_DESCENT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        DVR R' /\ field_of_fractions (R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        ring_irreducible R' (j' p)
        ==> (!x. x IN ring_carrier K /\ j x IN IMAGE h' (ring_carrier R')
                 ==> x IN IMAGE h (ring_carrier R)) /\
            (!z. ring_unit K' z
                 ==> ?w u. ring_unit K w /\ ring_unit R' u /\
                           z = ring_mul K' (j w) (h' u))`,
  REWRITE_TAC[lattice_integral_hom] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (K:A ring) /\ field (K':C ring) /\
    ring_monomorphism(R,K) (h:B->A) /\ ring_monomorphism(R',K') (h':D->C)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (R,K) (h:B->A)` THEN
    UNDISCH_TAC `field_of_fractions (R',K') (h':D->C)` THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,K) (h:B->A) /\ ring_homomorphism(R',K') (h':D->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible R (p:B)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
      RING_MONOMORPHISM_EQ_0] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:int. group_zpow (unit_group K) ((h:B->A) p) k IN ring_carrier K /\
            ring_unit K (group_zpow (unit_group K) ((h:B->A) p) k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`unit_group K:A group`; `(h:B->A) p`; `k:int`]
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:int. (j:A->C)(group_zpow (unit_group K) ((h:B->A) p) k) =
            group_zpow (unit_group K') ((h':D->C)((j':B->D) p)) k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `(h':D->C)((j':B->D) p) = (j:A->C)((h:B->A) p)`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `!r:B. r IN ring_carrier R
              ==> (j:A->C)((h:B->A) r) = (h':D->C)((j':B->D) r)` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(h:B->A) p`; `k:int`] (MATCH_MP GROUP_HOMOMORPHISM_ZPOW
      (MATCH_MP GROUP_HOMOMORPHISM_UNIT_GROUP
        (ASSUME `ring_homomorphism(K,K') (j:A->C)`)))) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A`]
      DVR_IN_IMAGE_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `x = ring_0 K:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A`]
      DVR_UNIT_ZPOW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `k:int`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `k:int`]
      DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:B) IN ring_carrier R` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:B->A) u IN ring_carrier K` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:A->C)(ring_mul K ((h:B->A) u) (group_zpow (unit_group K) (h p) k)) =
      ring_mul K' ((h':D->C)((j':B->D) u))
        (group_zpow (unit_group K') (h'(j' p)) k)`
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(K,K') (j:A->C)`)];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
      `ring_mul K' ((h':D->C)((j':B->D) u))
         (group_zpow (unit_group K') (h'(j' p)) k)`]
      DVR_IN_IMAGE_VALUATION) THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
                   `(j':B->D) u`; `k:int`] DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:C` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`; `z:C`]
    DVR_UNIT_ZPOW_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ring_unit K' (z:C)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:D` (X_CHOOSE_THEN `k:int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`group_zpow (unit_group K) ((h:B->A) p) k`; `u:D`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `R':D ring` THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
                   `k:int`] DVR_ZPOW_UNIFORMIZER) THEN
    ASM_SIMP_TAC[]]);;

let LATTICE_INTEGRAL_RESIDUE_SETUP = prove
 (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B) (n:num).
        DVR R /\ ring_irreducible R p /\
        DVR R' /\ ring_irreducible R' (j' p) /\
        FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) /\
        CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
        CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n /\
        ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
        (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
        (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
        (!x. x IN ring_carrier R' /\ s' x = x
             ==> x IN IMAGE j' (ring_carrier R))
        ==> 0 < n /\
            ?(e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)).
            ring_homomorphism(quotient_ring R (ideal_generated R {p}),
            quotient_ring R' (ideal_generated R' {j' p})) e /\
            (!r. r IN ring_carrier R
            ==> e(ring_coset R (ideal_generated R {p}) r) =
            ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
            ring_homomorphism(quotient_ring R' (ideal_generated R' {j' p}),
            quotient_ring R' (ideal_generated R' {j' p})) f /\
            (!r. r IN ring_carrier R'
            ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
            ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
            (!x. x IN ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))
            ==> ITER n f x = x) /\
            (!i k. i < n /\ k < n /\
            (!x. x IN ring_carrier
            (quotient_ring R' (ideal_generated R' {j' p}))
            ==> ITER i f x = ITER k f x)
            ==> i = k) /\
            (!m. m IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
            ~(m = ring_0(quotient_ring R (ideal_generated R {p})))
            ==> ?l. l IN ring_carrier
            (quotient_ring R' (ideal_generated R' {j' p})) /\
            ~(l = ring_0
            (quotient_ring R' (ideal_generated R' {j' p}))) /\
            ring_product
            (quotient_ring R' (ideal_generated R' {j' p}))
            {i | i < n} (\i. ITER i f l) = e m) /\
            (!t. t IN ring_carrier R' /\
            ring_divides R' (j' p) (ring_sub R' (s' t) t)
            ==> ?t0. t0 IN ring_carrier R /\
            ring_divides R' (j' p) (ring_sub R' t (j' t0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible R (p:B)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`]
    RESIDUE_RING_INDUCED_HOMOMORPHISMS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->(D->bool)`
   (X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `n:num`; `e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`]
    LATTICE_INTEGRAL_RESIDUE_GALOIS_ORDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `n:num`; `e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`]
    LATTICE_INTEGRAL_RESIDUE_GALOIS_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let TWISTED_UNIT_ORBITAL_COUNT_ANISOTROPIC =
  let LFS_CARD_ODD_DESCENT =
    let LFS_CARD_ODD_ANISOTROPIC =
      let LFS_ODD_ANISOTROPIC_TRANSPORT =
        let LFS_QUADRATIC_ROOT_ITER2 = prove
         (`!(r:B ring) (f:B->B) (tr:B) (dt:B) (x:B).
                field r /\ ring_homomorphism(r,r) f /\
                tr IN ring_carrier r /\ dt IN ring_carrier r /\
                f tr = tr /\ f dt = dt /\ x IN ring_carrier r /\
                ring_add r (ring_sub r (ring_mul r x x) (ring_mul r tr x)) dt =
                ring_0 r
                ==> f(f x) = x`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
          SUBGOAL_THEN `(f:B->B) x IN ring_carrier r` ASSUME_TAC THENL
           [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          SUBGOAL_THEN `(f:B->B) tr IN ring_carrier r /\ f dt IN ring_carrier r`
          STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_mul (r:B ring) (x:B) x IN ring_carrier r /\
            ring_mul r (tr:B) x IN ring_carrier r /\
            ring_sub r (ring_mul r x x) (ring_mul r tr x) IN ring_carrier r`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC]
            THEN
          SUBGOAL_THEN
           `ring_add r (ring_sub r (ring_mul r ((f:B->B) x) (f x))
                          (ring_mul r tr (f x))) dt = ring_0 r`
          ASSUME_TAC THENL
           [FIRST_ASSUM(fun th -> MP_TAC(AP_TERM `f:B->B` th) THEN
              check (fun _ -> is_eq(concl th) &&
                              rand(concl th) = `ring_0 r:B`) ALL_TAC) THEN
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                          (ASSUME `ring_homomorphism(r,r) (f:B->B)`);
                         MATCH_MP RING_HOMOMORPHISM_SUB
                          (ASSUME `ring_homomorphism(r,r) (f:B->B)`);
                         MATCH_MP RING_HOMOMORPHISM_MUL
                          (ASSUME `ring_homomorphism(r,r) (f:B->B)`);
                         MATCH_MP RING_HOMOMORPHISM_0
                          (ASSUME `ring_homomorphism(r,r) (f:B->B)`)];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_mul r (ring_sub r ((f:B->B) x) x)
              (ring_sub r (ring_add r (f x) x) tr) = ring_0 r`
          ASSUME_TAC THENL
           [TRANS_TAC EQ_TRANS
             `ring_sub r
                (ring_add r (ring_sub r (ring_mul r ((f:B->B) x) (f x))
                               (ring_mul r tr (f x))) dt)
                (ring_add r (ring_sub r (ring_mul r x x) (ring_mul r tr x)) dt)`
                  THEN
            CONJ_TAC THENL [RING_TAC; ASM_REWRITE_TAC[] THEN RING_TAC];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_sub r ((f:B->B) x) x = ring_0 r \/
            ring_sub r (ring_add r (f x) x) tr = ring_0 r`
          MP_TAC THENL
           [MP_TAC(ISPECL [`r:B ring`; `ring_sub r ((f:B->B) x) x`;
                           `ring_sub r (ring_add r ((f:B->B) x) x) tr`]
              INTEGRAL_DOMAIN_MUL_EQ_0) THEN
            ASM_SIMP_TAC[RING_SUB; RING_ADD];
            ALL_TAC] THEN
          DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THENL
           [SUBGOAL_THEN `(f:B->B) x = x` (fun th -> REWRITE_TAC[th]) THEN
            MP_TAC(ISPECL [`r:B ring`; `(f:B->B) x`; `x:B`] RING_SUB_EQ_0) THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`r:B ring`; `ring_add r ((f:B->B) x) x`; `tr:B`]
            RING_SUB_EQ_0) THEN
          ASM_SIMP_TAC[RING_ADD] THEN DISCH_TAC THEN
          SUBGOAL_THEN `(f:B->B) x = ring_sub r tr x` ASSUME_TAC THENL
           [FIRST_X_ASSUM(fun th -> SUBST1_TAC(SYM th) THEN
              check (fun _ -> rand(concl th) = `tr:B`) ALL_TAC) THEN
            RING_TAC;
            ALL_TAC] THEN
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
                        (ASSUME `ring_homomorphism(r,r) (f:B->B)`)] THEN
          RING_TAC) in
        prove
         (`!(k:A ring) (l:B ring) (e:A->B) (f:B->B) (n:num) (Y0:A^2^2).
                field k /\ field l /\ ring_homomorphism(k,l) e /\
                ring_homomorphism(l,l) f /\
                (!x. x IN ring_carrier k ==> f(e x) = e x) /\
                (!a. a IN ring_carrier l /\ f a = a
                     ==> a IN IMAGE e (ring_carrier k)) /\
                (!x. x IN ring_carrier l ==> ITER n f x = x) /\ ODD n /\
                ring_matrix k Y0 /\
                (!(t:A) (v:A^2).
                    t IN ring_carrier k /\ ring_vector k v /\
                    ring_matrix_vector_mul k Y0 v = (lambda i. ring_mul k t
                      (v$i))
                    ==> v = lambda i. ring_0 k)
                ==> !(t:B) (v:B^2).
                      t IN ring_carrier l /\ ring_vector l v /\
                      ring_matrix_vector_mul l (ring_matrix_map e Y0) v =
                      (lambda i. ring_mul l t (v$i))
                      ==> v = lambda i. ring_0 l`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          MAP_EVERY X_GEN_TAC [`t:B`; `v:B^2`] THEN STRIP_TAC THEN
          REFUTE_THEN ASSUME_TAC THEN
          SUBGOAL_THEN `!x. x IN ring_carrier k ==> (e:A->B) x IN ring_carrier
            l`
          ASSUME_TAC THENL
           [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
            EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_matrix_trace k (Y0:A^2^2) IN ring_carrier k /\
            ring_matrix_det k (Y0:A^2^2) IN ring_carrier k`
          STRIP_ASSUME_TAC THENL
           [REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET]; ALL_TAC]
             THEN
          SUBGOAL_THEN `ring_matrix l (ring_matrix_map (e:A->B) (Y0:A^2^2))`
          ASSUME_TAC THENL
           [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN EXISTS_TAC `k:A ring`
             THEN
            CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          MP_TAC(ISPECL
           [`l:B ring`; `ring_matrix_map (e:A->B) (Y0:A^2^2)`; `t:B`]
            RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
          ANTS_TAC THENL [EXISTS_TAC `v:B^2` THEN ASM_REWRITE_TAC[]; ALL_TAC]
            THEN
          DISCH_TAC THEN
          SUBGOAL_THEN
           `ring_matrix_trace l (ring_matrix_map (e:A->B) (Y0:A^2^2)) =
            e(ring_matrix_trace k Y0) /\
            ring_matrix_det l (ring_matrix_map e Y0) = e(ring_matrix_det k Y0)`
          (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
           [CONJ_TAC THENL
             [MATCH_MP_TAC RING_MATRIX_TRACE_MAP; MATCH_MP_TAC
               RING_MATRIX_DET_MAP] THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `(f:B->B)(f t) = t` ASSUME_TAC THENL
           [MATCH_MP_TAC LFS_QUADRATIC_ROOT_ITER2 THEN
            MAP_EVERY EXISTS_TAC
             [`l:B ring`; `(e:A->B)(ring_matrix_trace k (Y0:A^2^2))`;
              `(e:A->B)(ring_matrix_det k (Y0:A^2^2))`] THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `!m. ITER (2 * m) (f:B->B) t = t` ASSUME_TAC THENL
           [INDUCT_TAC THENL
             [REWRITE_TAC[MULT_CLAUSES; ITER];
              ASM_REWRITE_TAC[ARITH_RULE `2 * SUC m = SUC(SUC(2 * m))`; ITER]];
            ALL_TAC] THEN
          SUBGOAL_THEN `(f:B->B) t = t` ASSUME_TAC THENL
           [SUBGOAL_THEN `ITER n (f:B->B) t = t` MP_TAC THENL
             [ASM_SIMP_TAC[]; ALL_TAC] THEN
            UNDISCH_TAC `ODD n` THEN REWRITE_TAC[ODD_EXISTS] THEN
            DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
            ASM_REWRITE_TAC[ITER];
            ALL_TAC] THEN
          SUBGOAL_THEN `t IN IMAGE (e:A->B) (ring_carrier k)` MP_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          REWRITE_TAC[IN_IMAGE] THEN
          DISCH_THEN(X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC) THEN
          SUBGOAL_THEN
           `ring_mul (k:A ring) (a0:A) a0 IN ring_carrier k /\
            ring_mul k (ring_matrix_trace k (Y0:A^2^2)) a0 IN ring_carrier k /\
            ring_sub k (ring_mul k a0 a0) (ring_mul k (ring_matrix_trace k Y0)
              a0)
            IN ring_carrier k`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC]
            THEN
          SUBGOAL_THEN
           `ring_add k (ring_sub k (ring_mul k a0 a0)
                          (ring_mul k (ring_matrix_trace k Y0) a0))
              (ring_matrix_det k (Y0:A^2^2)) = ring_0 k`
          ASSUME_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:A->B`]
              FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
            ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; ring_monomorphism] THEN
            DISCH_THEN MATCH_MP_TAC THEN
            ASM_SIMP_TAC[RING_ADD; RING_0] THEN
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
                          (ASSUME `ring_homomorphism(k,l) (e:A->B)`);
                         MATCH_MP RING_HOMOMORPHISM_SUB
                          (ASSUME `ring_homomorphism(k,l) (e:A->B)`);
                         MATCH_MP RING_HOMOMORPHISM_MUL
                          (ASSUME `ring_homomorphism(k,l) (e:A->B)`);
                         MATCH_MP RING_HOMOMORPHISM_0
                          (ASSUME `ring_homomorphism(k,l) (e:A->B)`)] THEN
            SUBST1_TAC(SYM(ASSUME `t = (e:A->B) a0`)) THEN
            FIRST_ASSUM ACCEPT_TAC;
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `Y0:A^2^2`; `a0:A`]
            RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(X_CHOOSE_THEN `w:A^2` STRIP_ASSUME_TAC) THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`a0:A`; `w:A^2`]) THEN
          ASM_REWRITE_TAC[]) in
      prove
       (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B) (n:num) (Y:B^2^2).
              DVR R /\ ring_irreducible R p /\
              DVR R' /\ ring_irreducible R' (j' p) /\
              FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p})))
                /\
              CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
              CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n
                /\
              ring_homomorphism(R,R') j' /\ ring_homomorphism(R',R') s' /\
              (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
              (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
              (!x. x IN ring_carrier R' /\ s' x = x
                   ==> x IN IMAGE j' (ring_carrier R)) /\
              ODD n /\ ring_matrix R Y /\
              (!(t:B->bool) (v:(B->bool)^2).
                  t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                  ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                  ring_matrix_vector_mul (quotient_ring R (ideal_generated R
                    {p}))
                    (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v
                      =
                  (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
                    t
                               (v$i))
                  ==> v = lambda i.
                            ring_0 (quotient_ring R (ideal_generated R {p})))
              ==> (!(t:D->bool) (v:(D->bool)^2).
                    t IN ring_carrier(quotient_ring R' (ideal_generated R' {j'
                      p})) /\
                    ring_vector (quotient_ring R' (ideal_generated R' {j' p})) v
                      /\
                    ring_matrix_vector_mul
                      (quotient_ring R' (ideal_generated R' {j' p}))
                    (ring_matrix_map (ring_coset R' (ideal_generated R' {j' p}))
                      (ring_matrix_map j' Y)) v =
                    (lambda i. ring_mul (quotient_ring R' (ideal_generated R'
                      {j' p}))
                      t (v$i))
                      ==> v = lambda i.
                        ring_0
                        (quotient_ring R' (ideal_generated R' {j' p})))`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
         [UNDISCH_TAC `ring_irreducible R (p:B)` THEN
           SIMP_TAC[ring_irreducible];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`]
          RESIDUE_RING_INDUCED_HOMOMORPHISMS) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:(B->bool)->(D->bool)`
         (X_CHOOSE_THEN `f:(D->bool)->(D->bool)` STRIP_ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                       `n:num`; `e:(B->bool)->(D->bool)`;
                         `f:(D->bool)->(D->bool)`]
          LATTICE_INTEGRAL_RESIDUE_GALOIS_ORDER) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                       `n:num`; `e:(B->bool)->(D->bool)`;
                         `f:(D->bool)->(D->bool)`]
          LATTICE_INTEGRAL_RESIDUE_GALOIS_FACTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `field(quotient_ring R (ideal_generated R {p:B})) /\
          field(quotient_ring R' (ideal_generated R' {(j':B->D) p}))`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC
           `field_extension(quotient_ring R (ideal_generated R {p:B}),
                            quotient_ring R' (ideal_generated R' {(j':B->D) p}))
                           (e:(B->bool)->(D->bool))` THEN
          SIMP_TAC[field_extension];
          ALL_TAC] THEN
        SUBGOAL_THEN `PID(R:B ring)` ASSUME_TAC THENL
         [UNDISCH_TAC `DVR(R:B ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
        MP_TAC(ISPECL [`R:B ring`; `p:B`] PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
          MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `p:B` THEN
          ASM_REWRITE_TAC[];
          STRIP_TAC] THEN
        MP_TAC(ISPECL [`quotient_ring R (ideal_generated R {p:B})`;
                       `quotient_ring R' (ideal_generated R' {(j':B->D) p})`;
                       `e:(B->bool)->(D->bool)`; `f:(D->bool)->(D->bool)`;
                         `n:num`;
                       `ring_matrix_map (ring_coset R (ideal_generated R {p:B}))
                          (Y:B^2^2)`] LFS_ODD_ANISOTROPIC_TRANSPORT) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
          EXISTS_TAC `R:B ring` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_matrix_map (ring_coset R' (ideal_generated R' {(j':B->D) p}))
            (ring_matrix_map j' (Y:B^2^2)) =
          ring_matrix_map (e:(B->bool)->(D->bool))
            (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y)`
        SUBST1_TAC THENL
         [MP_TAC(ISPECL [`R:B ring`;
            `\x:B. ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' x)`;
            `ring_coset R' (ideal_generated R' {(j':B->D) p})`; `j':B->D`;
            `Y:B^2^2`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
          MP_TAC(ISPECL [`R:B ring`;
            `\x:B. ring_coset R' (ideal_generated R' {(j':B->D) p}) (j' x)`;
            `e:(B->bool)->(D->bool)`; `ring_coset R (ideal_generated R {p:B})`;
            `Y:B^2^2`] RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
          BETA_TAC THEN ASM_SIMP_TAC[];
          DISCH_THEN ACCEPT_TAC]) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
       (j:A->C) (j':B->D) (n:num) (s:C->C) (s':D->D) (d:num) (c:B^2^2) (u:B)
       (Y:B^2^2) (e:C^2^2).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
            DVR R' /\ field_of_fractions (R',K') h' /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            ring_irreducible R' (j' p) /\
            FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p})))
              /\
            CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
            CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n /\
            lattice_integral_aut ((R',K'),h') (s,s') /\
            (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
            (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
            (!x. x IN ring_carrier R' /\ s' x = x
                 ==> x IN IMAGE j' (ring_carrier R)) /\
            c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
            ring_matrix R Y /\
            c = ring_matrix_add R (ring_matrix_scalar R u)
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y)
                    /\
            (!(t:B->bool) (v:(B->bool)^2).
                t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                  (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v =
                (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                             (v$i))
                ==> v = lambda i.
                          ring_0 (quotient_ring R (ideal_generated R {p}))) /\
            e IN group_carrier(general_linear_group K') /\
            sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n e =
            ring_matrix_map j (ring_matrix_map h c) /\
            ODD n
            ==> ?d0:D^2^2. d0 IN group_carrier(general_linear_group R') /\
                           ring_matrix_map h' d0 = e /\
                           sigma_norm_pow (general_linear_group R')
                             (ring_matrix_map s') n d0 = ring_matrix_map j' c`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC
       `c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
                 (Y:B^2^2))` THEN
      SUBGOAL_THEN
       `ring_homomorphism(R,R') (j':B->D) /\ ring_homomorphism(R',R') (s':D->D)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `lattice_integral_hom ((R,K),(h:B->A)) ((R',K'),(h':D->C))
                               ((j:A->C),(j':B->D))` THEN
        UNDISCH_TAC
         `lattice_integral_aut ((R',K'),(h':D->C)) ((s:C->C),(s':D->D))` THEN
        SIMP_TAC[lattice_integral_hom; lattice_integral_aut; ring_automorphism;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                     `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
        LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                     `n:num`] LATTICE_INTEGRAL_AUT_ITER_I) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                     `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                     `n:num`; `Y:B^2^2`] LFS_CARD_ODD_ANISOTROPIC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                     `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                     `d:num`; `n:num`; `c:B^2^2`; `u:B`; `Y:B^2^2`; `e:C^2^2`]
        SIGMA_NORM_POW_INTEGRAL_DESCENT_ODD) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `(j':B->D) p`
          THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]) in
  let LFS_CARD_EVEN_DESCENT =
    let LFS_EVEN_SPLIT_LIFT =
      let LFS_EVEN_QUADRATIC_ROOT =
        let LFS_QUADRATIC_POLY_EVAL = prove
         (`!(k0:A ring) (l:B ring) (h:A->B) (a:A) (b:A).
                field k0 /\ ring_homomorphism(k0,l) h /\
                a IN ring_carrier k0 /\ b IN ring_carrier k0
                ==> poly_add k0 (poly_pow k0 (poly_var k0 one) 2)
                     (poly_add k0 (poly_mul k0 (poly_const k0 (ring_neg k0 a))
                                               (poly_var k0 one))
                                  (poly_const k0 b)) IN
                    ring_carrier(poly_ring k0 (:1)) /\
                    poly_deg k0
                     (poly_add k0 (poly_pow k0 (poly_var k0 one) 2)
                       (poly_add k0 (poly_mul k0 (poly_const k0 (ring_neg k0 a))
                                                 (poly_var k0 one))
                                    (poly_const k0 b)):(1->num)->A) = 2 /\
                    !x. x IN ring_carrier l
                        ==> poly_eval l
                             (h o poly_add k0 (poly_pow k0 (poly_var k0 one) 2)
                                   (poly_add k0
                                     (poly_mul k0 (poly_const k0 (ring_neg k0
                                       a))
                                                  (poly_var k0 one))
                                     (poly_const k0 b))) x =
                            ring_add l (ring_pow l x 2)
                              (ring_add l (ring_mul l (ring_neg l (h a)) x) (h
                                b))`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
            ABBREV_TAC
             `Q = poly_add k0 (poly_pow k0 (poly_var k0 one) 2)
                    (poly_add k0 (poly_mul k0 (poly_const k0 (ring_neg k0 a))
                                              (poly_var k0 one))
                                 (poly_const k0 b)):(1->num)->A` THEN
            SUBGOAL_THEN
             `ring_polynomial k0 (poly_pow k0 (poly_var k0 one) 2:(1->num)->A)
               /\
              ring_polynomial k0 (poly_var k0 one:(1->num)->A) /\
              ring_polynomial k0 (poly_const k0 (ring_neg k0 a):(1->num)->A) /\
              ring_polynomial k0 (poly_const k0 b:(1->num)->A) /\
              ring_polynomial k0 (poly_mul k0 (poly_const k0 (ring_neg k0 a))
                                              (poly_var k0 one):(1->num)->A) /\
              ring_polynomial k0
               (poly_add k0 (poly_mul k0 (poly_const k0 (ring_neg k0 a))
                                         (poly_var k0 one))
                            (poly_const k0 b):(1->num)->A)`
            STRIP_ASSUME_TAC THENL
             [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_ADD;
                           RING_POLYNOMIAL_MUL; RING_POLYNOMIAL_VAR;
                           RING_POLYNOMIAL_CONST; RING_NEG];
              ALL_TAC] THEN
            SUBGOAL_THEN `ring_polynomial k0 (Q:(1->num)->A)` ASSUME_TAC THENL
             [EXPAND_TAC "Q" THEN MATCH_MP_TAC RING_POLYNOMIAL_ADD THEN
              ASM_REWRITE_TAC[];
              ALL_TAC] THEN
            (* degree 2, as in dickson.ml's
              ALGEBRAICALLY_CLOSED_FIELD_QUADRATIC_ROOT *)
            SUBGOAL_THEN
             `poly_deg k0 (poly_add k0 (poly_mul k0 (poly_const k0 (ring_neg k0
               a))
                                                    (poly_var k0 one))
                                       (poly_const k0 b):(1->num)->A) <= 1`
            ASSUME_TAC THENL
             [MATCH_MP_TAC LE_TRANS THEN
              EXISTS_TAC
               `MAX (poly_deg k0 (poly_mul k0 (poly_const k0 (ring_neg k0 a))
                                              (poly_var k0 one):(1->num)->A))
                    (poly_deg k0 (poly_const k0 b:(1->num)->A))` THEN
              CONJ_TAC THENL
               [MATCH_MP_TAC POLY_DEG_ADD_LE THEN ASM_REWRITE_TAC[];
                REWRITE_TAC[POLY_DEG_CONST; ARITH_RULE `MAX n 0 = n`] THEN
                MATCH_MP_TAC LE_TRANS THEN
                EXISTS_TAC `poly_deg k0 (poly_const k0 (ring_neg k0
                  a):(1->num)->A) +
                            poly_deg k0 (poly_var k0 one:(1->num)->A)` THEN
                CONJ_TAC THENL
                 [MATCH_MP_TAC POLY_DEG_MUL_LE THEN ASM_REWRITE_TAC[];
                  REWRITE_TAC[POLY_DEG_CONST; POLY_DEG_VAR] THEN ARITH_TAC]];
              ALL_TAC] THEN
            SUBGOAL_THEN
             `(Q:(1->num)->A) IN ring_carrier(poly_ring k0 (:1)) /\ poly_deg k0
               Q = 2`
            STRIP_ASSUME_TAC THENL
             [CONJ_TAC THENL [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]; ALL_TAC]
               THEN
              EXPAND_TAC "Q" THEN
              W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o lhand o snd)
                THEN
              ASM_SIMP_TAC[POLY_DEG_VAR_POW; FIELD_NONTRIVIAL] THEN
              ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
              REWRITE_TAC[MAX] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
              ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
              REWRITE_TAC[poly_eval] THEN
              MP_TAC(ISPECL [`k0:A ring`; `l:B ring`; `h:A->B`; `(\v:1. (x:B))`;
                             `Q:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
              ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
              FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
                check (fun th -> try fst(dest_var(rhs(concl th))) = "Q"
                                 with Failure _ -> false)) THEN
              ASM_SIMP_TAC[POLY_EXTEND_ADD; POLY_EXTEND_MUL; POLY_EXTEND_POW;
                           POLY_EXTEND_CONST; POLY_EXTEND_VAR; RING_NEG] THEN
              FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG
                th])) in
        prove
         (`!(k:A ring) (l:B ring) (e:A->B) (n:num) (t:A) (d:A).
                field_extension(k,l) e /\ FINITE(ring_carrier l) /\
                CARD(ring_carrier l) = CARD(ring_carrier k) EXP n /\ EVEN n /\
                t IN ring_carrier k /\ d IN ring_carrier k /\
                (!x. x IN ring_carrier k
                     ==> ~(ring_add k (ring_sub k (ring_mul k x x) (ring_mul k t
                       x))
                             d = ring_0 k))
                ==> ?r. r IN ring_carrier l /\
                        ring_add l (ring_sub l (ring_mul l r r) (ring_mul l (e
                          t) r))
                          (e d) = ring_0 l /\
                        ~(r IN IMAGE e (ring_carrier k))`,
          REPEAT STRIP_TAC THEN
          FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension])
            THEN
          FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)
            THEN
          MP_TAC(ISPECL [`e:A->B`; `k:A ring`; `l:B ring`; `n:num`]
            FINITE_FIELD_EXTENSION_CARD_EXP) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN `(e:A->B) t IN ring_carrier l /\ e d IN ring_carrier l`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `e:A->B`; `t:A`; `d:A`]
            LFS_QUADRATIC_POLY_EVAL) THEN
          MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `I:A->A`; `t:A`; `d:A`]
            LFS_QUADRATIC_POLY_EVAL) THEN
          ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_O_ID; I_THM] THEN
          ABBREV_TAC
           `Q = poly_add k (poly_pow k (poly_var k one) 2)
                  (poly_add k (poly_mul k (poly_const k (ring_neg k t))
                                          (poly_var k one))
                              (poly_const k d)):(1->num)->A` THEN
          DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ek"))) THEN
          DISCH_THEN(LABEL_TAC "el" o CONJUNCT2 o CONJUNCT2) THEN
          SUBGOAL_THEN `!x:A. x IN ring_carrier k ==> ~(poly_eval k Q x = ring_0
            k)`
          ASSUME_TAC THENL
           [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
            USE_THEN "ek" (fun th -> ASM_SIMP_TAC[th]) THEN
            ASM_SIMP_TAC[RING_RULE
             `ring_add r (ring_pow r x 2) (ring_add r (ring_mul r (ring_neg r t)
               x) d) =
              ring_add r (ring_sub r (ring_mul r x x) (ring_mul r t x)) (d:A)`]
                THEN
            ASM_MESON_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `?r:B. r IN ring_carrier l /\ poly_eval l ((e:A->B) o Q) r = ring_0
             l`
          STRIP_ASSUME_TAC THENL
           [MATCH_MP_TAC FINITE_FIELD_IRREDUCIBLE_ROOT_EXISTS THEN
            EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
             [MATCH_MP_TAC POLY_DEG_2_IRREDUCIBLE THEN ASM_REWRITE_TAC[];
              ASM_MESON_TAC[EVEN_EXISTS; DIVIDES_RMUL; DIVIDES_LMUL;
                DIVIDES_REFL]];
            ALL_TAC] THEN
          EXISTS_TAC `r:B` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [UNDISCH_TAC `poly_eval l ((e:A->B) o Q) r = ring_0 l` THEN
            USE_THEN "el" (fun th -> ASM_SIMP_TAC[th]) THEN
            ASM_SIMP_TAC[RING_RULE
             `ring_add r (ring_pow r x 2) (ring_add r (ring_mul r (ring_neg r t)
               x) d) =
              ring_add r (ring_sub r (ring_mul r x x) (ring_mul r t x)) (d:B)`];
            REWRITE_TAC[IN_IMAGE] THEN
            DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
            UNDISCH_TAC `poly_eval l ((e:A->B) o Q) r = ring_0 l` THEN
            ASM_REWRITE_TAC[] THEN
            MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `x:A`; `e:A->B`;
              `Q:(1->num)->A`]
              POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
            ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC
              THEN
            UNDISCH_TAC
             `!x:A. x IN ring_carrier k ==> ~(poly_eval k Q x = ring_0 k)` THEN
            REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `x:A` THEN
            ASM_REWRITE_TAC[] THEN
            FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
              GEN_REWRITE_RULE I [ring_monomorphism]) THEN
            ASM_SIMP_TAC[POLY_EVAL; RING_0] THEN
            ASM_SMT_TAC[RING_HOMOMORPHISM_0]]) in
      prove
       (`!(R:B ring) (R':D ring) (j':B->D) (s':D->D) (p:B)
          (e:(B->bool)->(D->bool)) (f:(D->bool)->(D->bool)) (n:num) (Yg:B^2^2).
              PID R' /\ ring_irreducible R' (j' p) /\
              (!x. x IN ring_carrier R' /\
                   ~(ring_coset R' (ideal_generated R' {j' p}) x =
                     ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
                   ==> ring_unit R' x) /\
              ring_homomorphism(R,R') j' /\
              (!x. x IN ring_carrier R' ==> s' x IN ring_carrier R') /\
              field_extension(quotient_ring R (ideal_generated R {p}),
                              quotient_ring R' (ideal_generated R' {j' p})) e /\
              FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p})))
                /\
              CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
              CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n
                /\
              EVEN n /\
              (!r. r IN ring_carrier R
                   ==> e(ring_coset R (ideal_generated R {p}) r) =
                       ring_coset R' (ideal_generated R' {j' p}) (j' r)) /\
              (!r. r IN ring_carrier R'
                   ==> f(ring_coset R' (ideal_generated R' {j' p}) r) =
                       ring_coset R' (ideal_generated R' {j' p}) (s' r)) /\
              (!a. a IN ring_carrier(quotient_ring R' (ideal_generated R' {j'
                p})) /\
                   f a = a
                   ==> a IN IMAGE e (ring_carrier
                                       (quotient_ring R (ideal_generated R
                                         {p})))) /\
              ring_matrix R Yg /\
              (!(t:B->bool) (v:(B->bool)^2).
                  t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                  ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                  ring_matrix_vector_mul (quotient_ring R (ideal_generated R
                    {p}))
                    (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg)
                      v =
                  (lambda i. ring_mul (quotient_ring R (ideal_generated R {p}))
                    t
                               (v$i))
                  ==> v = lambda i.
                            ring_0 (quotient_ring R (ideal_generated R {p})))
              ==> ?s. s IN ring_carrier R' /\
                      ring_divides R' (j' p)
                       (ring_add R'
                         (ring_sub R' (ring_mul R' s s)
                           (ring_mul R'
                             (ring_matrix_trace R' (ring_matrix_map j' Yg)) s))
                         (ring_matrix_det R' (ring_matrix_map j' Yg))) /\
                      ~ring_divides R' (j' p) (ring_sub R' s (s' s))`,
        REPEAT GEN_TAC THEN
        INTRO_TAC "pid irr ucr hj hs fe fin card ev edef fdef hfix my an" THEN
        MP_TAC(ISPECL [`R':D ring`; `(j':B->D) p`]
          PID_IRREDUCIBLE_RESIDUE_FIELD) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        SUBGOAL_THEN
         `ring_homomorphism(R:B ring,quotient_ring R (ideal_generated R {p}))
            (ring_coset R (ideal_generated R {p}))`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET;
           RING_IDEAL_IDEAL_GENERATED];
          ALL_TAC] THEN
        USE_THEN "fe" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension])
          THEN
        MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2 (ASSUME
         `ring_homomorphism(R:B ring,quotient_ring R (ideal_generated R {p}))
            (ring_coset R (ideal_generated R {p}))`)) THEN
        DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        MP_TAC(MATCH_MP RING_MATRIX_MAP_HOMOMORPHISM_RULES_2 (ASSUME
         `ring_homomorphism(R:B ring,R':D ring) j'`)) THEN
        DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        SUBGOAL_THEN
         `ring_matrix (quotient_ring (R:B ring) (ideal_generated R {p}))
            (ring_matrix_map (ring_coset R (ideal_generated R {p})) (Yg:B^2^2))`
        ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `!x y. x IN ring_carrier R' /\ y IN ring_carrier R'
                ==> ring_coset R' (ideal_generated R' {(j':B->D) p})
                      (ring_add R' x y) =
                    ring_add (quotient_ring R' (ideal_generated R' {j' p}))
                     (ring_coset R' (ideal_generated R' {j' p}) x)
                     (ring_coset R' (ideal_generated R' {j' p}) y) /\
                    ring_coset R' (ideal_generated R' {j' p}) (ring_sub R' x y)
                      =
                    ring_sub (quotient_ring R' (ideal_generated R' {j' p}))
                     (ring_coset R' (ideal_generated R' {j' p}) x)
                     (ring_coset R' (ideal_generated R' {j' p}) y) /\
                    ring_coset R' (ideal_generated R' {j' p}) (ring_mul R' x y)
                      =
                    ring_mul (quotient_ring R' (ideal_generated R' {j' p}))
                     (ring_coset R' (ideal_generated R' {j' p}) x)
                     (ring_coset R' (ideal_generated R' {j' p}) y)`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB;
                        RING_HOMOMORPHISM_MUL];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`quotient_ring (R:B ring) (ideal_generated R {p})`;
          `quotient_ring (R':D ring) (ideal_generated R' {(j':B->D) p})`;
          `e:(B->bool)->(D->bool)`; `n:num`;
          `ring_matrix_trace (quotient_ring (R:B ring) (ideal_generated R {p}))
             (ring_matrix_map (ring_coset R (ideal_generated R {p}))
               (Yg:B^2^2))`;
          `ring_matrix_det (quotient_ring (R:B ring) (ideal_generated R {p}))
             (ring_matrix_map (ring_coset R (ideal_generated R {p}))
               (Yg:B^2^2))`]
         LFS_EVEN_QUADRATIC_ROOT) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET] THEN
          X_GEN_TAC `x:B->bool` THEN DISCH_TAC THEN
          MP_TAC(ISPECL
           [`quotient_ring (R:B ring) (ideal_generated R {p})`;
            `ring_matrix_map (ring_coset (R:B ring) (ideal_generated R {p}))
               (Yg:B^2^2)`; `x:B->bool`] RING_MAT2_EIGENVECTOR_CHARPOLY) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          DISCH_THEN(X_CHOOSE_THEN `w:(B->bool)^2` STRIP_ASSUME_TAC) THEN
          REMOVE_THEN "an" (MP_TAC o SPECL [`x:B->bool`; `w:(B->bool)^2`]) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `r:D->bool` (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "nim")))) THEN
        SUBGOAL_THEN
         `(e:(B->bool)->(D->bool))
            (ring_matrix_trace (quotient_ring R (ideal_generated R {p}))
              (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg)) =
          ring_coset R' (ideal_generated R' {(j':B->D) p})
            (ring_matrix_trace R' (ring_matrix_map j' (Yg:B^2^2))) /\
          e (ring_matrix_det (quotient_ring R (ideal_generated R {p}))
              (ring_matrix_map (ring_coset R (ideal_generated R {p})) Yg)) =
          ring_coset R' (ideal_generated R' {j' p})
            (ring_matrix_det R' (ring_matrix_map j' (Yg:B^2^2)))`
        (fun th -> REWRITE_TAC[th]) THENL
         [ASM_SIMP_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET]; ALL_TAC]
           THEN
        SUBGOAL_THEN
         `?s:D. s IN ring_carrier R' /\
                ring_coset R' (ideal_generated R' {(j':B->D) p}) s = r`
        (X_CHOOSE_THEN `s:D` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)))
        THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        DISCH_THEN(LABEL_TAC "qz") THEN EXISTS_TAC `s:D` THEN ASM_REWRITE_TAC[]
          THEN
        CONJ_TAC THENL
         [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `ring_divides:D ring->D->D->bool`)) (concl th)))
              THEN
          ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL; RING_MATRIX_TRACE_CARRIER;
                       RING_MATRIX_DET] THEN
          REMOVE_THEN "qz" MP_TAC THEN
          ASM_SIMP_TAC[RING_MATRIX_TRACE_CARRIER; RING_MATRIX_DET];
          DISCH_TAC THEN REMOVE_THEN "nim" MP_TAC THEN REWRITE_TAC[] THEN
          USE_THEN "hfix" MATCH_MP_TAC THEN CONJ_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          USE_THEN "fdef" (fun th -> ASM_SIMP_TAC[th]) THEN
          CONV_TAC SYM_CONV THEN
          ASM_SIMP_TAC[RING_COSET_IDEAL_GENERATED_SING_EQ]]) in
    prove
     (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
       (j:A->C) (j':B->D) (n:num) (s:C->C) (s':D->D) (d:num) (c:B^2^2) (u:B)
       (Y:B^2^2) (e:C^2^2).
            DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
            DVR R' /\ field_of_fractions (R',K') h' /\
            lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
            ring_irreducible R' (j' p) /\
            FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p})))
              /\
            CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
            CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n /\
            lattice_integral_aut ((R',K'),h') (s,s') /\
            (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
            (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
            (!x. x IN ring_carrier R' /\ s' x = x
                 ==> x IN IMAGE j' (ring_carrier R)) /\
            c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
            ring_matrix R Y /\
            c = ring_matrix_add R (ring_matrix_scalar R u)
                  (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y)
                    /\
            (!(t:B->bool) (v:(B->bool)^2).
                t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
                ring_vector (quotient_ring R (ideal_generated R {p})) v /\
                ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                  (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v =
                (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                             (v$i))
                ==> v = lambda i.
                          ring_0 (quotient_ring R (ideal_generated R {p}))) /\
            e IN group_carrier(general_linear_group K') /\
            sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n e =
            ring_matrix_map j (ring_matrix_map h c) /\
            EVEN n
            ==> ?d0:D^2^2. d0 IN group_carrier(general_linear_group R') /\
                           twisted_unit_orbital_count (R',K') h' e s =
                           twisted_unit_orbital_count (R',K') h'
                             (ring_matrix_map h' d0) s /\
                           sigma_norm_pow (general_linear_group R')
                             (ring_matrix_map s') n d0 = ring_matrix_map j' c`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC
       `c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
                 (Y:B^2^2))` THEN
      SUBGOAL_THEN
       `ring_homomorphism(R,R') (j':B->D) /\ ring_homomorphism(R',R') (s':D->D)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `lattice_integral_hom ((R,K),(h:B->A)) ((R',K'),(h':D->C))
                               ((j:A->C),(j':B->D))` THEN
        UNDISCH_TAC
         `lattice_integral_aut ((R',K'),(h':D->C)) ((s:C->C),(s':D->D))` THEN
        SIMP_TAC[lattice_integral_hom; lattice_integral_aut; ring_automorphism;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                     `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
        LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                     `n:num`] LATTICE_INTEGRAL_AUT_ITER_I) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                     `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_irreducible R (p:B)` THEN SIMP_TAC[ring_irreducible];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`]
        RESIDUE_RING_INDUCED_HOMOMORPHISMS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `er:(B->bool)->(D->bool)`
       (X_CHOOSE_THEN `fr:(D->bool)->(D->bool)` STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                     `n:num`; `er:(B->bool)->(D->bool)`;
                     `fr:(D->bool)->(D->bool)`]
                       LATTICE_INTEGRAL_RESIDUE_GALOIS_ORDER) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                     `n:num`; `er:(B->bool)->(D->bool)`;
                     `fr:(D->bool)->(D->bool)`]
                       LATTICE_INTEGRAL_RESIDUE_GALOIS_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `PID(R':D ring)` ASSUME_TAC THENL
       [UNDISCH_TAC `DVR(R':D ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier R' ==> (s':D->D) x IN ring_carrier R'`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(R',R') (s':D->D)` THEN
        SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                     `er:(B->bool)->(D->bool)`; `fr:(D->bool)->(D->bool)`;
                     `n:num`; `Y:B^2^2`] LFS_EVEN_SPLIT_LIFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `(j':B->D) p`
          THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                     `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                     `d:num`; `n:num`; `c:B^2^2`; `u:B`; `Y:B^2^2`; `e:C^2^2`]
        SIGMA_NORM_POW_INTEGRAL_DESCENT_EVEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN
        FIRST [EXISTS_TAC `p:B`; EXISTS_TAC `(j':B->D) p`] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC]) in
  prove
   (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
     (j:A->C) (j':B->D) (n:num) (s:C->C) (s':D->D) (d:num) (c:B^2^2) (u:B)
     (Y:B^2^2) (e:C^2^2).
          DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
          DVR R' /\ field_of_fractions (R',K') h' /\
          lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
          ring_irreducible R' (j' p) /\
          FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) /\
          CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
          CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n /\
          lattice_integral_aut ((R',K'),h') (s,s') /\
          (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
          (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
          (!x. x IN ring_carrier R' /\ s' x = x
               ==> x IN IMAGE j' (ring_carrier R)) /\
          c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
          ring_matrix R Y /\
          c = ring_matrix_add R (ring_matrix_scalar R u)
                (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y) /\
          (!(t:B->bool) (v:(B->bool)^2).
              t IN ring_carrier(quotient_ring R (ideal_generated R {p})) /\
              ring_vector (quotient_ring R (ideal_generated R {p})) v /\
              ring_matrix_vector_mul (quotient_ring R (ideal_generated R {p}))
                (ring_matrix_map (ring_coset R (ideal_generated R {p})) Y) v =
              (lambda i. ring_mul (quotient_ring R (ideal_generated R {p})) t
                           (v$i))
              ==> v = lambda i.
                        ring_0 (quotient_ring R (ideal_generated R {p}))) /\
          e IN group_carrier(general_linear_group K') /\
          sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n e =
          ring_matrix_map j (ring_matrix_map h c)
          ==> twisted_unit_orbital_count (R',K') h' e s =
              unit_orbital_count (R,K) h (ring_matrix_map h c)`,

    REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `c = ring_matrix_add R (ring_matrix_scalar R u)
            (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
               (Y:B^2^2))` THEN
    SUBGOAL_THEN
     `ring_homomorphism(R,R') (j':B->D) /\ ring_homomorphism(R',R') (s':D->D)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `lattice_integral_hom ((R,K),(h:B->A)) ((R',K'),(h':D->C))
                             ((j:A->C),(j':B->D))` THEN
      UNDISCH_TAC
       `lattice_integral_aut ((R',K'),(h':D->C)) ((s:C->C),(s':D->D))` THEN
      SIMP_TAC[lattice_integral_hom; lattice_integral_aut; ring_automorphism;
               RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
      LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                   `n:num`] LATTICE_INTEGRAL_AUT_ITER_I) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `p:B`]
      LATTICE_INTEGRAL_HOM_DVR_DESCENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                   `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `er:(B->bool)->(D->bool)`
       (X_CHOOSE_THEN `fr:(D->bool)->(D->bool)` STRIP_ASSUME_TAC))) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `?d0:D^2^2. d0 IN group_carrier(general_linear_group (R':D ring)) /\
                 twisted_unit_orbital_count (R',K') (h':D->C) (e:C^2^2)
                   (s:C->C) =
                 twisted_unit_orbital_count (R',K') h'
                   (ring_matrix_map h' d0) s /\
                 sigma_norm_pow (general_linear_group R')
                   (ring_matrix_map (s':D->D)) n d0 =
                 ring_matrix_map (j':B->D) (c:B^2^2)`
    STRIP_ASSUME_TAC THENL
     [DISJ_CASES_TAC(SPEC `n:num` EVEN_OR_ODD) THENL
       [MP_TAC(ISPECL
                  [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `n:num`;
                   `s:C->C`; `s':D->D`; `d:num`; `c:B^2^2`; `u:B`;
                   `Y:B^2^2`; `e:C^2^2`]
          LFS_CARD_EVEN_DESCENT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
        MP_TAC(ISPECL
                  [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `R':D ring`;
                   `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `n:num`;
                   `s:C->C`; `s':D->D`; `d:num`; `c:B^2^2`; `u:B`;
                   `Y:B^2^2`; `e:C^2^2`]
          LFS_CARD_ODD_DESCENT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `d0:D^2^2` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `d0:D^2^2` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_CASES_TAC `(d:num) = 0` THENL
     [MP_TAC(ISPECL
                  [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                   `er:(B->bool)->(D->bool)`; `fr:(D->bool)->(D->bool)`;
                   `d:num`; `n:num`; `c:B^2^2`; `u:B`; `Y:B^2^2`;
                   `d0:D^2^2`]
        TWISTED_UNIT_ORBITAL_COUNT_DEPTH_ZERO);
      SUBGOAL_THEN `0 < (d:num)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[LT_NZ]; ALL_TAC] THEN
      MP_TAC(ISPECL
                  [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                   `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                   `er:(B->bool)->(D->bool)`; `fr:(D->bool)->(D->bool)`;
                   `d:num`; `n:num`; `c:B^2^2`; `u:B`; `Y:B^2^2`;
                   `d0:D^2^2`]
        TWISTED_UNIT_ORBITAL_COUNT_POSITIVE_DEPTH)] THEN
    (ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN EXISTS_TAC `(j':B->D) p`
        THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC]));;

(* The twisted unit orbital count for an Eisenstein matrix. *)
let TWISTED_UNIT_ORBITAL_COUNT_EISENSTEIN = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (R':D ring) (K':C ring) (h':D->C)
   (j:A->C) (j':B->D) (n:num) (s:C->C) (s':D->D) (d:num) (c:B^2^2) (u:B)
   (Y:B^2^2) (w:B) (e:C^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        DVR R' /\ field_of_fractions (R',K') h' /\
        lattice_integral_hom ((R,K),h) ((R',K'),h') (j,j') /\
        ring_irreducible R' (j' p) /\
        FINITE(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) /\
        CARD(ring_carrier(quotient_ring R' (ideal_generated R' {j' p}))) =
        CARD(ring_carrier(quotient_ring R (ideal_generated R {p}))) EXP n /\
        lattice_integral_aut ((R',K'),h') (s,s') /\
        (!r. r IN ring_carrier R ==> s'(j' r) = j' r) /\
        (!x. x IN ring_carrier R' ==> ITER n s' x = x) /\
        (!x. x IN ring_carrier R' /\ s' x = x
             ==> x IN IMAGE j' (ring_carrier R)) /\
        c IN group_carrier(general_linear_group R) /\ ring_unit R u /\
        ring_matrix R Y /\
        c = ring_matrix_add R (ring_matrix_scalar R u)
              (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d)) Y) /\
        ring_unit R w /\ ring_matrix_det R Y = ring_mul R p w /\
        ring_divides R p (ring_matrix_trace R Y) /\
        e IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n e =
        ring_matrix_map j (ring_matrix_map h c)
        ==> twisted_unit_orbital_count (R',K') h' e s =
            unit_orbital_count (R,K) h (ring_matrix_map h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `c = ring_matrix_add R (ring_matrix_scalar R u)
          (ring_matrix_mul R (ring_matrix_scalar R (ring_pow R p d))
             (Y:B^2^2))` THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,R') (j':B->D) /\ ring_homomorphism(R',R') (s':D->D)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `lattice_integral_hom ((R,K),(h:B->A)) ((R',K'),(h':D->C))
                           ((j:A->C),(j':B->D))` THEN
    UNDISCH_TAC
     `lattice_integral_aut ((R',K'),(h':D->C)) ((s:C->C),(s':D->D))` THEN
    SIMP_TAC[lattice_integral_hom; lattice_integral_aut; ring_automorphism;
             RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
    LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                 `n:num`] LATTICE_INTEGRAL_AUT_ITER_I) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`; `p:B`]
    LATTICE_INTEGRAL_HOM_DVR_DESCENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `n:num`] LATTICE_INTEGRAL_RESIDUE_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `er:(B->bool)->(D->bool)`
     (X_CHOOSE_THEN `fr:(D->bool)->(D->bool)` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(LABEL_TAC "ce" o SYM) THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible R (p:B)` THEN
    MESON_TAC[RING_IRREDUCIBLE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R',K') (h':D->C)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (R',K') (h':D->C)` THEN
    MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM;
              RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:D. x IN ring_carrier R' /\
          ~(ring_coset R' (ideal_generated R' {(j':B->D) p}) x =
            ring_0 (quotient_ring R' (ideal_generated R' {j' p})))
          ==> ring_unit R' x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DVR_RESIDUE_NONZERO_IMP_UNIT THEN
    EXISTS_TAC `(j':B->D) p` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                 `d:num`; `n:num`; `c:B^2^2`; `u:B`; `Y:B^2^2`; `w:B`;
                 `e:C^2^2`] SIGMA_NORM_POW_INTEGRAL_DESCENT_EISENSTEIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `d0:D^2^2` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `s':D->D`; `p:B`;
                 `d:num`; `n:num`; `fr:(D->bool)->(D->bool)`; `c:B^2^2`;
                 `u:B`; `Y:B^2^2`; `w:B`; `d0:D^2^2`]
    LFS_EISENSTEIN_CONJ_PENCIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:D^2^2` (X_CHOOSE_THEN `dl:D^2^2`
    (X_CHOOSE_THEN `lam1:D` (X_CHOOSE_THEN `bt1:D`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cj")
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 (LABEL_TAC "pen") ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN
   `ring_matrix R' (ring_matrix_map (j':B->D) (Y:B^2^2)) /\
    (j':B->D) u IN ring_carrier R'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `R:B ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `R:B ring` THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_add R' (ring_matrix_scalar R' ((j':B->D) u))
      (ring_matrix_mul R' (ring_matrix_scalar R' (ring_pow R' (j' p) d))
         (ring_matrix_map j' (Y:B^2^2))) =
    ring_matrix_map j' (c:B^2^2)`
  (LABEL_TAC "nf") THENL
   [USE_THEN "ce" (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC UOC_MAP_DEPTH_FORM THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j':B->D) (c:B^2^2) IN
    group_carrier(general_linear_group R')`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `R':D ring`; `j':B->D`; `c:B^2^2`]
      RING_MATRIX_MAP_GENERAL_LINEAR_GROUP_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fixed_vertex_set (R',K') (h':D->C)
      (ring_matrix_map h' (ring_matrix_map (j':B->D) (c:B^2^2))) SUBSET
    fixed_vertex_set (R',K') h' (ring_matrix_map h' (dl:D^2^2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `v:(C^2->bool)->bool` THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(CONJUNCT1(REWRITE_RULE[IN_FIXED_VERTEX_SET] th))) THEN
    REWRITE_TAC[IN_LATTICE_VERTICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:C^2->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "nf" (SUBST1_TAC o SYM) THEN
    USE_THEN "pen" (SUBST1_TAC o SYM) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
                   `(j':B->D) u`; `ring_matrix_map (j':B->D) (Y:B^2^2)`;
                   `d:num`; `lam1:D`; `bt1:D`; `M:C^2->bool`]
      LFS_FIXED_VERTEX_PENCIL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`;
                 `n:num`; `c:B^2^2`; `dl:D^2^2`]
    TWISTED_FIXED_VERTEX_SET_EQ_IMAGE_BASE_CHANGE_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`;
                 `h':D->C`; `j:A->C`; `j':B->D`;
                 `ring_matrix_map (h':D->C) (dl:D^2^2)`; `s:C->C`;
                 `ring_matrix_map (h:B->A) (c:B^2^2)`]
    TWISTED_UNIT_ORBITAL_COUNT_EQ_OF_IMAGE_BASE_CHANGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`;
                 `P:D^2^2`; `d0:D^2^2`]
    TWISTED_UNIT_ORBITAL_COUNT_MAP_SIGMA_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "cj" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;
