(* ========================================================================= *)
(* Double cosets and the places over j = 0, 1728 and infinity of the         *)
(* q-expansion function field of a group G above Gamma_1(M) over an          *)
(* algebraically closed field k that is algebraic over the rationals: if     *)
(* the field has degree the index of G with -1 over k(j), then the double    *)
(* cosets of G and the powers of ST, of S, and of T with -1, are at most as  *)
(* many as its places over j = 0, over j = 1728 and at the poles of j.       *)
(*                                                                           *)
(* The field of modular functions of level M over the complex numbers is     *)
(* Galois over C(j) with group the image of SL2(Z)                           *)
(* (LEVEL_N_ACTION_GALOIS_GROUP). The place of the point i is kept by S, the *)
(* place of the point rho by ST and the place of the cusp by T; the order    *)
(* of j - 1728, of j, of 1/j there is at most 2, 3, M, and that order is the *)
(* number of elements of the decomposition group, so the decomposition       *)
(* groups are the images of the powers of S, of ST, of T                     *)
(* (LEVEL_N_DECOMPOSITION_1728, _ZERO, _INFINITY). The function field of G   *)
(* over k embeds in the field of level M; its compositum with the complex    *)
(* numbers has at least the degree of the field over k(j), so by the degree  *)
(* condition it is the fixed field of the image of G, and an element of      *)
(* SL2(Z) that acts trivially on it lies in G up to sign                     *)
(* (LEVEL_N_COMPOSITUM_FIXERS). The count of CURVE_DOUBLE_COSETS_LE_PLACES_  *)
(* OVER then bounds the double cosets by the places of the compositum, and   *)
(* these are at most as many as the places of the field over k.              *)
(*                                                                           *)
(*   GROUP_HOMOMORPHISM_POWERS_EXHAUST   a finite set with at most n         *)
(*       elements that holds the images of n powers of x, none of them the   *)
(*       identity but the first, consists of these images.                   *)
(*   SUBFIELD_GENERATED_INSERT_RING_INV   k(1/t) = k(t).                     *)
(*   CURVE_GALOIS_COVER_ORD_EQ   in a Galois cover of the t-line all places  *)
(*       over t = c have the same order of t - c.                            *)
(*   CURVE_GALOIS_COVER_STABILIZER_POWERS   the decomposition group of a     *)
(*       place over t = c that is kept by sg x and has order at most n is    *)
(*       the set of the images of the first n powers of x.                   *)
(*   CURVE_ORD_POS_NEG_FINITE   finitely many zeros and poles.               *)
(*   SL2Z_SUBGROUP_PLUS_MINUS, SL2Z_IMAGE_CARD_LE_INDEX_MUL   the group G    *)
(*       with -1, and the count of the image of SL2(Z) by its cosets.        *)
(*   NATCARD_DOUBLE_COSET_LE_CARD_FIBRES_OF_FINRANK_EQ_INDEX   the main      *)
(*       statement.                                                          *)
(* ========================================================================= *)

let mg_ram_qbar_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_cpx_ram.ml";;
prioritize_complex();; prioritize_int();;
prioritize_real();; prioritize_num();;
needs "FLT/curvecovers.ml";;
needs "FLT/mg_ram_count.ml";;
type_invention_error := true;;

let mg_ram_qbar_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A finite set D with at most n elements that holds sg(x^i) for i < n,      *)
(* where sg(x^i) is not the identity for 0 < i < n, is the set of these n    *)
(* elements.                                                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_POWERS_EXHAUST = prove
 (`!(G:A group) (H:B group) sg x n D.
        group_homomorphism (G,H) sg /\ x IN group_carrier G /\
        FINITE D /\ CARD D <= n /\
        (!i. i < n ==> sg (group_pow G x i) IN D) /\
        (!i. 0 < i /\ i < n ==> ~(sg (group_pow G x i) = group_id H))
        ==> !s. s IN D ==> ?i. i < n /\ s = sg (group_pow G x i)`,
  REPEAT GEN_TAC THEN INTRO_TAC "hom xin fin card ind nid" THEN
  SUBGOAL_THEN `!i. (sg:A->B) (group_pow G x i) IN group_carrier H`
  (LABEL_TAC "car") THENL
   [GEN_TAC THEN
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i d. 0 < d /\ i + d < n
          ==> ~((sg:A->B) (group_pow G x (i + d)) = sg (group_pow G x i))`
  (LABEL_TAC "sep") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "nid" (MP_TAC o SPEC `d:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i + d < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_RID_UNIQUE THEN
    EXISTS_TAC `(sg:A->B) (group_pow G x i)` THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hom" (MP_TAC o SPECL
      [`group_pow G (x:A) i`; `group_pow G (x:A) d`] o
      last o CONJUNCTS o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < n /\ j < n /\
          (sg:A->B) (group_pow G x i) = sg (group_pow G x j)
          ==> i = j`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ARITH_RULE `~(i < j) /\ ~(j < i) ==> i = j`) THEN
    CONJ_TAC THEN DISCH_TAC THENL
     [REMOVE_THEN "sep" (MP_TAC o SPECL [`i:num`; `j - i:num`]);
      REMOVE_THEN "sep" (MP_TAC o SPECL [`j:num`; `i - j:num`])] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < j ==> i + (j - i) = j`;
                 ARITH_RULE `i < j ==> 0 < j - i`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\i. (sg:A->B) (group_pow G x i)) {i | i < n} = D`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      MP_TAC(ISPECL [`\i. (sg:A->B) (group_pow G x i)`; `{i:num | i < n}`]
        CARD_IMAGE_INJ) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL
       [USE_THEN "inj" ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]];
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The field generated by 1/t over a set is the field generated by t.        *)
(* ------------------------------------------------------------------------- *)

let SUBFIELD_GENERATED_INSERT_RING_INV = prove
 (`!(l:A ring) t s.
        field l /\ t IN ring_carrier l /\ s SUBSET ring_carrier l
        ==> subfield_generated l (ring_inv l t INSERT s) =
            subfield_generated l (t INSERT s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
  ASM_REWRITE_TAC[INSERT_SUBSET] THEN
  SUBGOAL_THEN
   `!u. s SUBSET ring_carrier(subfield_generated l ((u:A) INSERT s))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT];
    SUBGOAL_THEN `t = ring_inv l (ring_inv l (t:A))`
     (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[RING_INV_INV_EQ] THEN
      ASM_MESON_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_INV_IN_SUBFIELD_GENERATED THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_INSERT; RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* In a Galois cover of the t-line over an algebraically closed field all    *)
(* places over t = c have the same order of t - c: any two of them are       *)
(* related by an automorphism over k(t), and orders are multiplied by the    *)
(* ramification index.                                                       *)
(* ------------------------------------------------------------------------- *)

let INT_LE_NUM_MULTIPLE = prove
 (`!e (x:int). 0 < e /\ &0 < x ==> x <= &e * x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&e - &1:int`; `x:int`] INT_LE_MUL) THEN ANTS_TAC THENL
   [UNDISCH_TAC `0 < e` THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
    UNDISCH_TAC `&0 < x:int` THEN INT_ARITH_TAC;
    INT_ARITH_TAC]);;

let CURVE_GALOIS_COVER_ORD_EQ = prove
 (`!k m (hm:A->C) t c W W'.
        algebraically_closed_field k /\ field_extension (k,m) hm /\
        t IN ring_carrier m /\ c IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        curve_place (k,m) hm W /\
        &0 < curve_ord m W (ring_sub m t (hm c)) /\
        curve_place (k,m) hm W' /\
        &0 < curve_ord m W' (ring_sub m t (hm c))
        ==> curve_ord m W' (ring_sub m t (hm c)) =
            curve_ord m W (ring_sub m t (hm c))`,
  REPEAT GEN_TAC THEN INTRO_TAC "kac ext tm ck fin gal pW oW pW' oW'" THEN
  SUBGOAL_THEN
   `!U U'. curve_place (k,m) (hm:A->C) U /\
           &0 < curve_ord m U (ring_sub m t (hm c)) /\
           curve_place (k,m) hm U' /\
           &0 < curve_ord m U' (ring_sub m t (hm c))
           ==> curve_ord m U' (ring_sub m t (hm c)) <=
               curve_ord m U (ring_sub m t (hm c))`
  (LABEL_TAC "le") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:C ring`; `m:C ring`; `hm:A->C`; `hm:A->C`; `t:C`;
      `t:C`; `c:A`; `I:C->C`; `U:C->bool`; `U':C->bool`]
     CURVE_GALOIS_RESTRICT_SURJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `em:C->C` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:C ring`; `m:C ring`; `hm:A->C`; `hm:A->C`; `t:C`;
      `t:C`; `c:A`; `em:C->C`; `U:C->bool`]
     CURVE_GALOIS_EMBEDDING_PLACE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
      (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC INT_LE_NUM_MULTIPLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "le" (fun th ->
    MP_TAC(SPECL [`W:C->bool`; `W':C->bool`] th) THEN
    MP_TAC(SPECL [`W':C->bool`; `W:C->bool`] th)) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group of a place W over t = c in a Galois cover of the  *)
(* t-line. It has as many elements as the order of t - c at W; so if sg is   *)
(* a homomorphism into the Galois group, sg x keeps W, the order is at most  *)
(* n and sg(x^i) is not the identity for 0 < i < n, it is the set of the     *)
(* sg(x^i), i < n.                                                           *)
(* ------------------------------------------------------------------------- *)

let CURVE_GALOIS_COVER_STABILIZER_POWERS = prove
 (`!k m (hm:A->C) t c (G0:E group) sg x n W.
        algebraically_closed_field k /\ field_extension (k,m) hm /\
        t IN ring_carrier m /\ c IN ring_carrier k /\
        finite_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        galois_extension
         (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m) I /\
        group_homomorphism
         (G0,galois_group
              (subfield_generated m (t INSERT IMAGE hm (ring_carrier k)),m)
              I) sg /\
        x IN group_carrier G0 /\
        curve_place (k,m) hm W /\
        &0 < curve_ord m W (ring_sub m t (hm c)) /\
        curve_ord m W (ring_sub m t (hm c)) <= &n /\
        IMAGE (sg x) W = W /\
        (!i. 0 < i /\ i < n ==> ~(sg (group_pow G0 x i) = I))
        ==> !s. s IN group_carrier
                      (galois_group
                        (subfield_generated m
                          (t INSERT IMAGE hm (ring_carrier k)),m) I) /\
                IMAGE s W = W
                ==> ?i. i < n /\ s = sg (group_pow G0 x i)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "kac ext tm ck fin gal hom xin pW oW le fix nid" THEN
  MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `hm:A->C`; `t:C`; `c:A`; `W:C->bool`]
    CURVE_GALOIS_COVER_STABILIZER_CARD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    USE_THEN "le" (MP_TAC o REWRITE_RULE[th; INT_OF_NUM_LE])) THEN
  ABBREV_TAC
   `kt = subfield_generated m (t INSERT IMAGE (hm:A->C) (ring_carrier k))` THEN
  ABBREV_TAC
   `D = {s | s IN group_carrier (galois_group (kt:C ring,m) I) /\
             IMAGE s (W:C->bool) = W}` THEN
  DISCH_THEN(LABEL_TAC "card") THEN
  SUBGOAL_THEN `FINITE (D:(C->C)->bool)` (LABEL_TAC "finD") THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier (galois_group (kt:C ring,m) (I:C->C))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "D" THEN SET_TAC[]];
    ALL_TAC] THEN
  USE_THEN "hom" (STRIP_ASSUME_TAC o REWRITE_RULE[CONJUNCT2 GALOIS_GROUP] o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier G0
        ==> (sg:E->C->C) y IN
            group_carrier (galois_group (kt:C ring,m) I)`
  (LABEL_TAC "img") THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_binary "SUBSET" (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (sg:E->C->C) (group_pow G0 x i) IN D`
  (LABEL_TAC "inD") THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM] THEN INDUCT_TAC THEN
    REWRITE_TAC[group_pow] THENL
     [ASM_REWRITE_TAC[IMAGE_I; GALOIS_GROUP_I];
      ASM_SIMP_TAC[GROUP_POW; IMAGE_o] THEN
      MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G0:E group`; `galois_group (kt:C ring,m:C ring) (I:C->C)`;
    `sg:E->C->C`; `x:E`; `n:num`; `D:(C->C)->bool`]
   GROUP_HOMOMORPHISM_POWERS_EXHAUST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CONJUNCT2 GALOIS_GROUP]; ALL_TAC] THEN
  EXPAND_TAC "D" THEN REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* An element of a function field that is finite over k(x0) has              *)
(* finitely many zeros and poles.                                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_ORD_POS_NEG_FINITE = prove
 (`!k l (h:A->B) x0 y.
        field_extension (k,l) h /\ transcendental_over (k,l) h x0 /\
        finite_extension
         (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l) I /\
        y IN ring_carrier l
        ==> FINITE {w | curve_place (k,l) h w /\ &0 < curve_ord l w y} /\
            FINITE {w | curve_place (k,l) h w /\ curve_ord l w y < &0}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP CURVE_ORD_SUPPORT_FINITE_TRANSCENDENTAL) THEN
  CONJ_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ] FINITE_SUBSET)) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A subgroup G of SL2(Z) together with its negatives; the image of SL2(Z)   *)
(* under a multiplicative even map has at most [SL2(Z) : G with -1] times    *)
(* as many elements as the image of G; the matrices of Gamma(N) and their    *)
(* negatives have off-diagonal entries divisible by N; the powers of T; the  *)
(* group of the powers of T and their negatives; -1 as a power of ST and of  *)
(* S.                                                                        *)
(* ------------------------------------------------------------------------- *)

let SL2Z_SUBGROUP_PLUS_MINUS = prove
 (`!G. G subgroup_of modular_group
       ==> {x | x IN G \/ mat2_neg x IN G} subgroup_of modular_group /\
           G SUBSET {x | x IN G \/ mat2_neg x IN G}`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MAT2_NEG_IN_SL2Z];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `gm:mat2` THEN
    SUBGOAL_THEN `mat2_neg(mat2_adj gm) = mat2_adj(mat2_neg gm)`
    SUBST1_TAC THENL
     [SPEC_TAC(`gm:mat2`,`gm:mat2`) THEN
      REWRITE_TAC[FORALL_MAT2; mat2_adj; mat2_neg; INT_NEG_NEG];
      ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`gm:mat2`; `gm':mat2`] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN ASM_SIMP_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_RIGHT] THEN
      ASM_SIMP_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[GSYM MAT2_NEG_MUL_LEFT] THEN
      ASM_SIMP_TAC[];
      DISJ1_TAC THEN
      SUBGOAL_THEN
       `ring_matrix_mul integer_ring gm gm' =
           ring_matrix_mul integer_ring (mat2_neg gm) (mat2_neg gm')`
      SUBST1_TAC THENL
       [REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG];
        ASM_SIMP_TAC[]]]]);;

let SL2Z_IMAGE_CARD_LE_INDEX_MUL = prove
 (`!(sg:mat2->B) (op:B->B->B) G.
        G subgroup_of modular_group /\
        FINITE (group_cosets modular_group {x | x IN G \/ mat2_neg x IN G}) /\
        FINITE (IMAGE sg G) /\
        (!a b. a IN group_carrier modular_group /\
         b IN group_carrier modular_group
               ==> sg (ring_matrix_mul integer_ring a b) = op (sg a) (sg b)) /\
        (!a. a IN group_carrier modular_group ==> sg (mat2_neg a) = sg a)
        ==> FINITE (IMAGE sg (group_carrier modular_group)) /\
            CARD (IMAGE sg (group_carrier modular_group)) <=
            CARD (group_cosets modular_group {x | x IN G \/ mat2_neg x IN G}) *
                CARD (IMAGE sg G)`,
  REPEAT GEN_TAC THEN INTRO_TAC "gsub finc fing mul neg" THEN
  MP_TAC(SPEC `G:mat2->bool` SL2Z_SUBGROUP_PLUS_MINUS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Gp = {x | x IN G \/ mat2_neg x IN G}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "psub") (LABEL_TAC "gp")) THEN
  SUBGOAL_THEN `(Gp:mat2->bool) SUBSET
      group_carrier modular_group` (LABEL_TAC "ps") THENL
   [USE_THEN "psub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (sg:mat2->B) (group_carrier modular_group) SUBSET
    IMAGE (\p. (op:B->B->B) (FST p) (sg (sl2z_coset_rep Gp (SND p))))
          (IMAGE sg G CROSS group_cosets modular_group Gp)`
  (LABEL_TAC "cov") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `gm:mat2` THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`Gp:mat2->bool`; `gm:mat2`] SL2Z_COSET_REP_COSET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `hh:mat2` (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "geq" o SYM)))) THEN
    SUBGOAL_THEN `(hh:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
     [USE_THEN "ps" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?a. a IN G /\ (sg:mat2->B) a = sg (hh:mat2)`
    (X_CHOOSE_THEN `a:mat2` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sa")))
    THENL
     [UNDISCH_TAC `(hh:mat2) IN Gp` THEN EXPAND_TAC "Gp" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THENL
       [EXISTS_TAC `hh:mat2` THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `mat2_neg hh` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "neg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; FST; SND] THEN
    MAP_EVERY EXISTS_TAC
     [`(sg:mat2->B) a`; `right_coset modular_group Gp gm`] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "sa" SUBST1_TAC THEN
      USE_THEN "geq" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `a:mat2` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_GROUP_COSETS] THEN EXISTS_TAC `gm:mat2` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE
      (IMAGE (sg:mat2->B) G CROSS group_cosets modular_group Gp)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "cov" (MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET)) THEN
    ASM_SIMP_TAC[FINITE_IMAGE];
    USE_THEN "cov" (MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_IMAGE]; ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `CARD
        (IMAGE (sg:mat2->B) G CROSS group_cosets modular_group Gp)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARD_CROSS] THEN
      GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN REWRITE_TAC[LE_REFL]]]);;

let GAMMAN_PLUS_MINUS_DIVIDES = prove
 (`!N gm. gm IN principal_congruence_subgroup N \/
  mat2_neg gm IN principal_congruence_subgroup N
          ==> &N divides gm$1$2 /\ &N divides gm$2$1`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; mat2_neg; IN_GAMMAN; RING_MAT2_COMPONENT;
              INT_CONG_0_DIVIDES; INT_DIVIDES_RNEG] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let GAMMAN_1_SL2Z = prove
 (`!gm. gm IN group_carrier modular_group
  ==> gm IN principal_congruence_subgroup 1`,
  REWRITE_TAC[FORALL_MAT2; IN_GAMMAN; IN_MODULAR_GROUP_MAT2; INT_CONG_MOD_1]);;

let SL2Z_TPOW_NEG_SUBGROUP = prove
 (`{y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
    y = mat2_neg (ring_mat2 (&1) n (&0) (&1))}
   subgroup_of modular_group`,
  REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[MAT2_NEG_IN_SL2Z; MODULAR_GROUP_TRANSLATION];
    EXISTS_TAC `&0:int` THEN REWRITE_TAC[MAT2_TPOW_0];
    X_GEN_TAC `y:mat2` THEN
    DISCH_THEN(X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `--n:int` THEN
    ASM_REWRITE_TAC[mat2_adj; mat2_neg; MAT2_EQ] THEN
    INT_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`y:mat2`; `z:mat2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `m + n:int` THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_neg; MAT2_EQ] THEN
    INT_ARITH_TAC]);;

let SL2Z_NEG_ID_IN_POWERS = prove
 (`mat2_neg (ring_matrix_1 integer_ring) IN
  {group_zpow modular_group (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN
   (:int)} /\
   mat2_neg (ring_matrix_1 integer_ring) IN
       {group_zpow modular_group sl2_s n | n IN (:int)} /\
   mat2_neg (ring_matrix_1 integer_ring) IN
   {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
    y = mat2_neg (ring_mat2 (&1) n (&0) (&1))}`,
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `&3:int` THEN
    REWRITE_TAC[GROUP_NPOW; num_CONV `3`; num_CONV `2`; num_CONV `1`;
                group_pow; SL2Z_GROUP; INTEGER_MATRIX_MUL_RID; MAT2_ST_CUBED];
    EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[GROUP_NPOW; num_CONV `2`; num_CONV `1`;
                group_pow; SL2Z_GROUP; INTEGER_MATRIX_MUL_RID; MAT2_S_SQUARED];
    EXISTS_TAC `&0:int` THEN REWRITE_TAC[MAT2_TPOW_0]]);;

(* An element of G or of -G is an element of G times a central element of    *)
(* any subgroup that holds -1.                                               *)

let SL2Z_PLUS_MINUS_CENTRAL_FACTOR = prove
 (`!G ks b. (b IN G \/ mat2_neg b IN G) /\
            ks subgroup_of modular_group /\
                mat2_neg (ring_matrix_1 integer_ring) IN ks
            ==> ?a z. a IN G /\ z IN ks /\
                      (!d. d IN group_carrier modular_group
                           ==> group_mul modular_group d z =
                               group_mul modular_group z d) /\
                      b = group_mul modular_group a z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o CONJUNCT2 o GEN_REWRITE_RULE I [subgroup_of])
   ASSUME_TAC)) THEN
  REWRITE_TAC[SL2Z_GROUP] THEN DISCH_TAC THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC [`b:mat2`; `(ring_matrix_1 integer_ring:mat2)`] THEN
    ASM_REWRITE_TAC[INTEGER_MATRIX_MUL_LID; INTEGER_MATRIX_MUL_RID];
    MAP_EVERY EXISTS_TAC
    [`mat2_neg b`; `mat2_neg (ring_matrix_1 integer_ring)`] THEN
    ASM_REWRITE_TAC[MAT2_NEG_MUL_LEFT; MAT2_NEG_MUL_RIGHT; MAT2_NEG_NEG;
                    INTEGER_MATRIX_MUL_LID; INTEGER_MATRIX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* The field kn of modular functions of level N (a field of fractions of     *)
(* level_n_ring N through f, with an action sg of SL2(Z)) as a Galois        *)
(* extension of C(j): -1 acts trivially, the Galois group is the image of    *)
(* sg, and sg is a homomorphism onto it; sg gm is an automorphism over the   *)
(* constants that translates the functions of the ring.                      *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_ACTION_NEG = prove
 (`!N (kn:B ring) f sg gm.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\ gm IN group_carrier modular_group
        ==> sg (mat2_neg gm) = sg gm`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `mat2_neg gm =
      ring_matrix_mul integer_ring (mat2_neg (ring_matrix_1 integer_ring)) gm`
      SUBST1_TAC
  THENL [REWRITE_TAC[MAT2_NEG_MUL_LEFT; INTEGER_MATRIX_MUL_LID]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
    `mat2_neg (ring_matrix_1 integer_ring)`; `gm:mat2`] LEVEL_N_ACTION_MUL)
    THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MAT2_NEG_ID_IN_SL2Z]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
    `mat2_neg (ring_matrix_1 integer_ring)`] LEVEL_N_ACTION_EQ_I) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MAT2_NEG_ID_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_1 integer_ring IN principal_congruence_subgroup N`
   (fun th -> REWRITE_TAC[th; MAT2_NEG_NEG]) THENL
   [MP_TAC(SPEC `N:num` SUBGROUP_OF_PRINCIPAL_CONGRUENCE_SUBGROUP) THEN
    SIMP_TAC[subgroup_of; SL2Z_GROUP];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[I_O_ID]);;

let LEVEL_N_ACTION_GALOIS_GROUP = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> finite_extension
             (subfield_generated kn
               (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),
              kn) I /\
            galois_extension
             (subfield_generated kn
               (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),
              kn) I /\
            group_carrier
             (galois_group
               (subfield_generated kn
                 (f level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex)),kn) I) =
            IMAGE sg (group_carrier modular_group) /\
            group_homomorphism
             (modular_group,
              galois_group
               (subfield_generated kn
                 (f level_n_jgen INSERT
                  IMAGE (f o level_n_const) (:complex)),kn) I) sg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_FIXED_FIELD) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_IMAGE_CARD) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_IMAGE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
         [`kn:B ring`; `IMAGE (sg:mat2->B->B) (group_carrier modular_group)`]
    ARTIN_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[group_homomorphism; SL2Z_GROUP; CONJUNCT2 GALOIS_GROUP] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_INVERSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INVERSE_UNIQUE_o THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_ACTION_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`; `kn:B ring`; `f:(complex->complex)->B`] THEN
    ASM_REWRITE_TAC[]]);;

let LEVEL_N_ACTION_IN_GALOIS_GROUP = prove
 (`!N (kn:B ring) f sg gm.
        field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\ gm IN group_carrier modular_group
        ==> sg gm IN group_carrier
                      (galois_group (complex_ring,kn) (f o level_n_const)) /\
            (!fn. fn IN ring_carrier(level_n_ring N)
                  ==> level_n_translate (mat2_adj gm) fn IN
                      ring_carrier(level_n_ring N)) /\
            (!fn. fn IN ring_carrier(level_n_ring N)
                  ==> sg gm (f fn) = f (level_n_translate (mat2_adj gm) fn))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `gm:mat2` o
    GEN_REWRITE_RULE I [level_n_action]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LEVEL_N_TRANSLATE_IN_RING; MAT2_ADJ_IN_SL2Z] THEN
  ASM_REWRITE_TAC[IN_GALOIS_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV; o_THM] THEN
  ASM_SIMP_TAC[LEVEL_N_CONST_IN_RING; LEVEL_N_TRANSLATE_CLAUSES;
               MAT2_ADJ_IN_SL2Z]);;

(* ------------------------------------------------------------------------- *)
(* The place of a point t0 of the upper half plane that an element x of      *)
(* SL2(Z) fixes: sg x keeps it; if the order of j - j(t0) at the places      *)
(* over j(t0) is at most n and x^i is not in Gamma(N) up to sign for         *)
(* 0 < i < n, its decomposition group is the image of the powers of x. For   *)
(* N = 1 the Galois group is trivial.                                        *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_DECOMPOSITION_POINT = prove
 (`!N (kn:B ring) f sg t0 x n.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\
        t0 IN upper_halfplane /\ x IN group_carrier modular_group /\
            fractional_linear x t0 = t0 /\
        (~(N = 1)
         ==> (?w. curve_place (complex_ring,kn) (f o level_n_const) w /\
                  &0 < curve_ord kn w
                        (ring_sub kn (f level_n_jgen)
                                     (f (level_n_const (klein_j t0)))) /\
                  curve_ord kn w
                   (ring_sub kn (f level_n_jgen)
                                (f (level_n_const (klein_j t0)))) <= &n) /\
             (!i. 0 < i /\ i < n
                  ==>
                  ~(group_pow modular_group x i IN
                    principal_congruence_subgroup N \/
                        mat2_neg (group_pow modular_group x i) IN
                            principal_congruence_subgroup N)))
        ==> ?W. curve_place (complex_ring,kn) (f o level_n_const) W /\
                &0 < curve_ord kn W
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (klein_j t0)))) /\
                !s. s IN group_carrier
                          (galois_group
                            (subfield_generated kn
                              (f level_n_jgen INSERT
                               IMAGE (f o level_n_const) (:complex)),kn) I) /\
                    IMAGE s W = W
                    ==> ?a. a IN
                        {group_zpow modular_group x m | m IN (:int)} /\
                            sg a = s`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 fof act t0 xin fix big" THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "car" (MATCH_MP
      (SET_RULE `s = t ==> !x:A. x IN s ==> x IN t`) (el 2 cs)) THEN
    LABEL_TAC "hom" (el 3 cs)) THEN
  SUBGOAL_THEN
   `field_extension (complex_ring,kn)
      ((f:(complex->complex)->B) o level_n_const)`
  (LABEL_TAC "ext") THENL
   [MATCH_MP_TAC LEVEL_N_CONST_FIELD_EXTENSION THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tin" o CONJUNCT1) THEN
  SUBGOAL_THEN `!i. group_pow modular_group x i IN
      group_carrier modular_group` (LABEL_TAC "pin")
  THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`modular_group`; `x:mat2`; `i:num`] GROUP_POW) THEN
    ASM_REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `t0:complex`]
    LEVEL_N_EXISTS_PLACE_ORD_SUB_POS_FORALL_SMUL_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "pW")
   (CONJUNCTS_THEN2 (LABEL_TAC "oW") (LABEL_TAC "inv")))) THEN
  EXISTS_TAC `W:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `x:mat2`]
    LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE ((sg:mat2->B->B) x) W = W` (LABEL_TAC "sx") THENL
   [USE_THEN "inv" MATCH_MP_TAC THEN EXISTS_TAC `x:mat2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `N = 1` THENL
   [UNDISCH_THEN `N = 1` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `!gm. gm IN group_carrier modular_group
        ==> (sg:mat2->B->B) gm = I`
    ASSUME_TAC THENL
     [X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`1`; `kn:B ring`; `f:(complex->complex)->B`;
                     `sg:mat2->B->B`; `gm:mat2`] LEVEL_N_ACTION_EQ_I) THEN
      ASM_SIMP_TAC[GAMMAN_1_SL2Z];
      ALL_TAC] THEN
    X_GEN_TAC `s:B->B` THEN STRIP_TAC THEN
    EXISTS_TAC `(ring_matrix_1 integer_ring:mat2)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `&0:int` THEN
      REWRITE_TAC[GROUP_ZPOW_0; SL2Z_GROUP];
      REMOVE_THEN "car" (MP_TAC o SPEC `s:B->B`) THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:mat2`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_SIMP_TAC[MAT2_ID_IN_SL2Z]];
    ALL_TAC] THEN
  REMOVE_THEN "big" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `W1:B->bool` STRIP_ASSUME_TAC) (LABEL_TAC "ng")) THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `(f:(complex->complex)->B) level_n_jgen`; `klein_j t0`; `W1:B->bool`;
    `W:B->bool`] CURVE_GALOIS_COVER_ORD_EQ) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `(f:(complex->complex)->B) level_n_jgen`; `klein_j t0`; `modular_group`;
    `sg:mat2->B->B`; `x:mat2`; `n:num`; `W:B->bool`]
   CURVE_GALOIS_COVER_STABILIZER_POWERS) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM; SL2Z_GROUP;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `group_pow modular_group x i`]
      LEVEL_N_ACTION_EQ_I) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "ng" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN MP_TAC(SPEC `s:B->B` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `group_pow modular_group x i` THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN
  EXISTS_TAC `&i:int` THEN REWRITE_TAC[GROUP_NPOW]);;

(* ------------------------------------------------------------------------- *)
(* The three places: over j = 1728 (the point i, fixed by S), over j = 0     *)
(* (the point rho, fixed by ST) and at the pole of j (the cusp, fixed by T). *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_JGEN_SUB_ZERO = prove
 (`!N (kn:B ring) f.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f
        ==> f (level_n_const (Cx(&0))) = ring_0 kn /\
            f level_n_jgen IN ring_carrier kn /\
            ring_sub kn (f level_n_jgen) (f (level_n_const (Cx(&0)))) =
            f level_n_jgen`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(f:(complex->complex)->B) (level_n_const (Cx(&0))) = ring_0 kn`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_0] THEN
    MATCH_MP_TAC LEVEL_N_CONST_OF_NUM THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB_RZERO]);;

let LEVEL_N_DECOMPOSITION_1728 = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> ?W. curve_place (complex_ring,kn) (f o level_n_const) W /\
                &0 < curve_ord kn W
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (Cx(&1728))))) /\
                !s. s IN group_carrier
                          (galois_group
                            (subfield_generated kn
                              (f level_n_jgen INSERT
                               IMAGE (f o level_n_const) (:complex)),kn) I) /\
                    IMAGE s W = W
                    ==> ?a. a IN {group_zpow modular_group sl2_s m |
                                  m IN (:int)} /\
                            sg a = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
    `ii`; `sl2_s`; `2`] LEVEL_N_DECOMPOSITION_POINT) THEN
  ASM_REWRITE_TAC[MOEBIUS_S_I; MAT2_S_IN_SL2Z; JINV_I_1728] THEN
  DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(f:(complex->complex)->B) (level_n_const (Cx(&1728))) =
      ring_of_num kn 1728`
    SUBST1_TAC THENL
     [MATCH_MP_TAC LEVEL_N_CONST_OF_NUM THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
      LEVEL_N_EXISTS_PLACE_ORD_JGEN_LE_TWO_THREE_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    REWRITE_TAC[ARITH_RULE `0 < i /\ i < 2 <=> i = 1`;
                FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[num_CONV `1`; group_pow; SL2Z_GROUP; INTEGER_MATRIX_MUL_RID]
    THEN
    DISCH_THEN(MP_TAC o MATCH_MP GAMMAN_PLUS_MINUS_DIVIDES) THEN
    REWRITE_TAC[sl2_s; RING_MAT2_COMPONENT] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_REWRITE_TAC[]]);;

let LEVEL_N_DECOMPOSITION_ZERO = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> ?W. curve_place (complex_ring,kn) (f o level_n_const) W /\
                &0 < curve_ord kn W
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (Cx(&0))))) /\
                !s. s IN group_carrier
                          (galois_group
                            (subfield_generated kn
                              (f level_n_jgen INSERT
                               IMAGE (f o level_n_const) (:complex)),kn) I) /\
                    IMAGE s W = W
                    ==> ?a. a IN
                        {group_zpow modular_group
                         (ring_matrix_mul integer_ring sl2_s sl2_t) m |
                                  m IN (:int)} /\
                            sg a = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `kn:B ring`; `f:(complex->complex)->B`; `sg:mat2->B->B`;
    `(--Cx(&1) + ii * Cx(sqrt(&3))) /
        Cx(&2)`; `ring_matrix_mul integer_ring sl2_s sl2_t`; `3`]
   LEVEL_N_DECOMPOSITION_POINT) THEN
  ASM_REWRITE_TAC[MOEBIUS_ST_RHO; MAT2_ST_IN_SL2Z; JINV_RHO_ZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
      LEVEL_N_JGEN_SUB_ZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
      LEVEL_N_EXISTS_PLACE_ORD_JGEN_LE_TWO_THREE_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    REWRITE_TAC[ARITH_RULE `0 < i /\ i < 3 <=> i = 1 \/ i = 2`] THEN
    REWRITE_TAC[TAUT `(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)`;
                FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
    REWRITE_TAC[num_CONV `2`; num_CONV `1`; group_pow; SL2Z_GROUP;
                INTEGER_MATRIX_MUL_RID] THEN
    CONJ_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP GAMMAN_PLUS_MINUS_DIVIDES) THEN
    REWRITE_TAC[sl2_s; sl2_t; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT]
    THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_REWRITE_TAC[]]);;

let LEVEL_N_DECOMPOSITION_INFINITY = prove
 (`!N (kn:B ring) f sg.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg
        ==> ?W. curve_place (complex_ring,kn) (f o level_n_const) W /\
                &0 < curve_ord kn W
                      (ring_sub kn (ring_inv kn (f level_n_jgen))
                                   (f (level_n_const (Cx(&0))))) /\
                !s. s IN group_carrier
                          (galois_group
                            (subfield_generated kn
                              (f level_n_jgen INSERT
                               IMAGE (f o level_n_const) (:complex)),kn) I) /\
                    IMAGE s W = W
                    ==> ?a. a IN {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                                          y =
                                          mat2_neg
                                              (ring_mat2 (&1) n (&0) (&1))} /\
                            sg a = s`,
  REPEAT GEN_TAC THEN INTRO_TAC "n0 fof act" THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "hom" (el 3 cs)) THEN
  SUBGOAL_THEN
   `field_extension (complex_ring,kn)
      ((f:(complex->complex)->B) o level_n_const)`
  (LABEL_TAC "ext") THENL
   [MATCH_MP_TAC LEVEL_N_CONST_FIELD_EXTENSION THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_JGEN_SUB_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0")
   (LABEL_TAC "tin" o CONJUNCT1)) THEN
  SUBGOAL_THEN
   `ring_inv kn ((f:(complex->complex)->B) level_n_jgen) IN ring_carrier kn`
  (LABEL_TAC "iin") THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kn (ring_inv kn ((f:(complex->complex)->B) level_n_jgen))
                (ring_0 kn) =
    ring_inv kn (f level_n_jgen)`
  (LABEL_TAC "e0") THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `sl2_t`]
    LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MAT2_T_IN_SL2Z]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_EXISTS_PLACE_ORD_NEG_FORALL_SMUL_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "pW")
   (CONJUNCTS_THEN2 (LABEL_TAC "oW") (LABEL_TAC "inv")))) THEN
  SUBGOAL_THEN `IMAGE ((sg:mat2->B->B) sl2_t) W = W` (LABEL_TAC "sx") THENL
   [USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_EXISTS_PLACE_ORD_JGEN_LE_TWO_THREE_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W1:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "pW1")
   (CONJUNCTS_THEN2 (LABEL_TAC "oW1") (LABEL_TAC "bW1"))) o
   CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `&0 < curve_ord kn W
           (ring_inv kn ((f:(complex->complex)->B) level_n_jgen)) /\
    &0 < curve_ord kn W1 (ring_inv kn (f level_n_jgen)) /\
    curve_ord kn W1 (ring_inv kn (f level_n_jgen)) <= &N`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `kn:B ring`;
      `(f:(complex->complex)->B) o level_n_const`; `W:B->bool`;
      `(f:(complex->complex)->B) level_n_jgen`] CURVE_ORD_INV) THEN
    MP_TAC(ISPECL
     [`complex_ring`; `kn:B ring`;
      `(f:(complex->complex)->B) o level_n_const`; `W1:B->bool`;
      `(f:(complex->complex)->B) level_n_jgen`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    USE_THEN "oW" MP_TAC THEN USE_THEN "oW1" MP_TAC THEN
    USE_THEN "bW1" MP_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `W:B->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kn:B ring`; `(f:(complex->complex)->B) level_n_jgen`;
    `IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex)`]
   SUBFIELD_GENERATED_INSERT_RING_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[field_of_fractions];
      USE_THEN "ext" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "kinv") THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`; `Cx(&0)`;
    `W1:B->bool`; `W:B->bool`] CURVE_GALOIS_COVER_ORD_EQ) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`; `Cx(&0)`;
    `modular_group`; `sg:mat2->B->B`; `sl2_t`; `N:num`; `W:B->bool`]
   CURVE_GALOIS_COVER_STABILIZER_POWERS) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; o_THM; SL2Z_GROUP;
              ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MAT2_T_IN_SL2Z; MODULAR_GROUP_POW_T] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `(ring_mat2 (&1) (&i) (&0) (&1):mat2)`]
      LEVEL_N_ACTION_EQ_I) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP GAMMAN_PLUS_MINUS_DIVIDES) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT; GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    MAP_EVERY UNDISCH_TAC [`0 < i`; `i < N`] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN MP_TAC(SPEC `s:B->B` th)) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_POW_T] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  EXISTS_TAC `(ring_mat2 (&1) (&i) (&0) (&1):mat2)` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  EXISTS_TAC `&i:int` THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The field generated over the constants by a set s of elements of kn that  *)
(* the image of G fixes. An element of SL2(Z) that fixes the elements of s   *)
(* fixes the generated field (LEVEL_N_ACTION_FIXES_GENERATED). If s holds j  *)
(* and the generated field has at least the degree [SL2(Z) : G with -1]      *)
(* over C(j), then its Galois group is the image of G, and an element of     *)
(* SL2(Z) that acts trivially on it lies in G or in -G                       *)
(* (LEVEL_N_COMPOSITUM_FIXERS).                                              *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_ACTION_FIXES_GENERATED = prove
 (`!N (kn:B ring) f sg gm s.
        field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\ gm IN group_carrier modular_group /\
        s SUBSET ring_carrier kn /\ (!y. y IN s ==> sg gm y = y)
        ==> !y. y IN ring_carrier
                      (subfield_generated kn
                        (IMAGE (f o level_n_const) (:complex) UNION s))
                ==> sg gm y = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `gm:mat2`]
    LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_GALOIS_GROUP; COMPLEX_RING_CLAUSES; IN_UNIV] o
    CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET o
    MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated kn
       (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION
        s)) SUBSET
    fixed_field kn {(sg:mat2->B->B) gm}`
  MP_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_UNIV;
                  IN_FIXED_FIELD; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[SUBSET];
      MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
      REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM] THEN
      ASM_SMT_TAC[field_of_fractions]];
    REWRITE_TAC[SUBSET; IN_FIXED_FIELD; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    MESON_TAC[]]);;

let MGRQ_CARD_ARITH = prove
 (`!x y a n d. a * x = n /\ n <= d * y /\ d <= a /\ ~(a = 0) ==> x <= y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * x <= a * y` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `d * y:num` THEN ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[]]);;

let LEVEL_N_COMPOSITUM_FIXERS = prove
 (`!N G (kn:B ring) f sg s.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\
        G subgroup_of modular_group /\
            principal_congruence_subgroup N SUBSET G /\
        s SUBSET ring_carrier kn /\ f level_n_jgen IN s /\
        (!gm y. gm IN G /\ y IN s ==> sg gm y = y) /\
        CARD (group_cosets modular_group {x | x IN G \/ mat2_neg x IN G}) <=
        extension_degree
         (subfield_generated kn
           (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)),
          subfield_generated kn
           (IMAGE (f o level_n_const) (:complex) UNION s)) I
        ==> !b. b IN group_carrier modular_group /\
                (!y. y IN ring_carrier
                           (subfield_generated kn
                             (IMAGE (f o level_n_const) (:complex) UNION s))
                     ==> sg b y = y)
                ==> b IN G \/ mat2_neg b IN G`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "n0 fof act gsub gn ssub tins fix deg" THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "car" (el 2 cs)) THEN
  SUBGOAL_THEN `field (kn:B ring)` (LABEL_TAC "fkn") THENL
   [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` (LABEL_TAC "gs") THENL
   [USE_THEN "gsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION s)
    SUBSET ring_carrier kn`
  (LABEL_TAC "gens") THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET o
      MATCH_MP LEVEL_N_CONST_FIELD_EXTENSION) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier
     (subfield_generated kn
       (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION
        s)) subfield_of kn /\
    subfield_generated kn
     (ring_carrier
       (subfield_generated kn
         (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION
          s))) =
    subfield_generated kn
     (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION s) /\
    (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION s)
    SUBSET
    ring_carrier
     (subfield_generated kn
       (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION
        s))`
  MP_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
                 SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ke = subfield_generated kn
          (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION
           s)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "subke")
    (CONJUNCTS_THEN2 (LABEL_TAC "genke") (LABEL_TAC "inke"))) THEN
  SUBGOAL_THEN `ring_carrier (kt:B ring) SUBSET ring_carrier (ke:B ring)`
  (LABEL_TAC "ktke") THENL
   [EXPAND_TAC "kt" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    USE_THEN "inke" MP_TAC THEN USE_THEN "tins" MP_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `kn:B ring`;
                 `ring_carrier (ke:B ring)`]
    FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fin1") (LABEL_TAC "fin2")) THEN
  SUBGOAL_THEN
   `IMAGE (sg:mat2->B->B) G SUBSET
    group_carrier (galois_group (ke:B ring,kn) I)`
  (LABEL_TAC "imG") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_GALOIS_GROUP; I_THM] THEN
    X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `gm IN group_carrier modular_group` ASSUME_TAC THENL
     [USE_THEN "gs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "act" (MP_TAC o SPEC `gm:mat2` o
      GEN_REWRITE_RULE I [level_n_action]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `gm:mat2`; `s:B->bool`]
      LEVEL_N_ACTION_FIXES_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN USE_THEN "fix" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (group_carrier (galois_group (ke:B ring,kn) (I:B->B)))`
  (LABEL_TAC "finGE") THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `kn:B ring`;
                 `ring_carrier (ke:B ring)`]
    GALOIS_CORRESPONDENCE_DEGREE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(LABEL_TAC "gcd" o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`sg:mat2->B->B`; `(o):(B->B)->(B->B)->(B->B)`; `G:mat2->bool`]
   SL2Z_IMAGE_CARD_LE_INDEX_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SL2Z_COSETS_OF_GAMMAN_SUBSET THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[SL2Z_SUBGROUP_PLUS_MINUS] THEN
      USE_THEN "gn" MP_TAC THEN SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier (galois_group (ke:B ring,kn) (I:B->B))` THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_ACTION_MUL THEN
      MAP_EVERY EXISTS_TAC
       [`N:num`; `kn:B ring`; `f:(complex->complex)->B`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_ACTION_NEG THEN
      MAP_EVERY EXISTS_TAC
       [`N:num`; `kn:B ring`; `f:(complex->complex)->B`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cnt" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `IMAGE (sg:mat2->B->B) G =
    group_carrier (galois_group (ke:B ring,kn) I)`
  (LABEL_TAC "eqG") THENL
   [MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MGRQ_CARD_ARITH THEN
    MAP_EVERY EXISTS_TAC
     [`extension_degree (kt:B ring,ke:B ring) (I:B->B)`;
      `CARD (IMAGE (sg:mat2->B->B) (group_carrier modular_group))`;
      `CARD (group_cosets modular_group {x | x IN G \/ mat2_neg x IN G})`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`I:B->B`; `kt:B ring`; `ke:B ring`]
      EXTENSION_DEGREE_EQ_0) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  X_GEN_TAC `b:mat2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(sg:mat2->B->B) b IN IMAGE sg G` MP_TAC THENL
   [ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM] THEN
    USE_THEN "act" (MP_TAC o SPEC `b:mat2` o
      GEN_REWRITE_RULE I [level_n_action]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:mat2`
   (CONJUNCTS_THEN2 (LABEL_TAC "sba") (LABEL_TAC "ag"))) THEN
  SUBGOAL_THEN `a IN group_carrier modular_group` (LABEL_TAC "as") THENL
   [USE_THEN "gs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "gsub" (fun th ->
    LABEL_TAC "gmul" (el 3 (CONJUNCTS(MATCH_MP SUBGROUP_SL2Z th)))) THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`; `ring_matrix_mul integer_ring (b:mat2)
                     (mat2_adj a)`]
    LEVEL_N_ACTION_EQ_I) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MAT2_MUL_IN_SL2Z; MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
  SUBGOAL_THEN `(sg:mat2->B->B) (ring_matrix_mul integer_ring b (mat2_adj a)) =
      I`
   (fun th -> REWRITE_TAC[th]) THENL
   [MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`; `b:mat2`; `mat2_adj a`]
      LEVEL_N_ACTION_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN USE_THEN "sba" SUBST1_TAC THEN
    MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                   `sg:mat2->B->B`] LEVEL_N_ACTION_INVERSES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `a:mat2` o CONJUNCT2) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (STRIP_TAC THENL
   [DISJ1_TAC THEN
    SUBGOAL_THEN `(b:mat2) =
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring b (mat2_adj a)) a` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; INTEGER_MATRIX_MUL_RID];
      ALL_TAC];
    DISJ2_TAC THEN
    SUBGOAL_THEN
     `mat2_neg b =
         ring_matrix_mul integer_ring
             (mat2_neg (ring_matrix_mul integer_ring b (mat2_adj a))) a`
    SUBST1_TAC THENL
     [REWRITE_TAC[MAT2_NEG_MUL_LEFT; GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[MAT2_MUL_ADJ_LEFT; SL2Z_DET; INTEGER_MATRIX_MUL_RID];
      ALL_TAC]] THEN
  USE_THEN "gmul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "gn" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The count at level N: ke is a field between C(j) and kn on which only the *)
(* elements of G and -G act trivially, ks a subgroup with -1 that maps onto  *)
(* the decomposition group of a place W of kn over t' = c, where C(t') is    *)
(* C(j). Then the double cosets G x ks are at most as many as the places of  *)
(* ke over t' = c.                                                           *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_DOUBLE_COSETS_LE_PLACES = prove
 (`!N G (kn:B ring) f sg (ke:B ring) ks t' c W.
        ~(N = 0) /\ field_of_fractions (level_n_ring N,kn) f /\
        level_n_action N kn f sg /\
        G subgroup_of modular_group /\ ks subgroup_of modular_group /\
        mat2_neg (ring_matrix_1 integer_ring) IN ks /\
        ring_carrier ke subfield_of kn /\
        subfield_generated kn (ring_carrier ke) = ke /\
        ring_carrier
         (subfield_generated kn
           (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)))
        SUBSET ring_carrier ke /\
        (!b. b IN group_carrier modular_group /\
         (!y. y IN ring_carrier ke ==> sg b y = y)
             ==> b IN G \/ mat2_neg b IN G) /\
        t' IN ring_carrier ke /\
        subfield_generated kn
         (t' INSERT IMAGE (f o level_n_const) (:complex)) =
        subfield_generated kn
         (f level_n_jgen INSERT IMAGE (f o level_n_const) (:complex)) /\
        curve_place (complex_ring,kn) (f o level_n_const) W /\
        &0 < curve_ord kn W (ring_sub kn t' (f (level_n_const c))) /\
        (!s. s IN group_carrier
                   (galois_group
                     (subfield_generated kn
                       (f level_n_jgen INSERT
                        IMAGE (f o level_n_const) (:complex)),kn) I) /\
             IMAGE s W = W
             ==> ?a. a IN ks /\ sg a = s) /\
        FINITE {v | curve_place (complex_ring,ke) (f o level_n_const) v /\
                    &0 < curve_ord ke v
                          (ring_sub kn t' (f (level_n_const c)))}
        ==> FINITE
            {group_setmul modular_group (right_coset modular_group G x) ks |
                    x IN group_carrier modular_group} /\
            CARD
                {group_setmul modular_group (right_coset modular_group G x) ks
                 |
                  x IN group_carrier modular_group} <=
            CARD {v | curve_place (complex_ring,ke) (f o level_n_const) v /\
                      &0 < curve_ord ke v
                            (ring_sub kn t' (f (level_n_const c)))}`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "n0 fof act gsub ksub negin subke genke ktke fixers tke kteq \
             pW oW hD finT" THEN
  MP_TAC(ISPECL [`N:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs) THEN
    LABEL_TAC "hom" (el 3 cs)) THEN
  SUBGOAL_THEN
   `field_extension (complex_ring,kn)
      ((f:(complex->complex)->B) o level_n_const)`
  (LABEL_TAC "ext") THENL
   [MATCH_MP_TAC LEVEL_N_CONST_FIELD_EXTENSION THEN EXISTS_TAC `N:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t':B) IN ring_carrier kn` (LABEL_TAC "tkn") THENL
   [USE_THEN "subke" (MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `t':B`; `modular_group`; `sg:mat2->B->B`; `G:mat2->bool`; `ks:mat2->bool`;
    `ring_carrier (ke:B ring)`; `c:complex`; `W:B->bool`; `t':B`]
   CURVE_DOUBLE_COSETS_LE_PLACES_OVER) THEN
  REWRITE_TAC[GROUP_DOUBLE_COSET_AS_SETMUL;
              RING_SUB_SUBFIELD_GENERATED; COMPLEX_RING_CLAUSES; IN_UNIV;
              o_THM; ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `b:mat2` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`G:mat2->bool`; `ks:mat2->bool`; `b:mat2`]
    SL2Z_PLUS_MINUS_CENTRAL_FACTOR) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "fixers" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A transcendental element minus a constant is not zero.                    *)
(* ------------------------------------------------------------------------- *)

let TRANSCENDENTAL_OVER_SUB_CONST_NONZERO = prove
 (`!k l (h:A->B) y c.
        field_extension (k,l) h /\ transcendental_over (k,l) h y /\
        c IN ring_carrier k
        ==> ring_sub l y (h c) IN ring_carrier l /\
            ~(ring_sub l y (h c) = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [transcendental_over]) THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_EXTENSION_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[ALGEBRAIC_OVER_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* The count for the q-expansion function field of G over k, through any     *)
(* field of fractions kn of the ring of level M.                             *)
(* ------------------------------------------------------------------------- *)

let SL2Z_POWERS_SUBGROUPS = prove
 (`{group_zpow modular_group (ring_matrix_mul integer_ring sl2_s sl2_t) n | n
    IN
    (:int)} subgroup_of modular_group /\
   {group_zpow modular_group sl2_s n | n IN (:int)} subgroup_of modular_group`,
  CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_OF_POWERS THEN
  REWRITE_TAC[SL2Z_GROUP; MAT2_ST_IN_SL2Z; MAT2_S_IN_SL2Z]);;

let DOUBLE_COSETS_LE_PLACES_QEXP_FIELD_LEVEL_N = prove
 (`!(k:A ring) (h:real->A) M G (kn:B ring) (f:(complex->complex)->B).
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G /\
     field_of_fractions (level_n_ring M,kn) f /\
     extension_degree
      (subfield_generated (qexp_function_field_c k G)
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       qexp_function_field_c k G) I =
     CARD (group_cosets modular_group {x | x IN G \/ mat2_neg x IN G})
     ==> FINITE {w | curve_place (k,qexp_function_field_c k G)
                      (laurent_const k) w /\
                     &0 < curve_ord (qexp_function_field_c k G) w
                           (modular_jq k)} /\
         CARD {group_setmul modular_group (right_coset modular_group G x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} <=
         CARD {w | curve_place (k,qexp_function_field_c k G)
                    (laurent_const k) w /\
                   &0 < curve_ord (qexp_function_field_c k G) w
                         (modular_jq k)} /\
         FINITE {w | curve_place (k,qexp_function_field_c k G)
                      (laurent_const k) w /\
                     &0 < curve_ord (qexp_function_field_c k G) w
                           (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728))} /\
         CARD {group_setmul modular_group (right_coset modular_group G x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group} <=
         CARD {w | curve_place (k,qexp_function_field_c k G)
                    (laurent_const k) w /\
                   &0 < curve_ord (qexp_function_field_c k G) w
                         (ring_sub (laurent_field k) (modular_jq k)
                            (ring_of_num (laurent_field k) 1728))} /\
         FINITE {w | curve_place (k,qexp_function_field_c k G)
                      (laurent_const k) w /\
                     curve_ord (qexp_function_field_c k G) w
                      (modular_jq k) < &0} /\
         CARD {group_setmul modular_group (right_coset modular_group G x)
                 {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                  y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
               x IN group_carrier modular_group} <=
         CARD {w | curve_place (k,qexp_function_field_c k G)
                    (laurent_const k) w /\
                   curve_ord (qexp_function_field_c k G) w
                    (modular_jq k) < &0}`,
  REPEAT GEN_TAC THEN INTRO_TAC "kac alg m0 gsub g1 fof hfull" THEN
  SUBGOAL_THEN `ring_homomorphism (rational_field,k) (h:real->A)`
  (LABEL_TAC "hh") THENL
   [USE_THEN "alg" (MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    SIMP_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:mat2->bool) SUBSET
      group_carrier modular_group` (LABEL_TAC "gs") THENL
   [USE_THEN "gsub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SL2Z_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`; `M:num`; `G:mat2->bool`]
    QEXP_FIELD_CURVE_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["gn"; "tg"; "fk"; "ch0"; "extq"; "jin"; "trq"; "finq"; "cur"]
        (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:mat2->bool`] QEXP_FIELD_JQ_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "js0") (LABEL_TAC "jsn")) THEN
  ABBREV_TAC `qf = qexp_function_field_c (k:A ring) G` THEN
  SUBGOAL_THEN `?io:A->complex. ring_homomorphism (k,complex_ring) io`
  (X_CHOOSE_THEN `io:A->complex` (LABEL_TAC "io")) THENL
   [MP_TAC(ISPECL
     [`rational_field`; `k:A ring`; `complex_ring`; `h:real->A`; `Cx`]
     ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                  COMPLEX_RING_CLAUSES; SUBSET; IN_UNIV; CX_NEG; CX_ADD;
                  CX_MUL];
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `field_extension (k:A ring,complex_ring) io`
  (LABEL_TAC "eio") THENL
   [ASM_REWRITE_TAC[field_extension; FIELD_COMPLEX_RING] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_COMPLEX_RING; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(io:A->complex) (ring_0 k) = Cx(&0) /\
    io (ring_of_num k 1728) = Cx(&1728)`
  (CONJUNCTS_THEN2 (LABEL_TAC "io0") (LABEL_TAC "io1")) THENL
   [CONJ_TAC THENL
     [USE_THEN "io" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES];
      USE_THEN "io" (MP_TAC o SPEC `1728` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
      REWRITE_TAC[COMPLEX_RING_OF_NUM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_ACTION_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:mat2->B->B` (LABEL_TAC "act")) THEN
  SUBGOAL_THEN
   `field_extension (complex_ring,kn)
      ((f:(complex->complex)->B) o level_n_const) /\
    transcendental_over (complex_ring,kn) (f o level_n_const)
      (f level_n_jgen)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ext") (LABEL_TAC "trt")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LEVEL_N_CONST_FIELD_EXTENSION;
      MATCH_MP_TAC LEVEL_N_JGEN_TRANSCENDENTAL] THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_JGEN_SUB_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c0")
   (CONJUNCTS_THEN2 (LABEL_TAC "tin") (LABEL_TAC "e0j"))) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`]
    LEVEL_N_QEMB_JGEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tnz" o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_ACTION_GALOIS_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `kt = subfield_generated kn
          ((f:(complex->complex)->B) level_n_jgen INSERT
           IMAGE (f o level_n_const) (:complex))` THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "fin" (el 0 cs) THEN LABEL_TAC "gal" (el 1 cs)) THEN
  SUBGOAL_THEN
   `ring_sub kn ((f:(complex->complex)->B) level_n_jgen) (ring_0 kn) =
    f level_n_jgen`
  (LABEL_TAC "e0z") THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `k:A ring`; `io:A->complex`; `kn:B ring`;
    `f:(complex->complex)->B`] LEVEL_N_QEXP_FIELD_EMBEDDING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ph:(((1->num)->A)#((1->num)->A)->bool)->B`
   (fun th -> let cs = CONJUNCTS th in
      LABEL_TAC "phom" (el 0 cs) THEN LABEL_TAC "pfix" (el 1 cs) THEN
      LABEL_TAC "pc" (el 2 cs) THEN LABEL_TAC "pj" (el 3 cs))) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier k
        ==> ring_sub qf (modular_jq k) (laurent_const k c) IN
            ring_carrier qf /\
            ~(ring_sub qf (modular_jq k) (laurent_const (k:A ring) c) =
              ring_0 qf) /\
            (Ph:(((1->num)->A)#((1->num)->A)->bool)->B)
              (ring_sub qf (modular_jq k) (laurent_const k c)) =
            ring_sub kn (f level_n_jgen) (f (level_n_const (io c)))`
  (LABEL_TAC "phsub") THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `qf:(((1->num)->A)#((1->num)->A)->bool)ring`;
      `laurent_const (k:A ring)`; `modular_jq (k:A ring)`; `c:A`]
     TRANSCENDENTAL_OVER_SUB_CONST_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "phom" (MP_TAC o SPECL
      [`modular_jq (k:A ring)`; `laurent_const (k:A ring) c`] o
      MATCH_MP RING_HOMOMORPHISM_SUB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ke = subfield_generated kn
          (IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex) UNION
           IMAGE (Ph:(((1->num)->A)#((1->num)->A)->bool)->B)
                 (ring_carrier qf))` THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qf:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring)`; `modular_jq (k:A ring)`; `complex_ring`;
    `kn:B ring`; `(f:(complex->complex)->B) o level_n_const`;
    `io:A->complex`; `Ph:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `(f:(complex->complex)->B) level_n_jgen`; `kt:B ring`; `ke:B ring`]
   CURVE_FIELD_EMBEDDING_COMPOSITUM) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; o_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,c) -> LABEL_TAC n c)
   (zip ["fke"; "eken"; "ecke"; "eqke"; "trke"; "finke"; "ktke"; "subke";
         "ktsub"; "genke"; "tke"; "plext"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `ring_homomorphism (qf,ke)
      (Ph:(((1->num)->A)#((1->num)->A)->bool)->B)`
  (LABEL_TAC "phke") THENL
   [MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qf:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring)`; `modular_jq (k:A ring)`; `complex_ring`;
    `io:A->complex`; `kn:B ring`;
    `(f:(complex->complex)->B) o level_n_const`;
    `(f:(complex->complex)->B) level_n_jgen`; `ring_carrier (ke:B ring)`;
    `Ph:(((1->num)->A)#((1->num)->A)->bool)->B`;
    `subfield_generated qf
       (modular_jq (k:A ring) INSERT
        IMAGE (laurent_const k) (ring_carrier k))`;
    `kt:B ring`; `ke:B ring`]
   CURVE_BASE_CHANGE_DEGREE_AND_ZEROS_LE) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; o_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "deg") (LABEL_TAC "zp")) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`;
    `IMAGE (Ph:(((1->num)->A)#((1->num)->A)->bool)->B) (ring_carrier qf)`]
   LEVEL_N_COMPOSITUM_FIXERS) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `qf:(((1->num)->A)#((1->num)->A)->bool)ring` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `modular_jq (k:A ring)` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `gm:mat2` THEN DISCH_TAC THEN
      X_GEN_TAC `u:((1->num)->A)#((1->num)->A)->bool` THEN DISCH_TAC THEN
      USE_THEN "pfix" (MP_TAC o
        SPEC `u:((1->num)->A)#((1->num)->A)->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[level_n_group_fixed] THEN
      DISCH_THEN(MP_TAC o SPECL [`gm:mat2`; `(sg:mat2->B->B) gm`] o
        CONJUNCT2 o CONJUNCT1) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                     `sg:mat2->B->B`; `gm:mat2`]
        LEVEL_N_ACTION_IN_GALOIS_GROUP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        USE_THEN "gs" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fixers") THEN
  USE_THEN "phsub" (MP_TAC o SPEC `ring_0 (k:A ring)`) THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "jnz") THEN
  USE_THEN "phsub" (MP_TAC o SPEC `ring_of_num (k:A ring) 1728`) THEN
  ANTS_TAC THENL [REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "u1in")
   (CONJUNCTS_THEN2 (LABEL_TAC "u1nz") (LABEL_TAC "phu1"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qf:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring)`; `modular_jq (k:A ring)`;
    `modular_jq (k:A ring)`] CURVE_ORD_POS_NEG_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fz0") (LABEL_TAC "fp0")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `qf:(((1->num)->A)#((1->num)->A)->bool)ring`;
    `laurent_const (k:A ring)`; `modular_jq (k:A ring)`;
    `ring_sub (laurent_field k) (modular_jq (k:A ring))
              (ring_of_num (laurent_field k) 1728)`]
   CURVE_ORD_POS_NEG_FINITE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fz1" o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "zp" (MP_TAC o SPEC `modular_jq (k:A ring)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "fk0") (LABEL_TAC "le0"))
   (CONJUNCTS_THEN2 (LABEL_TAC "fkp") (LABEL_TAC "lep"))) THEN
  USE_THEN "zp" (MP_TAC o SPEC
   `ring_sub (laurent_field k) (modular_jq (k:A ring))
             (ring_of_num (laurent_field k) 1728)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fk1") (LABEL_TAC "le1") o
    CONJUNCT1) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_DECOMPOSITION_ZERO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W0:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "pW0")
   (CONJUNCTS_THEN2 (LABEL_TAC "oW0") (LABEL_TAC "dW0")))) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`; `ke:B ring`;
    `{group_zpow modular_group (ring_matrix_mul integer_ring sl2_s sl2_t) n | n
      IN
      (:int)}`;
    `(f:(complex->complex)->B) level_n_jgen`; `Cx(&0)`; `W0:B->bool`]
   LEVEL_N_DOUBLE_COSETS_LE_PLACES) THEN
  ASM_REWRITE_TAC[SL2Z_POWERS_SUBGROUPS; SL2Z_NEG_ID_IN_POWERS] THEN
  DISCH_THEN(LABEL_TAC "dc0" o CONJUNCT2) THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_DECOMPOSITION_1728) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W1:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "pW1")
   (CONJUNCTS_THEN2 (LABEL_TAC "oW1") (LABEL_TAC "dW1")))) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`; `ke:B ring`;
    `{group_zpow modular_group sl2_s n | n IN (:int)}`;
    `(f:(complex->complex)->B) level_n_jgen`; `Cx(&1728)`; `W1:B->bool`]
   LEVEL_N_DOUBLE_COSETS_LE_PLACES) THEN
  ASM_REWRITE_TAC[SL2Z_POWERS_SUBGROUPS; SL2Z_NEG_ID_IN_POWERS] THEN
  DISCH_THEN(LABEL_TAC "dc1" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_inv kn ((f:(complex->complex)->B) level_n_jgen) IN ring_carrier kn`
  (LABEL_TAC "iin") THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub kn (ring_inv kn ((f:(complex->complex)->B) level_n_jgen))
                (ring_0 kn) =
    ring_inv kn (f level_n_jgen)`
  (LABEL_TAC "e0i") THENL [ASM_SIMP_TAC[RING_SUB_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kn:B ring`; `ring_carrier (ke:B ring)`;
    `(f:(complex->complex)->B) level_n_jgen`]
   RING_INV_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ikk") THEN
  MP_TAC(ISPECL [`ke:B ring`; `(f:(complex->complex)->B) level_n_jgen`]
    RING_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tinvke") THEN
  MP_TAC(ISPECL
   [`kn:B ring`; `(f:(complex->complex)->B) level_n_jgen`;
    `IMAGE ((f:(complex->complex)->B) o level_n_const) (:complex)`]
   SUBFIELD_GENERATED_INSERT_RING_INV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[field_of_fractions];
      USE_THEN "ext" (MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "kinv") THEN
  SUBGOAL_THEN
   `{v | curve_place (complex_ring,ke)
          ((f:(complex->complex)->B) o level_n_const) v /\
         &0 < curve_ord ke v (ring_inv kn (f level_n_jgen))} =
    {v | curve_place (complex_ring,ke) (f o level_n_const) v /\
         curve_ord ke v (f level_n_jgen) < &0}`
  (LABEL_TAC "seteq") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `v:B->bool` THEN
    ASM_CASES_TAC
     `curve_place (complex_ring,ke)
        ((f:(complex->complex)->B) o level_n_const) v` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`complex_ring`; `ke:B ring`;
      `(f:(complex->complex)->B) o level_n_const`; `v:B->bool`;
      `(f:(complex->complex)->B) level_n_jgen`] CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`M:num`; `kn:B ring`; `f:(complex->complex)->B`;
                 `sg:mat2->B->B`] LEVEL_N_DECOMPOSITION_INFINITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Wi:B->bool` (CONJUNCTS_THEN2 (LABEL_TAC "pWi")
   (CONJUNCTS_THEN2 (LABEL_TAC "oWi") (LABEL_TAC "dWi")))) THEN
  MP_TAC(ISPECL
   [`M:num`; `G:mat2->bool`; `kn:B ring`; `f:(complex->complex)->B`;
    `sg:mat2->B->B`; `ke:B ring`;
    `{y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
      y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)}`;
    `ring_inv kn ((f:(complex->complex)->B) level_n_jgen)`; `Cx(&0)`;
    `Wi:B->bool`]
   LEVEL_N_DOUBLE_COSETS_LE_PLACES) THEN
  ASM_REWRITE_TAC[SL2Z_TPOW_NEG_SUBGROUP; SL2Z_NEG_ID_IN_POWERS] THEN
  DISCH_THEN(LABEL_TAC "dci" o CONJUNCT2) THEN
  (REPEAT CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THENL
   [EXISTS_TAC
     `CARD {v | curve_place (complex_ring,ke)
                 ((f:(complex->complex)->B) o level_n_const) v /\
                &0 < curve_ord ke v (f level_n_jgen)}`;
    EXISTS_TAC
     `CARD {v | curve_place (complex_ring,ke)
                 ((f:(complex->complex)->B) o level_n_const) v /\
                &0 < curve_ord ke v
                      (ring_sub kn (f level_n_jgen)
                                   (f (level_n_const (Cx(&1728)))))}`;
    EXISTS_TAC
     `CARD {v | curve_place (complex_ring,ke)
                 ((f:(complex->complex)->B) o level_n_const) v /\
                curve_ord ke v (f level_n_jgen) < &0}`] THEN
  ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The main statement: the field of fractions is the fraction ring of the    *)
(* ring of level M, and the base change of the field over the rationals is   *)
(* the field over k.                                                         *)
(* ------------------------------------------------------------------------- *)

let NATCARD_DOUBLE_COSET_LE_CARD_FIBRES_OF_FINRANK_EQ_INDEX = prove
 (`!(k:B ring) (h:real->B) M G.
     algebraically_closed_field k /\
     algebraic_extension (rational_field,k) h /\ ~(M = 0) /\
     G subgroup_of modular_group /\ congruence_subgroup_1 M SUBSET G /\
     modular_jq k IN
     ring_carrier(laurent_base_change (rational_field,k) h
                    (qexp_function_field_c rational_field G)) /\
     extension_degree
      (subfield_generated
         (laurent_base_change (rational_field,k) h
            (qexp_function_field_c rational_field G))
         (modular_jq k INSERT IMAGE (laurent_const k) (ring_carrier k)),
       laurent_base_change (rational_field,k) h
         (qexp_function_field_c rational_field G)) I =
     CARD (group_cosets modular_group {x | x IN G \/ mat2_neg x IN G})
     ==> FINITE {w | curve_place
                      (k,laurent_base_change (rational_field,k) h
                           (qexp_function_field_c rational_field G))
                      (laurent_const k) w /\
                     &0 < curve_ord
                           (laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G)) w
                           (modular_jq k)} /\
         CARD {group_setmul modular_group (right_coset modular_group G x)
                 {group_zpow modular_group
                  (ring_matrix_mul integer_ring sl2_s sl2_t) n | n IN (:int)} |
               x IN group_carrier modular_group} <=
         CARD {w | curve_place
                    (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                    (laurent_const k) w /\
                   &0 < curve_ord
                         (laurent_base_change (rational_field,k) h
                            (qexp_function_field_c rational_field G)) w
                         (modular_jq k)} /\
         FINITE {w | curve_place
                      (k,laurent_base_change (rational_field,k) h
                           (qexp_function_field_c rational_field G))
                      (laurent_const k) w /\
                     &0 < curve_ord
                           (laurent_base_change (rational_field,k) h
                              (qexp_function_field_c rational_field G)) w
                           (ring_sub (laurent_field k) (modular_jq k)
                              (ring_of_num (laurent_field k) 1728))} /\
         CARD {group_setmul modular_group (right_coset modular_group G x)
                 {group_zpow modular_group sl2_s n | n IN (:int)} |
               x IN group_carrier modular_group} <=
         CARD {w | curve_place
                    (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                    (laurent_const k) w /\
                   &0 < curve_ord
                         (laurent_base_change (rational_field,k) h
                            (qexp_function_field_c rational_field G)) w
                         (ring_sub (laurent_field k) (modular_jq k)
                            (ring_of_num (laurent_field k) 1728))} /\
         FINITE {w | curve_place
                      (k,laurent_base_change (rational_field,k) h
                           (qexp_function_field_c rational_field G))
                      (laurent_const k) w /\
                     curve_ord
                      (laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G)) w
                      (modular_jq k) < &0} /\
         CARD {group_setmul modular_group (right_coset modular_group G x)
                 {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                  y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
               x IN group_carrier modular_group} <=
         CARD {w | curve_place
                    (k,laurent_base_change (rational_field,k) h
                         (qexp_function_field_c rational_field G))
                    (laurent_const k) w /\
                   curve_ord
                    (laurent_base_change (rational_field,k) h
                       (qexp_function_field_c rational_field G)) w
                    (modular_jq k) < &0}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_base_change (rational_field,k) (h:real->B)
      (qexp_function_field_c rational_field G) =
    qexp_function_field_c k G`
  SUBST_ALL_TAC THENL
   [MATCH_MP_TAC LAURENT_BASE_CHANGE_QEXP_FUNCTION_FIELD_C THEN
    ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  ALGEBRAIC_IMP_FIELD_EXTENSION;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `G:mat2->bool`;
    `fraction_ring (level_n_ring M)`;
    `ring_fractionate (level_n_ring M)
       {x | ring_regular (level_n_ring M) x}`]
   DOUBLE_COSETS_LE_PLACES_QEXP_FIELD_LEVEL_N) THEN
  ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING;
                  LEVEL_N_RING_INTEGRAL_DOMAIN]);;

the_interface := mg_ram_qbar_saved_interface;;
type_invention_error := mg_ram_qbar_saved_tie;;
