(* ========================================================================= *)
(* The M-torsion of the Tate curve in q^M over a field of Laurent series     *)
(* k((q)), for every M and a primitive M-th root of unity zt of k: a basis   *)
(* pb, pa in which every point of exponent M has unique coordinates below    *)
(* M, M^2 points in all, and the twist q -> zt q fixes pa and sends pb to    *)
(* pa + pb (MODULAR_TATEBASE_TORSION_BASIS; for M = 1 both points are the    *)
(* point at infinity).                                                       *)
(*                                                                           *)
(* The points are those of the torsion theorem of the Tate curve; that they  *)
(* form a basis is a count: two independent elements of exponent n of an     *)
(* abelian group with at most n^2 elements of exponent n give all of them,   *)
(* each once (GROUP_TORSION_BASIS_OF_INDEPENDENT), and an elliptic curve     *)
(* has at most n^2 points of exponent n. A lemma on SL2(Z): the bottom row   *)
(* of x T (MAT2_MUL_T_BOTTOM_ROW); the integer powers of T in the group are  *)
(* the library's MODULAR_GROUP_ZPOW_T.                                       *)
(* ========================================================================= *)

let mg_ram_poles_tate_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_mod_generic.ml";;
needs "FLT/mg_rb_frobenius.ml";;
type_invention_error := true;;

let mg_ram_poles_tate_saved_interface = !the_interface;;
prioritize_real();; prioritize_num();; prioritize_int();;

(* Terms with the type of Laurent series written Z.                          *)

let mgrpt_lz = inst [`:((1->num)->A)#((1->num)->A)->bool`,`:Z`];;

(* ------------------------------------------------------------------------- *)
(* Two elements P, Q of exponent n of an abelian group that are              *)
(* independent modulo n, in a group with at most n^2 elements of exponent    *)
(* n: these are exactly n^2, and each is                                     *)
(* P^i Q^j for exactly one pair i, j < n.                                    *)
(* ------------------------------------------------------------------------- *)

let INT_DIVIDES_SUB_LT_IMP_EQ = prove
 (`!n i i'. i < n /\ i' < n /\ (&n:int) divides (&i - &i') ==> i = i'`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MAP_EVERY UNDISCH_TAC [`(i:num) < n`; `(i':num) < n`] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN INT_ARITH_TAC);;

let GROUP_TORSION_BASIS_OF_INDEPENDENT = prove
 (`!grp (P:A) Q n.
        abelian_group grp /\
        P IN group_carrier grp /\ Q IN group_carrier grp /\ ~(n = 0) /\
        group_pow grp P n = group_id grp /\
        group_pow grp Q n = group_id grp /\
        (!u v. group_mul grp (group_zpow grp P u) (group_zpow grp Q v) =
               group_id grp
               ==> &n divides u /\ &n divides v) /\
        FINITE {R | R IN group_carrier grp /\
                    group_pow grp R n = group_id grp} /\
        CARD {R | R IN group_carrier grp /\
                  group_pow grp R n = group_id grp} <= n EXP 2
        ==> CARD {R | R IN group_carrier grp /\
                      group_pow grp R n = group_id grp} = n EXP 2 /\
            (!R. R IN group_carrier grp /\ group_pow grp R n = group_id grp
                 ==> ?!c. FST c < n /\ SND c < n /\
                          R = group_mul grp (group_pow grp P (FST c))
                                            (group_pow grp Q (SND c)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `tors = {R:A | R IN group_carrier grp /\
                  group_pow grp R n = group_id grp}` THEN
  STRIP_TAC THEN
  ABBREV_TAC `sq = {c:num#num | FST c < n /\ SND c < n}` THEN
  SUBGOAL_THEN `(sq:num#num->bool) HAS_SIZE n EXP 2` MP_TAC THENL
   [SUBGOAL_THEN `sq = {i | i < (n:num)} CROSS {j | j < n}` SUBST1_TAC THENL
     [EXPAND_TAC "sq" THEN
      REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
      REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC HAS_SIZE_CROSS THEN
      REWRITE_TAC[HAS_SIZE_NUMSEG_LT]];
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!c:num#num.
        c IN sq
        ==> group_mul grp (group_pow grp (P:A) (FST c))
                          (group_pow grp Q (SND c)) IN tors`
  (LABEL_TAC "into") THENL
   [EXPAND_TAC "sq" THEN EXPAND_TAC "tors" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `c:num#num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_POW; ABELIAN_GROUP_MUL_POW;
                 GROUP_POW_POW] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_POW; GROUP_POW_ID; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c c':num#num.
        c IN sq /\ c' IN sq /\
        group_mul grp (group_pow grp (P:A) (FST c))
                      (group_pow grp Q (SND c)) =
        group_mul grp (group_pow grp P (FST c'))
                      (group_pow grp Q (SND c'))
        ==> c = c'`
  (LABEL_TAC "inj") THENL
   [EXPAND_TAC "sq" THEN
    REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`&i - &i':int`; `&j - &j':int`]) THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       `group_mul grp (group_zpow grp (P:A) (&i - &i'))
                      (group_zpow grp Q (&j - &j')) =
        group_mul grp
         (group_mul grp (group_zpow grp P (&i)) (group_zpow grp Q (&j)))
         (group_inv grp
           (group_mul grp (group_zpow grp P (&i'))
                          (group_zpow grp Q (&j'))))`
      SUBST1_TAC THENL
       [REWRITE_TAC[INT_SUB] THEN
        ASM_SIMP_TAC[TORSION_PLANE_INV; FRC_LIN_MUL];
        ASM_SIMP_TAC[GROUP_NPOW; GROUP_MUL_RINV; GROUP_MUL; GROUP_POW]];
      ASM_SMT_TAC[INT_DIVIDES_SUB_LT_IMP_EQ]];
    ALL_TAC] THEN
  ABBREV_TAC
   `im = IMAGE (\c:num#num. group_mul grp (group_pow grp (P:A) (FST c))
                                         (group_pow grp Q (SND c))) sq` THEN
  SUBGOAL_THEN `(im:A->bool) SUBSET tors` ASSUME_TAC THENL
   [EXPAND_TAC "im" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "into" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\c:num#num. group_mul (grp:A group) (group_pow grp (P:A) (FST c))
                                         (group_pow grp Q (SND c))`;
    `sq:num#num->bool`] CARD_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`im:A->bool`; `tors:A->bool`] CARD_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CARD(tors:A->bool) = n EXP 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM LE_ANTISYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!R:A. R IN tors
          ==> ?c:num#num. c IN sq /\
                          R = group_mul grp (group_pow grp P (FST c))
                                            (group_pow grp Q (SND c))`
  (LABEL_TAC "onto") THENL
   [SUBGOAL_THEN `im:A->bool = tors` (SUBST1_TAC o SYM) THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "im" THEN REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `R:A` THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [USE_THEN "onto" (MP_TAC o SPEC `R:A`) THEN ANTS_TAC THENL
     [EXPAND_TAC "tors" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    EXPAND_TAC "sq" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`c:num#num`; `c':num#num`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN EXPAND_TAC "sq" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The M-torsion of the Tate curve in q^M over k((q)), for every M and a     *)
(* primitive M-th root of unity zt: a basis pb, pa (the points of the slot   *)
(* 1 and of zt; for M = 1 the point at infinity), M^2 points in all, and     *)
(* the twist q -> zt q fixes pa and sends pb to pa + pb.                     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_TATEBASE_TORSION_BASIS = prove
 (`!(k:A ring) M zt.
        field k /\ ~(M = 0) /\ zt IN ring_carrier k /\ ring_order k zt = M
        ==> ?pa pb.
              pa IN ec_points (modular_tatebase k M) /\
              pb IN ec_points (modular_tatebase k M) /\
              group_pow (ec_group (modular_tatebase k M)) pa M = NONE /\
              group_pow (ec_group (modular_tatebase k M)) pb M = NONE /\
              (!R. R IN ec_points (modular_tatebase k M) /\
                   group_pow (ec_group (modular_tatebase k M)) R M = NONE
                   ==> ?!c. FST c < M /\ SND c < M /\
                            R = group_mul (ec_group (modular_tatebase k M))
                                 (group_pow (ec_group (modular_tatebase k M))
                                            pb (FST c))
                                 (group_pow (ec_group (modular_tatebase k M))
                                            pa (SND c))) /\
              FINITE {R | R IN ec_points (modular_tatebase k M) /\
                          group_pow (ec_group (modular_tatebase k M)) R M =
                          NONE} /\
              CARD {R | R IN ec_points (modular_tatebase k M) /\
                        group_pow (ec_group (modular_tatebase k M)) R M =
                        NONE} = M EXP 2 /\
              ec_map (laurent_qtwist k zt) pa = pa /\
              ec_map (laurent_qtwist k zt) pb =
              group_mul (ec_group (modular_tatebase k M)) pa pb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_GROUP) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `gt = ec_group (modular_tatebase (k:A ring) M)` THEN
  DISCH_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car" o SYM)
   (CONJUNCTS_THEN2 (LABEL_TAC "idn") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `?pa pb. pa IN group_carrier gt /\ pb IN group_carrier gt /\
            group_pow gt pa M = group_id gt /\
            group_pow gt pb M = group_id gt /\
            (!u v. group_mul gt (group_zpow gt pb u) (group_zpow gt pa v) =
                   group_id gt
                   ==> &M divides u /\ &M divides v) /\
            ec_map (laurent_qtwist (k:A ring) zt) pa = pa /\
            ec_map (laurent_qtwist k zt) pb = group_mul gt pa pb`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `M = 1` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MAP_EVERY EXISTS_TAC
       [mgrpt_lz `NONE:(Z#Z)option`; mgrpt_lz `NONE:(Z#Z)option`] THEN
      REWRITE_TAC[ec_map] THEN
      REMOVE_THEN "idn" (fun th -> REWRITE_TAC[GSYM th]) THEN
      SIMP_TAC[GROUP_ID; GROUP_POW_ID; GROUP_MUL_LID; INT_DIVIDES_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `zt:A`]
      EXISTS_POINT_TATEBASE_QTWIST_EQ_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC [`~(M = 0)`; `~(M = 1)`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [mgrpt_lz `xa:Z`; mgrpt_lz `ya:Z`; mgrpt_lz `xb:Z`; mgrpt_lz `yb:Z`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [mgrpt_lz `SOME(xa:Z,ya:Z)`; mgrpt_lz `SOME(xb:Z,yb:Z)`] THEN
    ASM_REWRITE_TAC[ec_map] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:int`; `u:int`]) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [abelian_group]) THEN
      ASM_SIMP_TAC[GROUP_ZPOW];
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [mgrpt_lz `pa:(Z#Z)option`; mgrpt_lz `pb:(Z#Z)option`] THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] MODULAR_TATEBASE_ELLIPTIC) THEN
  MP_TAC(ISPECL [`k:A ring`; `M:num`] RING_HOMOMORPHISM_LAURENT_QEXPAND) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_TAC THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `laurent_qexpand k M (ring_1 (laurent_field k)) IN
    ring_carrier (laurent_field (k:A ring)) /\
    laurent_qexpand k M (ring_0 (laurent_field k)) IN
    ring_carrier (laurent_field k) /\
    laurent_qexpand k M (laurent_ofint k modular_tatea4) IN
    ring_carrier (laurent_field k) /\
    laurent_qexpand k M (laurent_ofint k modular_tatea6) IN
    ring_carrier (laurent_field k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_1; RING_0;
                  LAURENT_OFINT_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (k:A ring)`;
    `laurent_qexpand (k:A ring) M (ring_1 (laurent_field k))`;
    `laurent_qexpand (k:A ring) M (ring_0 (laurent_field k))`;
    `laurent_qexpand (k:A ring) M (ring_0 (laurent_field k))`;
    `laurent_qexpand (k:A ring) M (laurent_ofint k modular_tatea4)`;
    `laurent_qexpand (k:A ring) M (laurent_ofint k modular_tatea6)`;
    `M:num`] EC_TORSION_CARD_LE) THEN
  REWRITE_TAC[GSYM modular_tatebase] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{R | R IN group_carrier gt /\ group_pow gt R M = group_id gt} SUBSET
    {p | ec_curve (modular_tatebase (k:A ring) M) p /\
         group_pow gt p M = NONE}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN
    USE_THEN "car" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "idn" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN; modular_tatebase] THEN
    MESON_TAC[EC_POINTS_IMP_CURVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mgrpt_lz
     `FINITE {R | R IN group_carrier (gt:((Z#Z)option)group) /\
                  group_pow gt R M = group_id gt} /\
      CARD {R | R IN group_carrier (gt:((Z#Z)option)group) /\
                group_pow gt R M = group_id gt} <= M EXP 2`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ASM_SMT_TAC[CARD_SUBSET; LE_TRANS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [mgrpt_lz `gt:((Z#Z)option)group`; mgrpt_lz `pb:(Z#Z)option`;
    mgrpt_lz `pa:(Z#Z)option`; `M:num`]
   GROUP_TORSION_BASIS_OF_INDEPENDENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  REMOVE_THEN "idn" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integer powers of T in the group SL2(Z), and the bottom row of x      *)
(* T.                                                                        *)
(* ------------------------------------------------------------------------- *)

let MAT2_MUL_T_BOTTOM_ROW = prove
 (`!(x:int^2^2). (ring_matrix_mul integer_ring x sl2_t)$2$1 = x$2$1 /\
       (ring_matrix_mul integer_ring x sl2_t)$2$2 = x$2$1 + x$2$2`,
  REWRITE_TAC[FORALL_MAT2; INTEGER_MATRIX_MUL_MAT2; sl2_t; RING_MAT2_COMPONENT]
  THEN
  INT_ARITH_TAC);;

the_interface := mg_ram_poles_tate_saved_interface;;
type_invention_error := mg_ram_poles_tate_saved_tie;;
