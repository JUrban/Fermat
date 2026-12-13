(* ========================================================================= *)
(* Double cosets and the pair of groups Gamma_1(N q) inside Gamma_1(N) INTER *)
(* Gamma_0(N q), for a prime q that does not divide N.                       *)
(*                                                                           *)
(* General lemma, for subgroups hs, ts of a group G0 and the double cosets   *)
(* hs x ts written as group_setmul G0 (right_coset G0 hs x) ts:              *)
(*                                                                           *)
(*   GROUP_DOUBLE_COSETS_CARD_MUL_LE   for subgroups ks inside hs, when a    *)
(*       conjugate x y x^-1 of an element y of ts that lies in hs lies in    *)
(*       ks, and rs is a finite set of elements of hs in pairwise different  *)
(*       double cosets ks a ks:  CARD rs * #(hs \ G0 / ts) <=                *)
(*       #(ks \ G0 / ts).                                                    *)
(*                                                                           *)
(* The groups: with GD = Gamma_1(N) INTER Gamma_0(N q), G1 = Gamma_1(N q)    *)
(* and the group TT of the matrices +-T^n,                                   *)
(*                                                                           *)
(*   X1X0_GROUP_FACTS   GD is a subgroup of finite index that contains G1,   *)
(*       the principal congruence subgroup of level N q, and T;              *)
(*   X1X0_EQ_GAMMAH   GD is the group Gamma_H of the residues d modulo N q   *)
(*       that are prime to N q and congruent to 1 modulo N;                  *)
(*   X1X0_CONJ_TPOW_IN_GAMMA1   a conjugate of an element of TT that lies in *)
(*       GD lies in G1 (5 <= N: its trace is 2, and then its diagonal is 1   *)
(*       modulo q);                                                          *)
(*   X1X0_DOUBLE_COSETS_CARD_LE   (q - 1) #(GD \ SL2(Z) / TT) <=             *)
(*       #(G1 \ SL2(Z) / TT): the quotient GD / G1 acts freely on the double *)
(*       cosets of G1.                                                       *)
(*                                                                           *)
(* A count of zeros on a curve:                                              *)
(*   CURVE_ZEROS_CARD_MUL_LE   if every zero of x - a has order at least m,  *)
(*       then m times the number of the zeros is at most [l : k(x)].         *)
(* ========================================================================= *)

let mg_ig_unr_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/curvezeros.ml";;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;

let mg_ig_unr_base_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Double cosets hs x ts in a group.                                         *)
(* ------------------------------------------------------------------------- *)

(* If the conjugates of ts that meet hs lie in ks, then every double coset   *)
(* hs x ts holds at least CARD rs double cosets ks x ts, for a set rs of     *)
(* elements of hs in pairwise different double cosets ks a ks.               *)

let GROUP_DOUBLE_COSETS_CARD_MUL_LE = prove
 (`!G0 (hs:A->bool) ks ts rs.
        ks subgroup_of G0 /\ hs subgroup_of G0 /\ ts subgroup_of G0 /\
        ks SUBSET hs /\ rs SUBSET hs /\ FINITE rs /\
        FINITE {group_setmul G0 (right_coset G0 ks x) ts |
                x | x IN group_carrier G0} /\
        FINITE {group_setmul G0 (right_coset G0 hs x) ts |
                x | x IN group_carrier G0} /\
        (!x y. x IN group_carrier G0 /\ y IN ts /\
               group_mul G0 (group_mul G0 x y) (group_inv G0 x) IN hs
               ==> group_mul G0 (group_mul G0 x y) (group_inv G0 x) IN ks) /\
        (!a b c d. a IN rs /\ b IN rs /\ c IN ks /\ d IN ks /\
                   a = group_mul G0 (group_mul G0 c b) d
                   ==> a = b)
        ==> CARD rs *
            CARD {group_setmul G0 (right_coset G0 hs x) ts |
                  x | x IN group_carrier G0} <=
            CARD {group_setmul G0 (right_coset G0 ks x) ts |
                  x | x IN group_carrier G0}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
  DISCH_THEN(fun th ->
    let l1,l2 = chop_list 8 (CONJUNCTS th) in
    MAP_EVERY ASSUME_TAC l1 THEN LABEL_TAC "free" (hd l2) THEN
    LABEL_TAC "indep" (hd(tl l2))) THEN
  SUBGOAL_THEN
   `(!x:A. x IN ks ==> x IN hs) /\ (!x:A. x IN rs ==> x IN hs) /\
    (!x:A. x IN hs ==> x IN group_carrier G0) /\
    (!x:A. x IN ts ==> x IN group_carrier G0)`
  (CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2")
    (CONJUNCTS_THEN2 (LABEL_TAC "s3") (LABEL_TAC "s4")))) THENL
   [MAP_EVERY (MP_TAC o ASSUME)
     [`(rs:A->bool) SUBSET hs`; `(ks:A->bool) SUBSET hs`;
      `(hs:A->bool) subgroup_of G0`; `(ts:A->bool) subgroup_of G0`] THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rp. !dc. dc IN IMAGE (\x:A. group_setmul G0 (right_coset G0 hs x) ts)
                          (group_carrier G0)
              ==> rp dc IN group_carrier G0 /\
                  group_setmul G0 (right_coset G0 hs (rp dc)) ts = dc`
  (X_CHOOSE_THEN `rp:(A->bool)->A` (LABEL_TAC "rp")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC
   `CARD(IMAGE (\p:A#(A->bool).
                  group_setmul G0
                   (right_coset G0 ks (group_mul G0 (FST p) (rp (SND p)))) ts)
               (rs CROSS
                IMAGE (\x:A. group_setmul G0 (right_coset G0 hs x) ts)
                      (group_carrier G0)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`rs:A->bool`;
      `IMAGE (\x:A. group_setmul G0 (right_coset G0 hs x) ts)
             (group_carrier G0)`] CARD_CROSS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    (CONJ_TAC THENL
      [ALL_TAC; MATCH_MP_TAC FINITE_CROSS THEN ASM_REWRITE_TAC[]]) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `da:A->bool`; `b:A`; `db:A->bool`] THEN
    REWRITE_TAC[FST; SND] THEN STRIP_TAC;
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `da:A->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `group_mul G0 a (rp (da:A->bool)):A` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN
    REMOVE_THEN "rp" (MP_TAC o SPEC `da:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "s3" MATCH_MP_TAC THEN
    USE_THEN "s2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "rp" (fun th ->
    MP_TAC(SPEC `da:A->bool` th) THEN MP_TAC(SPEC `db:A->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "edb")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eda")) THEN
  SUBGOAL_THEN
   `(a:A) IN hs /\ b IN hs /\ a IN group_carrier G0 /\
    b IN group_carrier G0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["s2"; "s3"] THEN
    MAP_EVERY (MP_TAC o ASSUME) [`(a:A) IN rs`; `(b:A) IN rs`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G0:A group`; `ks:A->bool`; `ts:A->bool`;
    `group_mul G0 b (rp (db:A->bool)):A`;
    `group_mul G0 a (rp (da:A->bool)):A`] GROUP_SETMUL_RIGHT_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC GROUP_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "eq"))))) THEN
  SUBGOAL_THEN
   `(c:A) IN hs /\ c IN group_carrier G0 /\ d IN group_carrier G0`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun l -> USE_THEN l MP_TAC) ["s1"; "s3"; "s4"] THEN
    MAP_EVERY (MP_TAC o ASSUME) [`(c:A) IN ks`; `(d:A) IN ts`] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:A. u IN hs /\ v IN hs
            ==> group_mul G0 u v IN hs /\ group_inv G0 u IN hs`
  (LABEL_TAC "hg") THENL
   [MP_TAC(ASSUME `(hs:A->bool) subgroup_of G0`) THEN
    REWRITE_TAC[subgroup_of] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `da:A->bool = db` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL
     [`G0:A group`; `hs:A->bool`; `ts:A->bool`;
      `(rp:(A->bool)->A) da`; `(rp:(A->bool)->A) db`]
     GROUP_SETMUL_RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`group_mul G0 (group_inv G0 (group_mul G0 c b)) a:A`;
      `group_inv G0 d:A`] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY (MP_TAC o ASSUME)
       [`(a:A) IN hs`; `(b:A) IN hs`; `(c:A) IN hs`] THEN
      USE_THEN "hg" MP_TAC THEN MESON_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[];
      USE_THEN "eq" MP_TAC THEN GROUP_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN USE_THEN "indep" MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`c:A`;
    `group_mul G0 (group_mul G0 (rp (db:A->bool)) d)
                  (group_inv G0 (rp db)):A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "free" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G0 (group_mul G0 (rp (db:A->bool)) d)
                   (group_inv G0 (rp db)):A =
      group_mul G0 (group_inv G0 (group_mul G0 c b)) a`
    SUBST1_TAC THENL
     [USE_THEN "eq" MP_TAC THEN GROUP_TAC;
      MAP_EVERY (MP_TAC o ASSUME)
       [`(a:A) IN hs`; `(b:A) IN hs`; `(c:A) IN hs`] THEN
      USE_THEN "hg" MP_TAC THEN MESON_TAC[]];
    USE_THEN "eq" MP_TAC THEN GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The groups GD = Gamma_1(N) INTER Gamma_0(N q) and G1 = Gamma_1(N q).      *)
(* ------------------------------------------------------------------------- *)

let X1X0_GAMMA1_SUBSET = prove
 (`!N q. congruence_subgroup_1 (N * q) SUBSET
  congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)`,
  REWRITE_TAC[SUBSET; FORALL_MAT2; IN_INTER; IN_GAMMA1;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN INTEGER_TAC);;

let X1X0_GROUP_FACTS = prove
 (`!N q. ~(N = 0) /\ ~(q = 0)
         ==> (congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q))
             subgroup_of modular_group /\
             congruence_subgroup_1 (N * q) SUBSET
                 congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
             principal_congruence_subgroup (N * q) SUBSET
                 congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
             sl2_t IN
                 congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
             FINITE(group_cosets
                    modular_group(congruence_subgroup_1 N INTER
                                  congruence_subgroup_0 (N * q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[X1X0_GAMMA1_SUBSET] THEN
  SUBGOAL_THEN
   `(congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)) subgroup_of
       modular_group`
  ASSUME_TAC THENL
   [SIMP_TAC[SUBGROUP_OF_INTER; SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
             SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `congruence_subgroup_1 (N * q)` THEN
    REWRITE_TAC[X1X0_GAMMA1_SUBSET; GAMMAN_SUBSET_GAMMA1];
    MP_TAC(SPECL [`N:num`; `q:num`] X1X0_GAMMA1_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GSYM MAT2_TPOW_1; CONGRUENCE_SUBGROUP_1_TRANSLATION];
    MATCH_MP_TAC SL2Z_COSETS_FINITE_SUPERGROUP THEN
    EXISTS_TAC `congruence_subgroup_1 (N * q)` THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; X1X0_GAMMA1_SUBSET] THEN
    MP_TAC(SPECL [`N * q:num`; `{1}:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL; MULT_EQ_0] THEN
    SIMP_TAC[]]);;

(* A conjugate of +-T^n that lies in GD lies in G1: for +T^n its lower left  *)
(* entry -n c^2 is divisible by q, so q divides n c and the diagonal entries *)
(* 1 -+ a n c are 1 modulo q; for -T^n the trace is -2, not 2 modulo N.      *)

let X1X0_PRIME_DIVIDES_SQ = prove
 (`!q x y:int. prime q /\ &q divides x * y * y ==> &q divides x * y`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_SIMP_TAC[PRIME_INT_DIVPROD_EQ] THEN CONV_TAC TAUT);;

let X1X0_CONJ_TPOW_POS = prove
 (`!N q a b c d n.
        prime q /\ coprime(N,q) /\ a * d - b * c = &1 /\
        ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_mat2 a b c d)
             (ring_mat2 (&1) n (&0) (&1)))
                 (mat2_adj (ring_mat2 a b c d)) IN
        congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)
        ==> ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_mat2 a b c d)
             (ring_mat2 (&1) n (&0) (&1)))
                     (mat2_adj (ring_mat2 a b c d)) IN
                         congruence_subgroup_1 (N * q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_INTER; IN_GAMMA1;
              IN_CONGRUENCE_SUBGROUP_0_MAT2;
              GSYM INT_OF_NUM_MUL; num_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th ->
    MP_TAC th THEN
    SUBGOAL_THEN `(&q:int) divides n * c` MP_TAC THENL
     [MATCH_MP_TAC X1X0_PRIME_DIVIDES_SQ THEN ASM_REWRITE_TAC[] THEN
      MP_TAC th THEN POP_ASSUM(K ALL_TAC) THEN
      SPEC_TAC(`&q:int`,`r:int`) THEN SPEC_TAC(`&N:int`,`m:int`) THEN
      INTEGER_TAC;
      ALL_TAC]) THEN
  POP_ASSUM(K ALL_TAC) THEN
  SPEC_TAC(`&q:int`,`r:int`) THEN SPEC_TAC(`&N:int`,`m:int`) THEN
  INTEGER_TAC);;

let X1X0_CONJ_TPOW_NEG = prove
 (`!N a b c d n.
        5 <= N /\ a * d - b * c = &1
        ==>
        ~(ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (ring_mat2 a b c d)
           (mat2_neg (ring_mat2 (&1) n (&0) (&1))))
                       (mat2_adj (ring_mat2 a b c d)) IN
                           congruence_subgroup_1 N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mat2_neg; INTEGER_MATRIX_MUL_MAT2; mat2_adj; IN_GAMMA1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN `(&N:int) divides &4` MP_TAC THENL
     [MP_TAC th THEN UNDISCH_TAC `a * d - b * c:int = &1` THEN
      POP_ASSUM(K ALL_TAC) THEN SPEC_TAC(`&N:int`,`m:int`) THEN
      INTEGER_TAC;
      REWRITE_TAC[GSYM num_divides] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      UNDISCH_TAC `5 <= N` THEN ARITH_TAC]));;

let X1X0_CONJ_TPOW_IN_GAMMA1 = prove
 (`!N q x t.
        5 <= N /\ prime q /\ coprime(N,q) /\
            x IN group_carrier modular_group /\
        t IN
            {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
             y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} /\
        ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x t)
            (mat2_adj x) IN
        congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q)
        ==> ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x t)
            (mat2_adj x) IN congruence_subgroup_1 (N * q)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `x:mat2` (cases "mat2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
   (X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN `d:int` SUBST1_TAC)))) THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; IN_ELIM_THM; IN_INTER] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:int` DISJ_CASES_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [MATCH_MP_TAC X1X0_CONJ_TPOW_POS THEN ASM_REWRITE_TAC[IN_INTER];
    MP_TAC(SPECL [`N:num`; `a:int`; `b:int`; `c:int`; `d:int`; `n:int`]
      X1X0_CONJ_TPOW_NEG) THEN
    ASM_REWRITE_TAC[]]);;

(* The lower right entry modulo q: two elements of GD with the same entry    *)
(* differ by an element of G1; multiplication by elements of G1 does not     *)
(* change it; every unit modulo q occurs.                                    *)

let X1X0_MUL_ADJ_IN_GAMMA1 = prove
 (`!N q x y.
        coprime(N,q) /\
        x IN congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
        y IN congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
        (x$2$2 == y$2$2) (mod &q)
        ==> ring_matrix_mul integer_ring x (mat2_adj y) IN
            congruence_subgroup_1 (N * q)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_MAT2] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; mat2_adj; RING_MAT2_COMPONENT; IN_INTER;
              IN_GAMMA1;
              IN_CONGRUENCE_SUBGROUP_0_MAT2;
              GSYM INT_OF_NUM_MUL; num_coprime] THEN
  SPEC_TAC(`&q:int`,`r:int`) THEN SPEC_TAC(`&N:int`,`m:int`) THEN
  INTEGER_TAC);;

let GAMMA1_MUL_MUL_D_CONG = prove
 (`!N q x y z.
        x IN congruence_subgroup_1 (N * q) /\
            z IN congruence_subgroup_1 (N * q) /\
                y IN congruence_subgroup_0 (N * q)
        ==>
        ((ring_matrix_mul integer_ring (ring_matrix_mul integer_ring x y)
          z)$2$2 == y$2$2) (mod &q)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_MAT2] THEN
  REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_COMPONENT; IN_GAMMA1;
              IN_CONGRUENCE_SUBGROUP_0_MAT2;
              GSYM INT_OF_NUM_MUL] THEN
  SPEC_TAC(`&q:int`,`r:int`) THEN SPEC_TAC(`&N:int`,`m:int`) THEN
  INTEGER_TAC);;

let X1X0_EXISTS_D = prove
 (`!N q u. coprime(N,q) /\ coprime(u,q)
           ==> ?x. x IN
               congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
                   (x$2$2 == &u) (mod &q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[num_coprime; int_coprime] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:int` (X_CHOOSE_THEN `t:int` ASSUME_TAC))
   (X_CHOOSE_THEN `v:int` (X_CHOOSE_THEN `w:int` ASSUME_TAC))) THEN
  EXISTS_TAC
   `(ring_mat2 (&q * t + v * &N * s) (--s * (w + t * (&1 - &u) * (&1 - v)))
     (&N * &q) (&q * t + &u * &N * s):mat2)` THEN
  REWRITE_TAC[IN_INTER; IN_GAMMA1; IN_CONGRUENCE_SUBGROUP_0_MAT2;
              RING_MAT2_COMPONENT;
              GSYM INT_OF_NUM_MUL] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`&u:int`,`uu:int`) THEN SPEC_TAC(`&q:int`,`r:int`) THEN
  SPEC_TAC(`&N:int`,`m:int`) THEN INTEGER_TAC);;

(* The quotient GD / G1, the units modulo q, acts freely on the double       *)
(* cosets G1 x TT: every double coset of GD holds q - 1 of them.             *)

let X1X0_DOUBLE_COSETS_CARD_LE = prove
 (`!N q. 5 <= N /\ prime q /\ coprime(N,q)
         ==> (q - 1) *
             CARD {group_setmul modular_group
                    (right_coset modular_group
                      (congruence_subgroup_1 N INTER
                       congruence_subgroup_0 (N * q)) x)
                    {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                     y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group} <=
             CARD {group_setmul modular_group
                    (right_coset modular_group (congruence_subgroup_1 (N * q))
                     x)
                    {y | ?n. y = ring_mat2 (&1) n (&0) (&1) \/
                     y = mat2_neg (ring_mat2 (&1) n (&0) (&1))} |
                   x IN group_carrier modular_group}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `5 <= N` THEN ARITH_TAC;
      ASM_MESON_TAC[PRIME_0]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `q:num`] X1X0_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `tg =
       {y | ?n. y = (ring_mat2 (&1) n (&0) (&1):mat2) \/
        y = mat2_neg (ring_mat2 (&1) n (&0) (&1):mat2)}` THEN
  SUBGOAL_THEN `tg subgroup_of modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "tg" THEN
    REWRITE_TAC[SL2Z_SUBGROUP_OF; SL2Z_GROUP; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[MAT2_NEG_IN_SL2Z; MODULAR_GROUP_TRANSLATION];
      EXISTS_TAC `&0:int` THEN REWRITE_TAC[MAT2_TPOW_0];
      GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `n:int` (DISJ_CASES_THEN SUBST1_TAC)) THEN
      EXISTS_TAC `--n:int` THEN
      REWRITE_TAC[mat2_neg; mat2_adj; MAT2_EQ] THEN
      INT_ARITH_TAC;
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `n:int` (DISJ_CASES_THEN SUBST1_TAC))
       (X_CHOOSE_THEN `m:int` (DISJ_CASES_THEN SUBST1_TAC))) THEN
      EXISTS_TAC `n + m:int` THEN
      REWRITE_TAC[mat2_neg; INTEGER_MATRIX_MUL_MAT2; MAT2_EQ] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?gq. !u. 1 <= u /\ u <= q - 1
             ==> gq u IN
                 congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) /\
                 ((gq u)$2$2 == &u) (mod &q)`
  (X_CHOOSE_THEN `gq:num->mat2` (LABEL_TAC "gq")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC X1X0_EXISTS_D THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRIME_COPRIME_LT THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`1 <= u`; `u <= q - 1`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. 1 <= u /\ u <= q - 1 /\ 1 <= v /\ v <= q - 1 /\
          (((gq:num->mat2) u)$2$2 == (gq v)$2$2) (mod &q)
          ==> u = v`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `q:num` THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`1 <= u`; `u <= q - 1`] THEN ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`1 <= v`; `v <= q - 1`] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[num_congruent] THEN
    USE_THEN "gq" (MP_TAC o SPEC `u:num`) THEN
    USE_THEN "gq" (MP_TAC o SPEC `v:num`) THEN
    REMOVE_THEN "gq" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o CONJUNCT2) THEN MP_TAC th) THEN
    UNDISCH_TAC
     `(((gq:num->mat2) u)$2$2 == (gq v)$2$2) (mod &q)` THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!gm. FINITE(group_cosets modular_group gm)
         ==> FINITE {group_setmul modular_group
                      (right_coset modular_group gm x) tg | x | x IN
                          group_carrier modular_group}`
  (LABEL_TAC "fin") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\c:mat2->bool. group_setmul modular_group c tg)
            (group_cosets modular_group gm)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; group_cosets] THEN
    X_GEN_TAC `x:mat2` THEN DISCH_TAC THEN
    EXISTS_TAC `right_coset modular_group gm (x:mat2)` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `x:mat2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
  `FINITE(group_cosets modular_group(congruence_subgroup_1 (N * q)))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`N * q:num`; `{1}:num->bool`] GAMMAH_SL2Z_ARITHMETIC) THEN
    ASM_REWRITE_TAC[ZMOD_UNIT_SUBGROUP_TRIVIAL; GAMMAH_TRIVIAL; MULT_EQ_0] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`modular_group`; `congruence_subgroup_1 N INTER
    congruence_subgroup_0 (N * q)`; `congruence_subgroup_1 (N * q)`;
    `tg:mat2->bool`; `IMAGE (gq:num->mat2) (1..q-1)`]
   GROUP_DOUBLE_COSETS_CARD_MUL_LE) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1; SL2Z_GROUP] THEN
  SUBGOAL_THEN `CARD(IMAGE (gq:num->mat2) (1..q-1)) = q - 1` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`gq:num->mat2`; `1..q-1`] CARD_IMAGE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_NUMSEG] THEN
    X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REMOVE_THEN "gq" (MP_TAC o SPEC `u:num`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG];
    USE_THEN "fin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "fin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_inv modular_group x = mat2_adj (x:mat2)`
    SUBST_ALL_TAC THENL [ASM_MESON_TAC[SL2Z_GROUP]; ALL_TAC] THEN
    MATCH_MP_TAC X1X0_CONJ_TPOW_IN_GAMMA1 THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
    STRIP_TAC THEN AP_TERM_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GAMMA1_MUL_MUL_D_CONG THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "gq" (MP_TAC o SPEC `v:num`) THEN
    ASM_REWRITE_TAC[IN_INTER] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GD is the group Gamma_H of the residues modulo N q that are prime to N q  *)
(* and congruent to 1 modulo N.                                              *)
(* ------------------------------------------------------------------------- *)

let INT_CONG_NUM_LT_EXISTS = prove
 (`!x m. ~(m = 0) ==> ?n. n < m /\ (&n:int == x) (mod &m)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int(x rem &m)` THEN
  MP_TAC(SPECL [`x:int`; `&m:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_LT; INT_OF_NUM_OF_INT; INT_REM_MOD_SELF]);;

let X1X0_EQ_GAMMAH = prove
 (`!N q. ~(N = 0) /\ ~(q = 0) /\ 2 <= N * q
         ==> zmod_unit_subgroup (N * q)
              {d | d < N * q /\ coprime(d,N * q) /\ (d == 1) (mod N)} /\
             (!j. j IN {d | d < N * q /\ coprime(d,N * q) /\
                            (d == 1) (mod N)}
                  ==> j < N * q) /\
             congruence_subgroup_1 N INTER congruence_subgroup_0 (N * q) =
             gammaH (N * q)
              {d | d < N * q /\ coprime(d,N * q) /\ (d == 1) (mod N)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N * q = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[zmod_unit_subgroup; IN_ELIM_THM] THEN
  REWRITE_TAC[num_coprime; num_congruent; GSYM INT_OF_NUM_MUL] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `2 <= N * q` THEN ARITH_TAC;
    CONV_TAC INTEGER_RULE;
    CONV_TAC INTEGER_RULE;
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`&a * &b:int`; `N * q`] INT_CONG_NUM_LT_EXISTS) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&c:int == &a * &b) (mod (&N * &q))`;
      `coprime(&a:int,&N * &q)`; `coprime(&b:int,&N * &q)`;
      `(&a:int == &1) (mod &N)`; `(&b:int == &1) (mod &N)`] THEN
    CONV_TAC INTEGER_RULE;
    X_GEN_TAC `a:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [int_coprime]) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int` ASSUME_TAC)) THEN
    MP_TAC(SPECL [`x:int`; `N * q`] INT_CONG_NUM_LT_EXISTS) THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&b:int == x) (mod (&N * &q))`;
      `&a * x + (&N * &q) * y:int = &1`; `(&a:int == &1) (mod &N)`] THEN
    CONV_TAC INTEGER_RULE;
    SIMP_TAC[];
    REWRITE_TAC[EXTENSION; FORALL_MAT2; IN_INTER; IN_GAMMA1;
                IN_CONGRUENCE_SUBGROUP_0_MAT2;
                IN_GAMMAH; IN_ELIM_THM; GSYM INT_OF_NUM_MUL] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`d:int`; `N * q`] INT_CONG_NUM_LT_EXISTS) THEN
      ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:num` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(&h:int == d) (mod (&N * &q))`; `a * d - b * c:int = &1`;
        `(&N * &q:int) divides c`; `(d:int == &1) (mod &N)`] THEN
      CONV_TAC INTEGER_RULE;
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(d:int == &h) (mod (&N * &q))`; `a * d - b * c:int = &1`;
        `(&N * &q:int) divides c`; `(&h:int == &1) (mod &N)`] THEN
      CONV_TAC INTEGER_RULE]]);;

(* ------------------------------------------------------------------------- *)
(* If every zero of x - a has order at least m, then m times the number      *)
(* of the zeros is at most [l : k(x)].                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_ZEROS_CARD_MUL_LE = prove
 (`!k l (h:A->B) x a m.
        algebraically_closed_field k /\ field_extension (k,l) h /\
        transcendental_over (k,l) h x /\
        finite_extension
         (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I /\
        a IN ring_carrier k /\
        (!w. curve_place (k,l) h w /\
             &0 < curve_ord l w (ring_sub l x (h a))
             ==> &m <= curve_ord l w (ring_sub l x (h a)))
        ==> FINITE {w | curve_place (k,l) h w /\
                        &0 < curve_ord l w (ring_sub l x (h a))} /\
            m * CARD {w | curve_place (k,l) h w /\
                          &0 < curve_ord l w (ring_sub l x (h a))} <=
            extension_degree
             (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`; `a:A`]
    CURVE_ZEROS_SUM_ALGCLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(B->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{w | curve_place (k,l) (h:A->B) w /\
         &0 < curve_ord l w (ring_sub l x (h a))} = s`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  TRANS_TAC INT_LE_TRANS `isum (s:(B->bool)->bool) (\w. &m)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ISUM_CONST] THEN INT_ARITH_TAC;
    MATCH_MP_TAC ISUM_LE THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:B->bool` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]]);;

the_interface := mg_ig_unr_base_saved_interface;;
type_invention_error := mg_ig_unr_base_saved_tie;;
