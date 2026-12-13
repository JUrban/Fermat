(* ========================================================================= *)
(* The system of a semistable curve with irreducible 3-torsion in H^1 with   *)
(* coefficients in a subquotient of the functions on the product of the      *)
(* projective lines over the primes other than 3 of the level: the reduction *)
(* of this statement to the tensor product of the lattices of the types.     *)
(*                                                                           *)
(* The data: mgs_lt_data k w rb psi iota N1 f1 N b h; sq the set of the      *)
(* primes other than 3 that divide N, m their product, N0 = N DIV m EXP 2 (a *)
(* power of 3, prime to m, with N = N0 * m^2).                               *)
(*                                                                           *)
(* MGS4_LEVEL: these facts on the level, and the torus set of the product.   *)
(*                                                                           *)
(* MGS4_AN_BOX: Lemma AN for the form mgs_f0 m h of weight two and the box   *)
(* mgs_box sq (\q. mgs_w1 q N1 f1) of the types of f1: a lattice of the box  *)
(* with a reduction onto a module vm with the action ra gives the system of  *)
(* the curve in H^1(Gamma_0(N0), vm), for every ring of residue              *)
(* characteristic 3 on which iota followed by the residue map is lt_red.     *)
(*                                                                           *)
(* The two theorems are applied in FLT/mg_s_rmjoin.ml (MG_S_RM), with        *)
(* the box of the family wf q = mgs_w1 q N1 f1, whose line reductions are    *)
(* MG_S_THEOREM_T at the ring of MG_S_RING3.                                 *)
(*                                                                           *)
(* Loading. The needs line brings the line reduction at one prime with the   *)
(* files under it. type_invention_error is off for the needs line and on for *)
(* the text of this file, which is read under prioritize_num with every      *)
(* numeral typed; the interface and the flag are restored at the end.        *)
(* ========================================================================= *)

let mg_s_rm_saved_invention = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_theoremt.ml";;
type_invention_error := false;;
needs "FLT/mg_s_ltjoin.ml";;

let mg_s_rm_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* The level: N = N0 * m^2 with N0 a power of 3 and m the product of the     *)
(* primes other than 3 of N.                                                 *)
(* ========================================================================= *)

let MGS4_LEVEL = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h sq m.
        mgs_lt_data k w rb psi iota N1 f1 N b h /\
        sq = {q | prime q /\ ~(q = 3) /\ q divides N} /\
        m = nproduct sq (\r. r)
        ==> mgs_torus_set m (mgs_pairs sq) (mgs_pairs_acts sq)
              (mgs_pairs_base sq) /\
            FINITE sq /\ (!q. q IN sq ==> prime q /\ ~(q = 3)) /\
            ~(m = 0) /\ ~(N DIV m EXP 2 = 0) /\
            coprime(m,N DIV m EXP 2) /\ N DIV m EXP 2 * m EXP 2 = N /\
            (!q. prime q /\ q divides N DIV m EXP 2 ==> q = 3)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sqd") SUBST1_TAC)) THEN
  FIRST_ASSUM(fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["n1d",12; "ram",16; "nnz",17; "n1n",18; "nq3",19]) THEN
  SUBGOAL_THEN `!q. q IN sq <=> prime q /\ ~(q = 3) /\ q divides N`
  (LABEL_TAC "sqm") THENL
   [USE_THEN "sqd" SUBST1_TAC THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`N1:num`; `N:num`; `sq:num->bool`;
                `nproduct sq (\r:num. r)`] MGSF_LEVEL_SQUARES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ram" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  REMOVE_THEN "sqd" (K ALL_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `n:num` (fun th ->
    let c = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 c; el 2 c] THEN
    LABEL_TAC "nm" (SYM(el 1 c)) THEN
    USE_THEN "sqm" (fun mth ->
      LABEL_TAC "sqn" (REWRITE_RULE[mth] (el 3 c)))))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `sq:num->bool` MGSP_NPRODUCT_PRIMES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MG_S_PRODUCT_TORUS THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    SIMP_TAC[];
    MP_TAC(ISPECL [`\r:num. r`; `n:num`; `sq:num->bool`]
      (CONJUNCT2 COPRIME_NPRODUCT_EQ)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `r:num` THEN
    DISCH_THEN(fun th -> USE_THEN "sqn" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[PRIME_COPRIME_EQ];
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `q = 3` THEN ASM_REWRITE_TAC[] THEN
    mgs3_use "sqn" (SPEC `q:num`) (ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[] THEN USE_THEN "nm" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Lemma AN for the form of weight two of the data and the box of the types  *)
(* of f1 at the primes other than 3 of the level.                            *)
(* ========================================================================= *)

let MGS4_AN_BOX = prove
 (`!(k:A ring) w rb psi iota N1 f1 N b h sq m os (kf:K ring) pl
    (vm:B group#(K->B->B)) ra.
     mgs_lt_data k w rb psi iota N1 f1 N b h /\
     sq = {q | prime q /\ ~(q = 3) /\ q divides N} /\
     m = nproduct sq (\r. r) /\
     mgs_res_ring os kf pl /\ ring_char kf = 3 /\
     (!x. iota x IN os /\ pl(iota x) = ring_of_int kf (lt_red x)) /\
     group_submodule complex_ring
       (general_linear_group (integer_mod_ring m))
       (product_module (mgs_pairs sq)
          (\x:num->(int^2->bool)#(int^2->bool). ring_module complex_ring))
       (mgs_fun_act m (mgs_pairs_acts sq) (mgs_pairs sq))
       (mgs_box sq (\q. mgs_w1 q N1 f1)) /\
     mgs_lattice_reduction m (mgs_pairs sq) (mgs_pairs_acts sq) os kf pl
       (mgs_box sq (\q. mgs_w1 q N1 f1)) vm ra
     ==> ml_coeff_eigen (N DIV m EXP 2)
           (group_carrier(unit_group(integer_mod_ring (N DIV m EXP 2)))) m
           vm ra
           {l | prime l /\ (l divides 6 * N \/ ~ec_good_prime_for w l)}
           (ml_theta_int kf (ec_ap w))`,
  let data = [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
              `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
              `N1:num`; `f1:complex->complex`; `N:num`; `b:num->int#int`;
              `h:complex->complex`] in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "data") (CONJUNCTS_THEN2
   (LABEL_TAC "sqd") (CONJUNCTS_THEN2 (LABEL_TAC "md")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)))) THEN
  USE_THEN "data" (fun dth -> USE_THEN "sqd" (fun sth ->
   USE_THEN "md" (fun mth ->
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["tor"; "sqf"; "sqp"; "mnz"; "nnz"; "cop"; "nm"; "n3"]
          (CONJUNCTS(MATCH_MP MGS4_LEVEL (CONJ dth (CONJ sth mth))))) THEN
    MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["f0c"; "f01"; "f0i"; "f0h"]
          (CONJUNCTS(MATCH_MP MG_S_F0_FORM
            (CONJ dth (REWRITE_RULE[sth] mth))))) THEN
    LABEL_TAC "f0t"
     (MATCH_MP MG_S_F0_TYPE_BOX (CONJ dth (CONJ sth mth)))))) THEN
  REMOVE_THEN "sqd" (K ALL_TAC) THEN REMOVE_THEN "md" (K ALL_TAC) THEN
  ABBREV_TAC `n = N DIV m EXP 2` THEN
  SUBGOAL_THEN
   `ring_homomorphism (integer_mod_ring 3,kf:K ring) (ring_of_int kf)`
  (LABEL_TAC "emb3") THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                    DIVIDES_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num->(int^2->bool)#(int^2->bool)`,`:P`]
    MG_S_LEMMA_AN) THEN
  MAP_EVERY EXISTS_TAC
   [`mgs_pairs sq`; `mgs_pairs_acts sq`; `mgs_pairs_base sq`;
    `os:complex->bool`; `kf:K ring`; `pl:complex->K`;
    `mgs_box sq (\q. mgs_w1 q N1 f1)`; `mgs_f0 m h`;
    `\l:num. (iota:int#int->complex) (b l)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN
    USE_THEN "f0i" (X_CHOOSE_THEN `x:int#int` SUBST1_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (MP_TAC o REWRITE_RULE[DE_MORGAN_THM]) ASSUME_TAC)) THEN
    DISCH_THEN(DISJ_CASES_THEN2
     (fun th -> MP_TAC th THEN ASM_REWRITE_TAC[]) STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(l divides 3 * N)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `2` o MATCH_MP DIVIDES_LMUL) THEN
      ASM_REWRITE_TAC[ARITH_RULE `2 * 3 * N = 6 * N`];
      ALL_TAC] THEN
    MP_TAC(ISPECL (data @ [`l:num`]) MGS3_B_CONGRUENCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[MLDICT_THETA_INT_INL] THEN
      USE_THEN "emb3" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
      X_GEN_TAC `j:num` THEN
      mgs3_use "f0h" (SPECL [`l:num`; `j:num`])
      (ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:int#int` SUBST1_TAC) THEN
      MATCH_MP_TAC MGS3_RES_RING_SIX THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_rm_saved_interface;;
type_invention_error := mg_s_rm_saved_invention;;
