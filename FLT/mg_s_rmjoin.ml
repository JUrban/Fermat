(* ========================================================================= *)
(* The system of the curve in H^1 with coefficients in a subquotient of the  *)
(* functions on the product of the projective lines (MG_S_RM).               *)
(*                                                                           *)
(* For every finite set sq of primes other than 3, every discrete valuation  *)
(* ring os inside the complex numbers with residue field Z/3 and every       *)
(* family wf of submodules wf q of the complex functions on the pairs of     *)
(* lines modulo q with line reductions over os, the box mgs_box sq wf is a   *)
(* submodule under GL2(Z/m), m the product of sq, and has a lattice with a   *)
(* reduction onto a subquotient sa/sb of the functions on mgs_lines sq with  *)
(* values in Z/3 (MG_S_BOX, FLT/mg_s_box.ml). Hence for every                *)
(* semistable curve w with irreducible 3-torsion there are N0, sq, sa, sb    *)
(* and a finite set sp of primes with the system of w in H^1(Gamma_0(N0),    *)
(* sa/sb). The theorem on the box is a statement on lattices alone: the      *)
(* tensor product of the lattices of the wf q is a lattice of the box, and   *)
(* its reduction is the tensor product of the reductions (the reduction of   *)
(* a free module commutes with tensor products). It is applied to wf q =     *)
(* mgs_w1 q N1 f1, whose line reductions are MG_S_THEOREM_T at the ring of   *)
(* MG_S_RING3, with the level (MGS4_LEVEL) and Lemma AN for the box          *)
(* (MGS4_AN_BOX) of FLT/mg_s_rm.ml.                                          *)
(*                                                                           *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file, in which every numeral is typed; the flag is restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

let mg_s_rmjoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_rm.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/mg_s_tensor_maps.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_s_box.ml";;
type_invention_error := true;;

(* ========================================================================= *)
(* THE THEOREM: by the lattice of the box, the system of the curve in H^1    *)
(* with coefficients in a subquotient of the functions on the product of the *)
(* projective lines.                                                         *)
(* ========================================================================= *)

let MG_S_RM = prove
 (`!(k:A ring) w.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\ ec_semistable_model w
       /\ ec_mod_rep_irreducible k w 3
     ==> ?N0 sq sa sb sp.
           ~(N0 = 0) /\ (!q. prime q /\ q divides N0 ==> q = 3) /\
           (3 EXP 2 divides N0 ==> ec_no_inertia_fixed_torsion k w 3) /\
           FINITE sq /\ (!q. q IN sq ==> prime q /\ ~(q = 3)) /\
           FINITE sp /\
           (!l. prime l /\ l divides N0 * nproduct sq (\r. r) ==> l IN sp) /\
           group_submodule (integer_mod_ring 3) (general_linear_group
             (integer_mod_ring (nproduct sq (\r. r))))
             (product_module (mgs_lines sq) (\y:num->int^2->bool. ring_module
               (integer_mod_ring 3)))
             (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq) (mgs_lines
               sq))
             sa /\
           group_submodule (integer_mod_ring 3) (general_linear_group
             (integer_mod_ring (nproduct sq (\r. r))))
             (product_module (mgs_lines sq) (\y:num->int^2->bool. ring_module
               (integer_mod_ring 3)))
             (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq) (mgs_lines
               sq))
             sb /\
           sb SUBSET sa /\
           ml_coeff_eigen N0 (group_carrier(unit_group(integer_mod_ring (N0))))
             (nproduct sq (\r. r))
             (mgs_sq_module (product_module (mgs_lines sq)
               (\y:num->int^2->bool. ring_module (integer_mod_ring 3))) sa sb)
             (mgs_sq_act (product_module (mgs_lines sq) (\y:num->int^2->bool.
               ring_module (integer_mod_ring 3))) sa sb
                (mgs_fun_act (nproduct sq (\r. r)) (mgs_lines_act sq)
                             (mgs_lines sq)))
             sp (ml_theta_int (integer_mod_ring 3) (ec_ap w))`,
 MP_TAC MG_S_BOX THEN
 (let data = [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`;
              `psi:int^2^2->(int#int)^2^2`; `iota:int#int->complex`;
              `N1:num`; `f1:complex->complex`; `N:num`; `b:num->int#int`;
              `h:complex->complex`] in
  DISCH_THEN(LABEL_TAC "box") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:int#int#int#int#int`] MG_S_LT_DATA) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rb:(A->A)->int^2^2`
   (X_CHOOSE_THEN `psi:int^2^2->(int#int)^2^2`
    (X_CHOOSE_THEN `iota:int#int->complex` (X_CHOOSE_THEN `N1:num`
     (X_CHOOSE_THEN `f1:complex->complex` (X_CHOOSE_THEN `N:num`
      (X_CHOOSE_THEN `b:num->int#int` (X_CHOOSE_THEN `h:complex->complex`
        (LABEL_TAC "data"))))))))) THEN
  USE_THEN "data" (fun th -> let d = mgs3_data th in
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i d))
     ["disc",1; "iot",10; "nnz",17; "c9",25]) THEN
  ABBREV_TAC `sq = {q | prime q /\ ~(q = 3) /\ q divides N}` THEN
  ABBREV_TAC `m = nproduct sq (\r:num. r)` THEN
  MP_TAC(ISPECL (data @ [`sq:num->bool`; `m:num`]) MGS4_LEVEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = N DIV m EXP 2` THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["tor"; "sqf"; "sqp"; "mnz"; "nnz0"; "cop"; "nm"; "n3"]
         (CONJUNCTS th))) THEN
  (* the ring, and the line reductions of the types of f1 over it *)
  USE_THEN "iot" (MP_TAC o MATCH_MP MG_S_RING3) THEN
  DISCH_THEN(X_CHOOSE_THEN `os:complex->bool`
   (X_CHOOSE_THEN `pl:complex->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "rr")
       (CONJUNCTS_THEN2 (LABEL_TAC "cube") (LABEL_TAC "plio"))))) THEN
  SUBGOAL_THEN
   `!q. q IN sq
        ==> group_submodule complex_ring
              (general_linear_group (integer_mod_ring q))
              (product_module (ml_line_pairs q)
                 (\pr:(int^2->bool)#(int^2->bool).
                      ring_module complex_ring))
              (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
              (mgs_w1 q N1 f1) /\
            mgs_line_reduction q os (integer_mod_ring 3) pl
              (mgs_w1 q N1 f1)`
  (LABEL_TAC "tq") THENL
   [X_GEN_TAC `q:num` THEN EXPAND_TAC "sq" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL (data @ [`q:num`]) MGST_SIMPLE_TYPE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [mgs_simple_type]);
      MP_TAC(ISPECL (data @ [`q:num`; `os:complex->bool`;
                             `integer_mod_ring 3`; `pl:complex->int`])
        MG_S_THEOREM_T) THEN
      ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR]];
    ALL_TAC] THEN
  (* the lattice of the box *)
  mgs3_use "box" (ISPECL [`sq:num->bool`; `os:complex->bool`;
                          `pl:complex->int`; `\q:num. mgs_w1 q N1 f1`])
  (ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bsub")
   (X_CHOOSE_THEN `sa:((num->int^2->bool)->int)->bool`
    (X_CHOOSE_THEN `sb:((num->int^2->bool)->int)->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "red"))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `sq:num->bool`; `sa:((num->int^2->bool)->int)->bool`;
    `sb:((num->int^2->bool)->int)->bool`;
    `{l | prime l /\ (l divides 6 * N \/ ~ec_good_prime_for w l)}`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN USE_THEN "c9" MATCH_MP_TAC THEN
    USE_THEN "nm" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC MGST_SP_FINITE THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `l:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
    USE_THEN "nm" (SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `6 * n * m EXP 2 = (n * m) * (6 * m)` SUBST1_TAC THENL
     [REWRITE_TAC[EXP_2; MULT_AC];
      MATCH_MP_TAC DIVIDES_RMUL THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "red" (fun th ->
      MP_TAC(ISPECL (data @ [`sq:num->bool`; `m:num`; `os:complex->bool`;
                             `integer_mod_ring 3`; `pl:complex->int`;
                             rand(rator(concl th)); rand(concl th)])
        MGS4_AN_BOX)) THEN
    ASM_REWRITE_TAC[INTEGER_MOD_RING_CHAR]]));;

type_invention_error := mg_s_rmjoin_saved_tie;;
