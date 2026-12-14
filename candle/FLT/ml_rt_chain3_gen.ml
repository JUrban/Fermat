(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE GENERATORS OF THE RINGS OF A   *)
(* TAYLOR-WILES LEVEL, UNDER THE FRAME OF A CHAIN OF HECKE RINGS.            *)
(*                                                                           *)
(* CHAIN3_GEN: let r be a residual representation of the Galois group of an  *)
(* algebraic closure qb of the rationals over a finite field k of odd        *)
(* characteristic p, absolutely irreducible, with eigenvalues in k,          *)
(* absolutely irreducible on the subgroups of index 2, such that p^2 does    *)
(* not divide the order of its image; N a level and Smin a set of primes     *)
(* such that the primes of N are in Smin, no square of a prime divides N,    *)
(* the primes of Smin other than p divide N and r is ramified at them, and r *)
(* is unramified at the primes outside Smin; cp = 0 and p prime to N, or     *)
(* cp = 1 and p a divisor of N. Then there is a number rr such that for      *)
(* every n >= 1 there is a Taylor-Wiles set Q of level n with rr primes,     *)
(* away from a given finite set, for which every finite local algebra over   *)
(* the coefficient ring l with a lift of r of the type (Smin,Q,{},zl,cp)     *)
(* whose traces separate the points in the dual numbers is a quotient of     *)
(* the power series ring over l in rr variables; and this for test rings of  *)
(* three types at once. It is ML_GEN_PROVER of FLT/ml_q_psigen.ml in         *)
(* the hypotheses that the chains of Hecke rings supply: the two clauses on  *)
(* the ramification of r at the primes of N and outside N p are derived      *)
(* from those on Smin.                                                       *)
(*                                                                           *)
(* The statement is built from the conclusion of ML_GEN_PROVER. No constant  *)
(* is defined. The file pins the numeral priorities after its needs line and *)
(* restores the interface of the parser and the flag type_invention_error at *)
(* its end.                                                                  *)
(* ========================================================================= *)

let ml_rt_chain3_gen_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ML_GEN_PROVER; in its closure ml_lift_type (FLT/ml_rt_defs.ml),           *)
(* tw_set, qbar_setting, galois_rep_unramified_at.                           *)
needs "FLT/ml_q_psigen.ml";;
type_invention_error := true;;

let ml_rt_chain3_gen_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The hypotheses: the frame (seventeen clauses of ML_GEN_PROVER, letter for *)
(* letter), then the level against Smin, the ramification of r against Smin, *)
(* and the clause on cp, p and the level.                                    *)
(* ------------------------------------------------------------------------- *)

let mlc7_gen_ante =
 `prime p /\ ~(p = 2) /\ field (k:K ring) /\ FINITE(ring_carrier k) /\
  ring_char k = p /\ qbar_setting (qb:A ring) /\
  FINITE (Sg:(A->bool)->bool) /\ FINITE (sp:num->bool) /\
  residual_galois_rep (subfield_generated qb {},qb) I k
    (r:(A->A)->K^2^2) /\
  galois_rep_absolutely_irreducible (subfield_generated qb {},qb) I k r /\
  (!s. s IN group_carrier
             (galois_group (subfield_generated qb {},qb) I)
       ==> ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                 ring_matrix_trace k (r s) = ring_add k x y /\
                 ring_matrix_det k (r s) = ring_mul k x y) /\
  (!u. u subgroup_of galois_group (subfield_generated qb {},qb) I /\
       {left_coset (galois_group (subfield_generated qb {},qb) I) s u |
        s | s IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)}
       HAS_SIZE 2
       ==> absolutely_irreducible_group_module k
             (subgroup_generated
                (galois_group (subfield_generated qb {},qb) I) u)
             (free_module k {i | i < dimindex(:2)})
             (matrix_action k r)) /\
  ~(N = 0) /\
  ~(p EXP 2 divides
    CARD(IMAGE (matrix_action k r)
           (group_carrier
              (galois_group (subfield_generated qb {},qb) I)))) /\
  residue_map ((l:L ring),k) (pl:L->K) /\ noetherian_ring l /\
  adically_complete l (ring_kernel (l,k) pl) /\
  (!q. prime q /\ q divides N ==> q IN (Smin:num->bool)) /\
  (!q. prime q ==> ~(q EXP 2 divides N)) /\
  (!q. q IN Smin /\ ~(q = p) ==> prime q /\ q divides N) /\
  (!q. q IN Smin /\ ~(q = p)
       ==> ~galois_rep_unramified_at (subfield_generated qb {},qb) I
              (general_linear_group k) r q) /\
  (!q. prime q /\ ~(q IN Smin)
       ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
             (general_linear_group k) r q) /\
  ((cp:num) = 0 /\ ~(p divides N) \/
   cp = 1 /\ p divides N /\ ~(p EXP 2 divides N))`;;

let mlc7_gen_tm =
  let tm = mk_imp(mlc7_gen_ante,
                  rand(snd(strip_forall(concl ML_GEN_PROVER)))) in
  list_mk_forall(sort Term.(<) (frees tm),tm);;

let CHAIN3_GEN = prove
 (mlc7_gen_tm,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cj = CONJUNCTS th in
    let a,b = chop_list (length cj - 6) cj in
    MAP_EVERY ASSUME_TAC a THEN
    MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
      (zip ["sm1"; "sqf"; "sm2"; "ram"; "unr"; "cpc"] b)) THEN
  MATCH_MP_TAC ML_GEN_PROVER THEN EXISTS_TAC `N:num` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "unr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(q divides N * p)` THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `q:num = p` THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN CONV_TAC NUMBER_RULE;
      MATCH_MP_TAC DIVIDES_RMUL THEN
      USE_THEN "sm2" (fun s -> MATCH_MP_TAC(MATCH_MP
       (TAUT `(a /\ b ==> c /\ d) ==> a /\ b ==> d`) (SPEC `q:num` s))) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `w:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "sqf" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "ram" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sm1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `q:num` THEN
    DISCH_THEN(fun th -> USE_THEN "sm2" (fun s ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP s th))));
    X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    USE_THEN "sm1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

the_interface := ml_rt_chain3_gen_saved_interface;;
type_invention_error := ml_rt_chain3_gen_saved_tie;;
