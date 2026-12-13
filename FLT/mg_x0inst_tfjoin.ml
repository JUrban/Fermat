(* ========================================================================= *)
(* THE TORIC AND THE FINITE PART OF THE TORSION OF J_0(N q) AT A PRIME q NOT *)
(* DIVIDING N: THE ASSEMBLY.                                                 *)
(*                                                                           *)
(* k is an algebraic closure of the rationals (through h), (v,m) a valuation *)
(* ring of k with its maximal ideal over q. The statement on the toric and   *)
(* the finite part of the torsion of J_0(N q) asserts subgroups toric n      *)
(* inside fin n of J_0(N q), a number c and maps abq n from fin n into       *)
(* J_0(N) x J_0(N) with fourteen clauses.                                    *)
(*                                                                           *)
(*  - X0NQ_TORIC_FIN_TORSION_OF_HECKE: the statement holds as soon as, in    *)
(*    every setting x0nq_join_setting, toric n = x0nq_toric .. n has the     *)
(*    four clauses on the Hecke operators that are not proved here (a        *)
(*    Frobenius element acts on toric n as the q-th power of the operator at *)
(*    q; that operator is an involution of toric n; the Hecke algebra maps   *)
(*    toric n into itself; abq n commutes with the operators at the primes   *)
(*    not dividing N q). The witnesses are x0nq_toric, x0nq_fin, x0nq_abq of *)
(*    one setting (X0NQ_JOIN_SETTING_EXISTS) and the exponent of             *)
(*    X0NQ_FIXED_TORSION_POW_FIN; the other ten clauses are                  *)
(*    X0NQ_TORIC_FIN_SUBGROUPS, X0NQ_FIN_INERTIA_FIXED,                      *)
(*    X0NQ_INERTIA_MONODROMY_TORIC, X0NQ_TORIC_DECOMPOSITION,                *)
(*    X0NQ_FIN_HECKE, X0NQ_ABQ_HOMOMORPHISM, X0NQ_ABQ_KERNEL,                *)
(*    X0NQ_ABQ_INDEPENDENT and X0NQ_FIXED_TORSION_POW_FIN.                   *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_tfjoin_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_abq.ml";;
type_invention_error := true;;

let mg_x0inst_tfjoin_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The statement on the toric and the finite part of the torsion of          *)
(* J_0(N q), from the four clauses on the Hecke operators in every setting.  *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_FIN_TORSION_OF_HECKE = prove
 (`!(k:B ring) (h:real->B) (N:num) (q:num) v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(N = 0) /\ prime q /\ ~(q divides N) /\
    valuation_lies_over k (v,m) q /\
    (!(kk:(B->bool) ring) red abv sp sppic redbar iota w1 r1 w2 r2 mm adom
      t1 t2 qe wd xs.
        x0nq_join_setting kk k h N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> (!n sg x.
               is_frobenius_at (rational_field,k) h (v,m) q sg /\
               x IN x0nq_toric kk k h N q v red sp mm xs n
               ==> IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg))) x =
                   group_pow (jzero k h (N * q))
                     (hecke_module_bar k h (N * q) (hecke_gen q) x) q) /\
            (!n x. x IN x0nq_toric kk k h N q v red sp mm xs n
                   ==> hecke_module_bar k h (N * q) (hecke_gen q)
                         (hecke_module_bar k h (N * q) (hecke_gen q) x) =
                       x) /\
            (!n t x. t IN ring_carrier hecke_alg /\
                     x IN x0nq_toric kk k h N q v red sp mm xs n
                     ==> hecke_module_bar k h (N * q) t x IN
                         x0nq_toric kk k h N q v red sp mm xs n) /\
            (!n l x. coprime(n,q) /\ prime l /\ ~(l divides N * q) /\
                     x IN x0nq_fin kk k h N q v red sp n
                     ==> x0nq_abq kk k h N q v red sp mm xs n
                           (hecke_module_bar k h (N * q) (hecke_gen l) x) =
                         (hecke_module_bar k h N (hecke_gen l)
                           (FST(x0nq_abq kk k h N q v red sp mm xs n x)),
                          hecke_module_bar k h N (hecke_gen l)
                           (SND(x0nq_abq kk k h N q v red sp mm xs n x)))))
    ==> let jq = jzero k h (N * q)
        and jn = jzero k h N
        and tq = hecke_module_bar k h (N * q)
        and tn = hecke_module_bar k h N
        and gal = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg)))
        and iq = group_carrier(inertia_group (rational_field,k) h
                                 (subring_generated k v) m)
        and dq = group_carrier(decomposition_group (rational_field,k) h m) in
        ?toric fin (c:num) abq.
          (!n. toric n subgroup_of jq /\ fin n subgroup_of jq /\
               toric n SUBSET fin n) /\
          (!n x sg. x IN fin n /\ sg IN iq ==> gal sg x = x) /\
          (!n sg x.
              coprime(n,q) /\ sg IN iq /\ x IN group_carrier jq /\
              group_pow jq x n = group_id jq
              ==> group_mul jq (gal sg x) (group_inv jq x) IN toric n) /\
          (!n sg x. sg IN dq /\ x IN toric n ==> gal sg x IN toric n) /\
          (!n sg x.
              is_frobenius_at (rational_field,k) h (v,m) q sg /\
              x IN toric n
              ==> gal sg x = group_pow jq (tq (hecke_gen q) x) q) /\
          (!n x. x IN toric n
                 ==> tq (hecke_gen q) (tq (hecke_gen q) x) = x) /\
          (!n t x. t IN ring_carrier hecke_alg /\ x IN fin n
                   ==> tq t x IN fin n) /\
          (!n t x. t IN ring_carrier hecke_alg /\ x IN toric n
                   ==> tq t x IN toric n) /\
          (!n. coprime(n,q)
               ==> group_homomorphism
                    (subgroup_generated jq (fin n),prod_group jn jn)
                    (abq n)) /\
          (!n x. coprime(n,q) /\ x IN fin n
                 ==> (abq n x = group_id(prod_group jn jn) <=>
                      x IN toric n)) /\
          (!n n2 x. coprime(n,q) /\ coprime(n2,q) /\
                    x IN fin n /\ x IN fin n2
                    ==> abq n2 x = abq n x) /\
          (!n l x. coprime(n,q) /\ prime l /\ ~(l divides N * q) /\
                   x IN fin n
                   ==> abq n (tq (hecke_gen l) x) =
                       (tn (hecke_gen l) (FST(abq n x)),
                        tn (hecke_gen l) (SND(abq n x)))) /\
          ~(c = 0) /\
          (!n x. coprime(n,q) /\ x IN group_carrier jq /\
                 group_pow jq x n = group_id jq /\
                 (!sg. sg IN iq ==> gal sg x = x)
                 ==> group_pow jq x c IN fin n)`,
  let set_tac th =
    MG_X8_SPECL_TAC
     [Xv "kk"; Xv "k"; Xv "h"; Xv "N"; Xv "q"; Xv "v"; Xv "m"; Xv "red";
      Xv "abv"; Xv "sp"; Xv "sppic"; Xv "redbar"; Xv "iota"; Xv "w1";
      Xv "r1"; Xv "w2"; Xv "r2"; Xv "mm"; Xv "adom"; Xv "t1"; Xv "t2";
      Xv "qe"; Xv "wd"; Xv "xs"] th THEN
    ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC]
  and ten = [Xv "kk"; Xv "k"; Xv "h"; Xv "N"; Xv "q"; Xv "v"; Xv "red";
             Xv "sp"; Xv "mm"; Xv "xs"]
  and eight = [Xv "kk"; Xv "k"; Xv "h"; Xv "N"; Xv "q"; Xv "v"; Xv "red";
               Xv "sp"] in
  REPEAT GEN_TAC THEN INTRO_TAC "ac alg nz pq nd vl hyp" THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `N:num`; `q:num`; `v:B->bool`;
                 `m:B->bool`] X0NQ_JOIN_SETTING_EXISTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `kk:(B->bool) ring`
   (REPEAT_TCL CHOOSE_THEN (LABEL_TAC "set"))) THEN
  USE_THEN "set" (fun set -> USE_THEN "hyp" (fun hyp ->
    MP_TAC(MATCH_MP hyp set))) THEN
  INTRO_TAC "c5 c6 c8 c12" THEN
  set_tac X0NQ_TORIC_FIN_SUBGROUPS THEN DISCH_THEN(LABEL_TAC "c1") THEN
  set_tac X0NQ_FIN_INERTIA_FIXED THEN DISCH_THEN(LABEL_TAC "c2") THEN
  set_tac X0NQ_INERTIA_MONODROMY_TORIC THEN DISCH_THEN(LABEL_TAC "c3") THEN
  set_tac X0NQ_TORIC_DECOMPOSITION THEN DISCH_THEN(LABEL_TAC "c4") THEN
  set_tac X0NQ_FIN_HECKE THEN DISCH_THEN(LABEL_TAC "c7") THEN
  set_tac X0NQ_ABQ_HOMOMORPHISM THEN DISCH_THEN(LABEL_TAC "c9") THEN
  set_tac X0NQ_ABQ_KERNEL THEN DISCH_THEN(LABEL_TAC "c10") THEN
  set_tac X0NQ_ABQ_INDEPENDENT THEN DISCH_THEN(LABEL_TAC "c11") THEN
  set_tac X0NQ_FIXED_TORSION_POW_FIN THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "c13") (LABEL_TAC "c14"))) THEN
  W(fun gl -> MAP_EVERY EXISTS_TAC (map (mg_x8_term gl)
     [Xf("x0nq_toric",ten); Xf("x0nq_fin",eight); Xv "c";
      Xf("x0nq_abq",ten)])) THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun l -> USE_THEN l ACCEPT_TAC)
    ["c1"; "c2"; "c3"; "c4"; "c5"; "c6"; "c7"; "c8"; "c9"; "c10"; "c11";
     "c12"; "c13"; "c14"]));;

the_interface := mg_x0inst_tfjoin_saved_interface;;
type_invention_error := mg_x0inst_tfjoin_saved_tie;;
