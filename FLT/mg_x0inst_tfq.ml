(* ========================================================================= *)
(* THE TORIC AND THE FINITE PART OF THE TORSION OF J_0(N q) AT A PRIME q NOT *)
(* DIVIDING N: THE ASSEMBLY FROM THE OPERATOR AT q.                          *)
(*                                                                           *)
(*  - HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN: a subgroup of                   *)
(*    a module over the Hecke algebra that the generators hecke_gen l, l     *)
(*    prime, map into itself is mapped into itself by the whole algebra.     *)
(*  - X0NQ_TORIC_HECKE_OF_ATQ: in a setting x0nq_join_setting, if            *)
(*    hecke_gen q maps toric n into itself, so does the Hecke algebra (the   *)
(*    generators at the primes other than q do: X0NQ_TORIC_HECKE_PRIME).     *)
(*  - X0NQ_TORIC_FIN_TORSION_OF_ATQ: the statement on the toric and the      *)
(*    finite part of the torsion of J_0(N q), with its fourteen clauses,     *)
(*    holds as soon as, in every setting, toric n = x0nq_toric .. n has the  *)
(*    three clauses on the operator at q: a Frobenius element acts on toric  *)
(*    n as the q-th power of hecke_gen q; hecke_gen q is an involution of    *)
(*    toric n; and it maps toric n into itself.                              *)
(*    (X0NQ_TORIC_FIN_TORSION_OF_HECKE with the clauses on the Hecke algebra *)
(*    and on abq from X0NQ_TORIC_HECKE_OF_ATQ and X0NQ_ABQ_HECKE_PRIME.)     *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0inst_tfq_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0inst_hecke.ml";;
type_invention_error := true;;

let mg_x0inst_tfq_saved_interface = !the_interface;;
prioritize_num();;

(* ========================================================================= *)
(* GENERAL LEMMAS.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A subgroup of a module over the Hecke algebra that every generator        *)
(* hecke_gen q, q prime, maps into itself is mapped into itself by the       *)
(* algebra.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN = prove
 (`!G (e:((num->num)->int)->B->B) s t x.
     module hecke_alg (G:B group,e) /\ s subgroup_of G /\
     (!q x. prime q /\ x IN s ==> e (hecke_gen q) x IN s) /\
     t IN ring_carrier hecke_alg /\ x IN s
     ==> e t x IN s`,
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{l:num | prime l}`]
             RING_HOMOMORPHISM_POLY_CONST))
  and m1 = ASSUME `module hecke_alg (G:B group,e:((num->num)->int)->B->B)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:B. a IN s ==> a IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg
        ==> t IN ring_carrier hecke_alg /\
            !z:B. z IN s ==> (e:((num->num)->int)->B->B) t z IN s`
   (fun th -> ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[hecke_alg] THEN MATCH_MP_TAC POLY_RING_INDUCT THEN
  REWRITE_TAC[GSYM hecke_alg; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[pc; RING_OF_INT; MATCH_MP MODULE_OF_INT_SMUL m1;
                 IN_SUBGROUP_ZPOW];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[hecke_alg; POLY_VAR; IN_ELIM_THM];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `z:B`]) THEN
      ASM_REWRITE_TAC[hecke_gen]];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; MATCH_MP MODULE_ADD_SMUL m1; IN_SUBGROUP_MUL];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL; MATCH_MP MODULE_MUL_SMUL m1]]);;

(* ========================================================================= *)
(* THE HECKE ALGEBRA ON THE TORIC PART, FROM THE OPERATOR AT q.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If hecke_gen q maps toric n into itself, the Hecke algebra does.          *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_HECKE_OF_ATQ = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A) abv sp sppic
    redbar iota w1 r1 w2 r2 mm adom t1 t2 qe wd xs.
        x0nq_join_setting k k0 hq N q v m red abv sp sppic redbar iota
          w1 r1 w2 r2 mm adom t1 t2 qe wd xs
        ==> (!n x. x IN x0nq_toric k k0 hq N q v red sp mm xs n
                   ==> hecke_module_bar k0 hq (N * q) (hecke_gen q) x IN
                       x0nq_toric k k0 hq N q v red sp mm xs n)
            ==> !n t x. t IN ring_carrier hecke_alg /\
                        x IN x0nq_toric k k0 hq N q v red sp mm xs n
                        ==> hecke_module_bar k0 hq (N * q) t x IN
                            x0nq_toric k k0 hq N q v red sp mm xs n`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  DISCH_THEN(LABEL_TAC "atq") THEN X0NQ_HECKE_FACTS_TAC THEN
  USE_THEN "set" (LABEL_TAC "sub" o MATCH_MP X0NQ_TORIC_FIN_SUBGROUPS) THEN
  USE_THEN "set" (LABEL_TAC "tp" o MATCH_MP X0NQ_TORIC_HECKE_PRIME) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC HECKE_ALG_SMUL_SUBGROUP_OF_FORALL_GEN THEN
  EXISTS_TAC `jzero (k0:B ring) hq (N * q)` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num` THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `l:num = q` THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "atq" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "tp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE ASSEMBLY.                                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The statement on the toric and the finite part of the torsion of          *)
(* J_0(N q), from the three clauses on the operator at q in every setting.   *)
(* ------------------------------------------------------------------------- *)

let X0NQ_TORIC_FIN_TORSION_OF_ATQ = prove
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
            (!n x. x IN x0nq_toric kk k h N q v red sp mm xs n
                   ==> hecke_module_bar k h (N * q) (hecke_gen q) x IN
                       x0nq_toric kk k h N q v red sp mm xs n))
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
    ANTS_TAC THENL [USE_THEN "set" ACCEPT_TAC; ALL_TAC] in
  REPEAT GEN_TAC THEN INTRO_TAC "ac alg nz pq nd vl hyp" THEN
  MATCH_MP_TAC X0NQ_TORIC_FIN_TORSION_OF_HECKE THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "set") THEN
  USE_THEN "set" (fun set -> USE_THEN "hyp" (fun hyp ->
    MP_TAC(MATCH_MP hyp set))) THEN
  INTRO_TAC "c5 c6 c8q" THEN REPEAT CONJ_TAC THENL
   [USE_THEN "c5" ACCEPT_TAC;
    USE_THEN "c6" ACCEPT_TAC;
    set_tac X0NQ_TORIC_HECKE_OF_ATQ THEN
    ANTS_TAC THENL [USE_THEN "c8q" ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    set_tac X0NQ_ABQ_HECKE_PRIME THEN DISCH_THEN ACCEPT_TAC]);;

the_interface := mg_x0inst_tfq_saved_interface;;
type_invention_error := mg_x0inst_tfq_saved_tie;;
