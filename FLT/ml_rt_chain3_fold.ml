(* ========================================================================= *)
(* Modularity lifting on rings of traces: THE HECKE SIDE IN THE FOLDED       *)
(* VOCABULARY. Lemmas that bring the clauses of a level and of a rung of a   *)
(* chain of Hecke rings, as the automorphic side proves them (written out on *)
(* the indices of the inserted primes qi j and of the primes with a line     *)
(* tl j), into the predicates ml_lift_type, ml_hecke_datum, ml_hecke_point,  *)
(* ml_hecke_pairing and ml_rung_link of FLT/ml_rt_defs.ml and                *)
(* FLT/ml_rt_types.ml; and rules that prove a clause in these                *)
(* predicates from a pool of theorems.                                       *)
(*                                                                           *)
(* The lemmas.                                                               *)
(*   MLC7_TYPE_INSERT   the type (Smin,{qi j | ki <= j < ni},{},zl,cp) of a  *)
(*                      level of the chain of inserted primes, with its      *)
(*                      clauses on the indices;                              *)
(*   MLC7_TYPE_LINE     the type (Smin,{qi j | j < ni},                      *)
(*                      {tl j | jx <= j < nl},zlp,cp) of a level of the      *)
(*                      chain of primes with a line, for scalars zlp given   *)
(*                      on the primes and zl given on the indices,           *)
(*                      zlp (tl j) = zl j;                                   *)
(*   MLC7_TYPE_TOP      the same for the type of the top level,              *)
(*                      (Smin,{qi j | j < ni},{tl j | j < nl},zlp,cp);       *)
(*   MLC7_ZL_BY_PRIME   scalars on the indices of distinct primes are        *)
(*                      scalars on the primes;                               *)
(*   MLC7_EIGEN_NONZERO a module with a nonzero eigenspace is not zero;      *)
(*   MLC7_RESIDUAL_UNRAMIFIED  the reduction of a representation that is     *)
(*                      unramified at q is unramified at q;                  *)
(*   MLC7_LE_CASES      a property of the indices up to n from the index n   *)
(*                      and the indices below it.                            *)
(* The rules (Section 2): mlc7_from proves a conjunction from a pool of      *)
(* theorems, each conjunct up to alpha, with four bridges: an inequality     *)
(* from the equation, "the module is not zero" from its eigenspace, a clause *)
(* under an equation of two numerals, and a clause under a hypothesis that   *)
(* is in the pool. The terms (Sections 3 and 4): the texts of the clauses of *)
(* the minimal level of a chain, and the clauses of the R = T theorems on    *)
(* rings of traces that the Hecke side supplies.                             *)
(*                                                                           *)
(* No constant is defined. The file pins the numeral priorities after its    *)
(* needs line and restores the interface of the parser and the flag          *)
(* type_invention_error at its end.                                          *)
(* ========================================================================= *)

let ml_rt_chain3_fold_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* ml_hecke_pairing; in its closure ml_lift_type, ml_hecke_datum,            *)
(* ml_hecke_point, ml_rung_link (FLT/ml_rt_defs.ml),                         *)
(* ml_galois_rep_line_at (FLT/ml_rt_type2.ml),                               *)
(* GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE, galois_rep_unramified_at            *)
(* (FLT/galrep.ml).                                                          *)
needs "FLT/ml_rt_types.ml";;
type_invention_error := true;;

let ml_rt_chain3_fold_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* Section 1. The lemmas.                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The type of a lift at a level of the chain of inserted primes: the primes *)
(* qi j, ki <= j < ni, are free, no prime has a line. Its clauses written on *)
(* the indices.                                                              *)
(* ------------------------------------------------------------------------- *)

let MLC7_TYPE_INSERT = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin (qi:num->num) ni ki
    (zl:num->K) cp (a:B ring) pa rho.
        ml_lift_type qb (k,r) p
          (Smin,{qi j | j | ki <= j /\ j < ni},{},zl,cp) (a,pa) rho <=>
        galois_rep_adic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho /\
        (!f. f IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho f) = r f) /\
        (!q. prime q /\ ~(q IN Smin) /\
             (!j. ki <= j /\ j < ni ==> ~(q = qi j))
             ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
                   (general_linear_group a) rho q) /\
        galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
          (ring_kernel (a,k) pa) rho p /\
        (!q. q IN Smin /\ ~(q = p)
             ==> galois_rep_unipotent_on_inertia_at
                   (subfield_generated qb {},qb) I a rho q) /\
        (cp = 0 ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 1 ==> galois_rep_strict_ordinary_at
                      (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
        (cp = 2 ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                      a rho p)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_lift_type; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> (a ==> ~b)`]);;

(* ------------------------------------------------------------------------- *)
(* The type of a lift at a level of the chain of primes with a line: all     *)
(* primes qi j are free, the primes tl j, jx <= j < nl, have a line. The     *)
(* scalars zlp of the type are given on the primes; when zl gives them on    *)
(* the indices, zlp (tl j) = zl j, the clauses are those on the indices.     *)
(* ------------------------------------------------------------------------- *)

let MLC7_TYPE_LINE = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin (qi:num->num) ni
    (tl:num->num) nl (zl:num->K) zlp.
        (!j. j < nl ==> zlp (tl j) = zl j)
        ==> !jx cp (a:B ring) pa rho.
              (ml_lift_type qb (k,r) p
                 (Smin,{qi j | j | j < ni},
                  {tl j | j | jx <= j /\ j < nl},zlp,cp) (a,pa) rho <=>
               galois_rep_adic (subfield_generated qb {},qb) I a
                 (ring_kernel (a,k) pa) rho /\
               (!f. f IN group_carrier
                          (galois_group (subfield_generated qb {},qb) I)
                    ==> ring_matrix_map pa (rho f) = r f) /\
               (!q. prime q /\ ~(q IN Smin) /\
                    (!j. j < ni ==> ~(q = qi j)) /\
                    (!j. jx <= j /\ j < nl ==> ~(q = tl j))
                    ==> galois_rep_unramified_at
                          (subfield_generated qb {},qb) I
                          (general_linear_group a) rho q) /\
               galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
                 (ring_kernel (a,k) pa) rho p /\
               (!q. q IN Smin /\ ~(q = p)
                    ==> galois_rep_unipotent_on_inertia_at
                          (subfield_generated qb {},qb) I a rho q) /\
               (!j. jx <= j /\ j < nl
                    ==> ?z. z IN ring_carrier a /\ pa z = zl j /\
                            ml_galois_rep_line_at
                              (subfield_generated qb {},qb) I a rho
                              (tl j) z) /\
               (cp = 0
                ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
               (cp = 1
                ==> galois_rep_strict_ordinary_at
                      (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
               (cp = 2
                ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                      a rho p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "zz") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_lift_type; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT
   `(c3 <=> c3') /\ (c6 <=> c6')
    ==> (c1 /\ c2 /\ c3 /\ c4 /\ c5 /\ c6 /\ c7 <=>
         c1 /\ c2 /\ c3' /\ c4 /\ c5 /\ c6' /\ c7)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> (a ==> ~b)`];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "ln") THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    USE_THEN "zz" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ln" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "zz" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ln" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The type of a lift at the top level: all primes qi j are free, all primes *)
(* tl j have a line; the clauses on the indices in the form "0 <= j /\       *)
(* j < nl" of the statements on the chains.                                  *)
(* ------------------------------------------------------------------------- *)

let MLC7_TYPE_TOP = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) p Smin (qi:num->num) ni
    (tl:num->num) nl (zl:num->K) zlp.
        (!j. j < nl ==> zlp (tl j) = zl j)
        ==> !cp (a:B ring) pa rho.
              (ml_lift_type qb (k,r) p
                 (Smin,{qi j | j | j < ni},{tl j | j | j < nl},zlp,cp)
                 (a,pa) rho <=>
               galois_rep_adic (subfield_generated qb {},qb) I a
                 (ring_kernel (a,k) pa) rho /\
               (!f. f IN group_carrier
                          (galois_group (subfield_generated qb {},qb) I)
                    ==> ring_matrix_map pa (rho f) = r f) /\
               (!q. prime q /\ ~(q IN Smin) /\
                    (!j. j < ni ==> ~(q = qi j)) /\
                    (!j. 0 <= j /\ j < nl ==> ~(q = tl j))
                    ==> galois_rep_unramified_at
                          (subfield_generated qb {},qb) I
                          (general_linear_group a) rho q) /\
               galois_rep_det_cyclotomic (subfield_generated qb {},qb) I a
                 (ring_kernel (a,k) pa) rho p /\
               (!q. q IN Smin /\ ~(q = p)
                    ==> galois_rep_unipotent_on_inertia_at
                          (subfield_generated qb {},qb) I a rho q) /\
               (!j. 0 <= j /\ j < nl
                    ==> ?z. z IN ring_carrier a /\ pa z = zl j /\
                            ml_galois_rep_line_at
                              (subfield_generated qb {},qb) I a rho
                              (tl j) z) /\
               (cp = 0
                ==> galois_rep_flat_at (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
               (cp = 1
                ==> galois_rep_strict_ordinary_at
                      (subfield_generated qb {},qb) I a
                      (ring_kernel (a,k) pa) rho p) /\
               (cp = 2
                ==> galois_rep_ordinary_at (subfield_generated qb {},qb) I
                      a rho p))`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "zz") THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ml_lift_type; IN_ELIM_THM; LE_0] THEN
  MATCH_MP_TAC(TAUT
   `(c3 <=> c3') /\ (c6 <=> c6')
    ==> (c1 /\ c2 /\ c3 /\ c4 /\ c5 /\ c6 /\ c7 <=>
         c1 /\ c2 /\ c3' /\ c4 /\ c5 /\ c6' /\ c7)`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> (a ==> ~b)`];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "ln") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "zz" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ln" MATCH_MP_TAC THEN EXISTS_TAC `j:num` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:num` THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "zz" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "ln" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Scalars given on the indices of distinct primes are given on the primes.  *)
(* ------------------------------------------------------------------------- *)

let MLC7_ZL_BY_PRIME = prove
 (`!(zl:num->K) (tl:num->num) nl.
        (!i j. i < j /\ j < nl ==> ~(tl i = tl j))
        ==> ?zlp. !j. j < nl ==> zlp (tl j) = zl j`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\t:num. (zl:num->K) (@i. i < nl /\ (tl:num->num) i = t)` THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `i:num` THEN BETA_TAC THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MP_TAC(SPECL [`i:num`; `j:num`] LT_CASES) THEN
    STRIP_TAC THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A module in which the part killed by the kernel of a point is not zero is *)
(* not zero.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MLC7_EIGEN_NONZERO = prove
 (`!(l:L ring) (Th:T ring) (piT:T->L) (Mo:X group) (eT:T->X->X).
        module Th (Mo,eT) /\
        ~({x | x IN group_carrier Mo /\
               !a. a IN ring_kernel(Th,l) piT ==> eT a x = group_id Mo} =
          {group_id Mo})
        ==> ~(group_carrier Mo = {group_id Mo})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:X` THEN
  ASM_REWRITE_TAC[IN_SING] THEN EQ_TAC THENL
   [DISCH_THEN(ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  X_GEN_TAC `a:T` THEN REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The reduction of a representation that is unramified at q is unramified   *)
(* at q: r agrees on the Galois group with the image of rho under the        *)
(* homomorphism pa.                                                          *)
(* ------------------------------------------------------------------------- *)

let MLC7_RESIDUAL_UNRAMIFIED = prove
 (`!(qb:A ring) (k:K ring) (r:(A->A)->K^2^2) (a:B ring) (pa:B->K)
    (rho:(A->A)->B^2^2) q.
        ring_homomorphism (a,k) pa /\
        (!f. f IN group_carrier
                   (galois_group (subfield_generated qb {},qb) I)
             ==> ring_matrix_map pa (rho f) = r f) /\
        galois_rep_unramified_at (subfield_generated qb {},qb) I
          (general_linear_group a) rho q
        ==> galois_rep_unramified_at (subfield_generated qb {},qb) I
              (general_linear_group k) r q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (qb:A ring) {}`; `qb:A ring`; `I:A->A`; `a:B ring`;
    `k:K ring`; `pa:B->K`; `rho:(A->A)->B^2^2`; `q:num`]
   GALOIS_REP_UNRAMIFIED_AT_BASE_CHANGE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[galois_rep_unramified_at] THEN
  DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `sg:A->A`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `sg:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(sg:A->A) IN
    group_carrier
     (inertia_group (subfield_generated (qb:A ring) {},qb) I
        (subring_generated qb v) m)` THEN
  REWRITE_TAC[inertia_group] THEN
  MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* A property of the indices up to n from the index n and the indices below. *)
(* ------------------------------------------------------------------------- *)

let MLC7_LE_CASES = prove
 (`!(P:num->bool) n. P n /\ (!i. i < n ==> P i) ==> !i. i <= n ==> P i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[LE_LT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* Section 2. The rules: a clause in the folded vocabulary is brought to a   *)
(* normal form in which its conjuncts are clauses of the levels and of the   *)
(* rungs as the automorphic side states them, and these are found, up to     *)
(* alpha, in a pool of theorems.                                             *)
(* ========================================================================= *)

let mlc7_beta = REDEPTH_CONV BETA_CONV;;

let mlc7_beta_rule (th:thm) = CONV_RULE mlc7_beta th;;

(* The theorem of a pool with a given conclusion, up to alpha. *)

let mlc7_find (pool:thm list) (tm:term) =
  find (fun th -> aconv (concl th) tm) pool;;

(* "a <= b" from the theorem "a = b" of the pool. *)

let mlc7_bridge_le (pool:thm list) (tm:term) =
  let a,b = dest_binary "<=" tm in
  MATCH_MP EQ_IMP_LE (mlc7_find pool (mk_eq(a,b)));;

(* "the module Mo is not zero" from the theorems "Mo is a module over Th"    *)
(* and "the part of Mo killed by the kernel of a point of Th is not zero" of *)
(* the pool (MLC7_EIGEN_NONZERO at their letters, in beta normal form).      *)

let mlc7_is_kernel (t:term) =
  match t with
    Comb(Comb(Const("ring_kernel",_),_),_) -> true
  | _ -> false;;

let mlc7_bridge_nonzero (pool:thm list) (tm:term) =
  let eqn = dest_neg tm in
  let mo = rand(lhand eqn) and sing = rand eqn in
  let is_mod th =
    match concl th with
      Comb(Comb(Const("module",_),_),pr) ->
        (try aconv (fst(dest_pair pr)) mo with Failure _ -> false)
    | _ -> false in
  let mth = find is_mod pool in
  let thr = rand(rator(concl mth))
  and et = snd(dest_pair(rand(concl mth))) in
  let is_eig th =
    try let l,r = dest_eq(dest_neg(concl th)) in
        aconv r sing && can (find_term mlc7_is_kernel) l
    with Failure _ -> false in
  let eth = find is_eig pool in
  let kt = find_term mlc7_is_kernel (concl eth) in
  let lr = snd(dest_pair(rand(rator kt))) and pit = rand kt in
  MP (mlc7_beta_rule (ISPECL [lr; thr; pit; mo; et] MLC7_EIGEN_NONZERO))
     (CONJ mth eth);;

(* A clause "m = n ==> c" with numerals m, n: the clause c when they are the *)
(* same numeral, void when they differ.                                      *)

let mlc7_bridge_num (from:term->thm) (tm:term) =
  let a,c = dest_imp tm in
  let m,n = dest_eq a in
  if not(is_numeral m && is_numeral n) then failwith "mlc7_bridge_num" else
  if m = n then DISCH a (from c)
  else EQT_ELIM(REWRITE_CONV[ARITH_EQ] tm);;

(* A clause "!vs. c ==> b" that is not in the pool: b from the pool with the *)
(* conjuncts of c and with the theorems "!vs'. c ==> b'" of the pool at vs.  *)

let mlc7_bridge_hyp (from:thm list->term->thm) (pool:thm list) (tm:term) =
  let vs,b = strip_forall tm in
  let c,body = dest_imp b in
  let hth = ASSUME c in
  let inst th =
    let th1 = SPECL vs th in
    if aconv (lhand(concl th1)) c then CONJUNCTS(MP th1 hth)
    else failwith "mlc7_bridge_hyp" in
  let pool' = flat(mapfilter inst pool) @ CONJUNCTS hth @ pool in
  GENL vs (DISCH c (from pool' body));;

(* THE RULE: a term from a pool of theorems, up to alpha; a conjunction by   *)
(* its parts; otherwise by the bridges.                                      *)

let rec mlc7_from (pool:thm list) (tm:term) : thm =
  try mlc7_find pool tm with Failure _ ->
  if is_conj tm then
    let a,b = dest_conj tm in
    CONJ (mlc7_from pool a) (mlc7_from pool b)
  else
    try mlc7_bridge_le pool tm with Failure _ ->
    try mlc7_bridge_nonzero pool tm with Failure _ ->
    try mlc7_bridge_num (mlc7_from pool) tm with Failure _ ->
    try mlc7_bridge_hyp mlc7_from pool tm with Failure _ ->
      (print_string "mlc7_from: not in the pool: ";
       print_term tm; print_newline();
       failwith "mlc7_from");;

(* A theorem without hypotheses (the test of the derivations of the files    *)
(* that use these rules).                                                    *)

let mlc7_no_hyps (th:thm) = hyp th = [];;

(* A term whose normal form under the conversion cv is proved by pf. *)

let mlc7_via (cv:conv) (pf:term->thm) (tm:term) : thm =
  let e = cv tm in
  EQ_MP (SYM e) (pf (rand(concl e)));;

(* The normal form of a clause in the folded vocabulary: the predicates of   *)
(* the Hecke side unfolded, the types by the theorems tys (instances of      *)
(* MLC7_TYPE_INSERT, MLC7_TYPE_LINE, MLC7_TYPE_TOP), then the normal form nf *)
(* of the chains at hand.                                                    *)

let mlc7_nf (tys:thm list) (nf:conv) : conv =
  PURE_REWRITE_CONV
   [ml_hecke_datum; ml_hecke_point; ml_hecke_pairing; ml_rung_link] THENC
  PURE_REWRITE_CONV tys THENC nf;;

(* A clause "!x. c x ==> b x": b x from the pool that pf gives for the index *)
(* x and the theorem c x |- c x.                                             *)

let mlc7_all (pf:term->thm->thm list) (tm:term) : thm =
  let x,b = dest_forall tm in
  let c,body = dest_imp b in
  GEN x (DISCH c (mlc7_from (pf x (ASSUME c)) body));;

(* A clause "!x. x <= n ==> b x" from the pool pn of the index n and the     *)
(* pools pf x h of the indices x < n (h = x < n |- x < n): MLC7_LE_CASES.    *)

let mlc7_all_le (pn:thm list) (pf:term->thm->thm list) (tm:term) : thm =
  let x,b = dest_forall tm in
  let c,body = dest_imp b in
  let n = rand c in
  let lt = mk_binary "<" (x,n) in
  let th_n = mlc7_from pn (vsubst [n,x] body)
  and th_lt = GEN x (DISCH lt (mlc7_from (pf x (ASSUME lt)) body)) in
  let lem = BETA_RULE(ISPECL [mk_abs(x,body); n] MLC7_LE_CASES) in
  let th = MP lem (CONJ th_n th_lt) in
  if aconv (concl th) tm then th else failwith "mlc7_all_le";;

(* ========================================================================= *)
(* Section 3. The texts of the clauses of the minimal level of a chain, in   *)
(* the letters Th, hT, pT (the Hecke ring with its structure and residue     *)
(* maps), rhoT (its representation), Fr (the Frobenius elements whose traces *)
(* generate it), Mo, eT (its module): the ring is a complete noetherian      *)
(* local l-algebra with residue field k, finite free over l; the module is   *)
(* not zero and finite free over l; rhoT is adic, unramified outside Smin    *)
(* (and the inserted primes of index at least ni: none), reduces to r, has   *)
(* cyclotomic determinant, satisfies the condition at p and is unipotent on  *)
(* inertia at the primes of Smin other than p; the traces at Fr generate the *)
(* ring. flat = true: the condition at p is "flat"; otherwise "strictly      *)
(* ordinary". The rings have the type T, the modules the type X.             *)
(* ========================================================================= *)

let mlc7_min_clauses (flat:bool) : term list =
  let atp =
    if flat then
     `galois_rep_flat_at (subfield_generated (qb:A ring) {},qb) I
        (Th:T ring) (ring_kernel (Th,(k:K ring)) (pT:T->K))
        (rhoT:(A->A)->T^2^2) p`
    else
     `galois_rep_strict_ordinary_at (subfield_generated (qb:A ring) {},qb) I
        (Th:T ring) (ring_kernel (Th,(k:K ring)) (pT:T->K))
        (rhoT:(A->A)->T^2^2) p` in
  [`residue_map ((Th:T ring),(k:K ring)) (pT:T->K)`;
   `ring_homomorphism ((l:L ring),(Th:T ring)) (hT:L->T)`;
   `!c. c IN ring_carrier (l:L ring)
        ==> (pT:T->K) ((hT:L->T) c) = (pl:L->K) c`;
   `noetherian_ring (Th:T ring)`;
   `adically_complete (Th:T ring) (ring_kernel (Th,(k:K ring)) (pT:T->K))`;
   `?s. FINITE s /\
        module_basis (l:L ring)
          (ring_additive_group (Th:T ring),
           (\c t. ring_mul Th ((hT:L->T) c) t)) s`;
   `module (Th:T ring) ((Mo:X group),(eT:T->X->X))`;
   `~(group_carrier (Mo:X group) = {group_id Mo})`;
   `?s. FINITE s /\
        module_basis (l:L ring)
          ((Mo:X group),(\c x. (eT:T->X->X) ((hT:L->T) c) x)) s`;
   `galois_rep_adic (subfield_generated (qb:A ring) {},qb) I (Th:T ring)
      (ring_kernel (Th,(k:K ring)) (pT:T->K)) (rhoT:(A->A)->T^2^2)`;
   `!q. prime q /\ ~(q IN (Smin:num->bool)) /\
        (!j. ni <= j /\ j < ni ==> ~(q = (qi:num->num) j))
        ==> galois_rep_unramified_at (subfield_generated (qb:A ring) {},qb)
              I (general_linear_group (Th:T ring))
              (rhoT:(A->A)->T^2^2) q`;
   `!f. f IN group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I)
        ==> ring_matrix_map (pT:T->K) ((rhoT:(A->A)->T^2^2) f) =
            (r:(A->A)->K^2^2) f`;
   `galois_rep_det_cyclotomic (subfield_generated (qb:A ring) {},qb) I
      (Th:T ring) (ring_kernel (Th,(k:K ring)) (pT:T->K))
      (rhoT:(A->A)->T^2^2) p`;
   atp;
   `!q. q IN (Smin:num->bool) /\ ~(q = p)
        ==> galois_rep_unipotent_on_inertia_at
              (subfield_generated (qb:A ring) {},qb) I (Th:T ring)
              (rhoT:(A->A)->T^2^2) q`;
   `(Fr:(A->A)->bool) SUBSET
    group_carrier (galois_group (subfield_generated (qb:A ring) {},qb) I)`;
   `ring_carrier
     (subring_generated (Th:T ring)
       (IMAGE (hT:L->T) (ring_carrier (l:L ring)) UNION
        {ring_add Th (((rhoT:(A->A)->T^2^2) gg)$1$1) ((rhoT gg)$2$2) |
         gg | gg IN (Fr:(A->A)->bool)})) =
    ring_carrier Th`];;

(* ========================================================================= *)
(* Section 4. The clauses of the R = T theorems on rings of traces that the  *)
(* Hecke side supplies, as terms in the letters of these theorems: the       *)
(* chain of inserted primes on ThI, hTI, pTI, rT, FrI, MoI, eTI, BI, piTI    *)
(* (rings of type T, modules of type X), the chain of primes with a line on  *)
(* ThL, .. (rings of type Z), the junction sJ, and for the rung at p the     *)
(* ordinary level on Tho, .. (ring of type U, module of type W). The texts   *)
(* are those of the statements of these theorems.                            *)
(* ========================================================================= *)

let mlc7_tyty = `:(num->bool)#(num->bool)#(num->bool)#(num->K)#num`;;

(* the type of a lift: (Smin,ins,lin,zl,cp) *)
let mlc7_ty (ins:term) (lin:term) (cp:term) : term =
  vsubst [ins,`ins:num->bool`; lin,`lin:num->bool`; cp,`cp:num`]
   `((Smin:num->bool),(ins:num->bool),(lin:num->bool),(zl:num->K),(cp:num))`;;

(* a Frobenius element at the place M q, in the form of the present tops *)
let mlc7_frob_M (q:term) : term =
  vsubst [q,`q:num`]
   `f IN group_carrier
           (decomposition_group(subfield_generated (qb:A ring) {},qb) I
              ((M:num->A->bool) q INTER
               ring_carrier(ring_of_integers qb))) /\
    (!x. x IN ring_carrier(ring_of_integers qb)
         ==> ring_sub qb (f x) (ring_pow qb x q) IN M q)`;;

let mlc7_tyI (ix:term) : term =
  vsubst [ix,`ix:num`]
   `((Smin:num->bool),{(qi:num->num) j | j | ix <= j /\ j < ni},
     ({}:num->bool),(zl:num->K),(cp:num))`;;

let mlc7_tyL (ix:term) : term =
  vsubst [ix,`ix:num`]
   `((Smin:num->bool),{(qi:num->num) j | j | j < ni},
     {(tl:num->num) j | j | ix <= j /\ j < nl},(zl:num->K),(cp:num))`;;

(* the clause on the determinant of r at the primes with a line *)
let mlc7_primesL_det =
   mk_forall(`j:num`,mk_imp(`j < nl`,mk_forall(`f:A->A`,
     mk_imp(mlc7_frob_M `(tl:num->num) j`,
      `~(ring_matrix_det (k:K ring) ((r:(A->A)->K^2^2) f) =
         ring_mul k ((zl:num->K) ((tl:num->num) j)) (zl (tl j)))`))));;

(* the levels of the insert chain *)
let mlc7_chainI_datum =
  mk_forall(`ki:num`,mk_imp(`ki <= ni`,
   vsubst [mlc7_tyI `ki:num`,mk_var("ty",mlc7_tyty)]
    `ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (ty:(num->bool)#(num->bool)#(num->bool)#(num->K)#num)
        ((l:L ring),(pl:L->K))
        ((ThI:num->T ring) ki,(hTI:num->L->T) ki,(pTI:num->T->K) ki)
        ((rT:num->(A->A)->T^2^2) ki) ((FrI:num->(A->A)->bool) ki)
        ((MoI:num->X group) ki,(eTI:num->T->X->X) ki)`));;

(* the rung ki of the insert chain: upper level ki, lower level SUC ki *)
let mlc7_chainI_rung =
  mk_forall(`ki:num`,mk_imp(`ki < ni`,list_mk_conj
   [`ml_hecke_point (k:K ring) ((l:L ring),(pl:L->K))
        ((ThI:num->T ring) ki,(hTI:num->L->T) ki,(pTI:num->T->K) ki)
        ((MoI:num->X group) ki,(eTI:num->T->X->X) ki)
        ((BI:num->X->X->L) ki) ((piTI:num->T->L) ki)`;
    `ml_hecke_pairing (k:K ring) ((l:L ring),(pl:L->K))
        ((ThI:num->T ring) (SUC ki),(hTI:num->L->T) (SUC ki),
         (pTI:num->T->K) (SUC ki))
        ((MoI:num->X group) (SUC ki),(eTI:num->T->X->X) (SUC ki))
        ((BI:num->X->X->L) (SUC ki)) ((piTI:num->T->L) (SUC ki))`;
    mk_forall(`f:A->A`,mk_imp(mlc7_frob_M `(qi:num->num) ki`,
     `ml_rung_link (l:L ring)
        ((ThI:num->T ring) (SUC ki),(hTI:num->L->T) (SUC ki),
         (piTI:num->T->L) (SUC ki))
        ((MoI:num->X group) (SUC ki),(eTI:num->T->X->X) (SUC ki))
        ((BI:num->X->X->L) (SUC ki))
        (ThI ki,hTI ki,piTI ki) (MoI ki,eTI ki) (BI ki)
        ((imI:num->X->X) ki) ((jmI:num->X->X) ki) ((dlI:num->T) ki)
        (ring_mul l (ring_sub l (ring_of_num l ((qi:num->num) ki))
                                (ring_1 l))
           (ring_sub l
              (ring_pow l
                 (ring_matrix_trace l
                    (ring_matrix_map (piTI (SUC ki))
                       ((rT:num->(A->A)->T^2^2) (SUC ki) f))) 2)
              (ring_pow l (ring_add l (ring_of_num l (qi ki)) (ring_1 l))
                 2)))`));
    `!gg. gg IN group_carrier
                 (galois_group (subfield_generated (qb:A ring) {},qb) I)
          ==> ring_matrix_trace (l:L ring)
                (ring_matrix_map ((piTI:num->T->L) ki)
                   ((rT:num->(A->A)->T^2^2) ki gg)) =
              ring_matrix_trace l
                (ring_matrix_map (piTI (SUC ki)) (rT (SUC ki) gg))`]));;

(* the junction, letter for letter as in the present tops *)
let mlc7_junction =
 `ring_isomorphism ((ThI:num->T ring) 0,(ThL:num->Z ring) nl) (sJ:T->Z) /\
  (!c. c IN ring_carrier (l:L ring)
       ==> (hTL:num->L->Z) nl c = sJ ((hTI:num->L->T) 0 c)) /\
  (!a. a IN ring_carrier ((ThI:num->T ring) 0)
       ==> (pTL:num->Z->K) nl ((sJ:T->Z) a) = (pTI:num->T->K) 0 a) /\
  (!f. f IN group_carrier
            (galois_group (subfield_generated (qb:A ring) {},qb) I)
       ==> (rL:num->(A->A)->Z^2^2) nl f =
           ring_matrix_map (sJ:T->Z) ((rT:num->(A->A)->T^2^2) 0 f)) /\
  (MoL:num->X group) nl = (MoI:num->X group) 0 /\
  (!a x. a IN ring_carrier ((ThI:num->T ring) 0) /\
         x IN group_carrier ((MoI:num->X group) 0)
         ==> (eTL:num->Z->X->X) nl ((sJ:T->Z) a) x =
             (eTI:num->T->X->X) 0 a x)`;;

(* the levels below nl of the line chain *)
let mlc7_chainL_datum =
  mk_forall(`jx:num`,mk_imp(`jx < nl`,
   vsubst [mlc7_tyL `jx:num`,mk_var("ty",mlc7_tyty)]
    `ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (ty:(num->bool)#(num->bool)#(num->bool)#(num->K)#num)
        ((l:L ring),(pl:L->K))
        ((ThL:num->Z ring) jx,(hTL:num->L->Z) jx,(pTL:num->Z->K) jx)
        ((rL:num->(A->A)->Z^2^2) jx) ((FrL:num->(A->A)->bool) jx)
        ((MoL:num->X group) jx,(eTL:num->Z->X->X) jx)`));;

(* the rung jx of the line chain: upper level jx, lower level SUC jx *)
let mlc7_chainL_rung =
  mk_forall(`jx:num`,mk_imp(`jx < nl`,list_mk_conj
   [`ml_hecke_point (k:K ring) ((l:L ring),(pl:L->K))
        ((ThL:num->Z ring) jx,(hTL:num->L->Z) jx,(pTL:num->Z->K) jx)
        ((MoL:num->X group) jx,(eTL:num->Z->X->X) jx)
        ((BL:num->X->X->L) jx) ((piTL:num->Z->L) jx)`;
    `ml_hecke_pairing (k:K ring) ((l:L ring),(pl:L->K))
        ((ThL:num->Z ring) (SUC jx),(hTL:num->L->Z) (SUC jx),
         (pTL:num->Z->K) (SUC jx))
        ((MoL:num->X group) (SUC jx),(eTL:num->Z->X->X) (SUC jx))
        ((BL:num->X->X->L) (SUC jx)) ((piTL:num->Z->L) (SUC jx))`;
    `(alL:num->L) jx IN ring_carrier (l:L ring) /\
     (pl:L->K) (alL jx) = (zl:num->K) ((tl:num->num) jx)`;
    mk_forall(`f:A->A`,mk_imp(mlc7_frob_M `(tl:num->num) jx`,
     `ring_add (l:L ring)
        (ring_sub l (ring_pow l ((alL:num->L) jx) 2)
           (ring_mul l
              (ring_matrix_trace l
                 (ring_matrix_map ((piTL:num->Z->L) (SUC jx))
                    ((rL:num->(A->A)->Z^2^2) (SUC jx) f)))
              (alL jx)))
        (ring_of_num l ((tl:num->num) jx)) = ring_0 l`));
    `ml_rung_link (l:L ring)
        ((ThL:num->Z ring) (SUC jx),(hTL:num->L->Z) (SUC jx),
         (piTL:num->Z->L) (SUC jx))
        ((MoL:num->X group) (SUC jx),(eTL:num->Z->X->X) (SUC jx))
        ((BL:num->X->X->L) (SUC jx))
        (ThL jx,hTL jx,piTL jx) (MoL jx,eTL jx) (BL jx)
        ((ioL:num->X->X) jx) ((joL:num->X->X) jx) ((dlL:num->Z) jx)
        (ring_sub l (ring_pow l ((alL:num->L) jx) 2) (ring_1 l))`;
    `!gg. gg IN group_carrier
                 (galois_group (subfield_generated (qb:A ring) {},qb) I)
          ==> ring_matrix_trace (l:L ring)
                (ring_matrix_map ((piTL:num->Z->L) jx)
                   ((rL:num->(A->A)->Z^2^2) jx gg)) =
              ring_matrix_trace l
                (ring_matrix_map (piTL (SUC jx)) (rL (SUC jx) gg))`]));;

let mlc7_local_p (mp:term) (pit:term) (rho:term) : term =
  vsubst [mp,`Mp:A->bool`; pit,mk_var("piTx",type_of pit);
          rho,mk_var("rhoTx",type_of rho)]
  (inst [hd(snd(dest_type(type_of pit))),`:T`]
   `ring_matrix (l:L ring) (P0:L^2^2) /\
    ring_unit l (ring_matrix_det l P0) /\
    (!s. s IN group_carrier
                (decomposition_group (subfield_generated (qb:A ring) {},qb) I
                   (Mp INTER ring_carrier (ring_of_integers qb)))
         ==> ring_matrix_vector_mul l
               (ring_matrix_map (piTx:T->L) ((rhoTx:(A->A)->T^2^2) s))
               (lambda i. P0$i$1) IN
             ring_vector_line l (lambda i. P0$i$1)) /\
    (!s x. s IN group_carrier
                  (inertia_group (subfield_generated qb {},qb) I
                     (ring_of_integers qb)
                     (Mp INTER ring_carrier (ring_of_integers qb))) /\
           ring_vector l x
           ==> ((lambda i. ring_sub l
                   (ring_matrix_vector_mul l
                      (ring_matrix_map piTx (rhoTx s)) x$i)
                   (x$i)):L^2) IN
               ring_vector_line l (lambda i. P0$i$1)) /\
    sg IN group_carrier
            (decomposition_group (subfield_generated qb {},qb) I
               (Mp INTER ring_carrier (ring_of_integers qb))) /\
    alpha IN ring_carrier l /\
    (!x. ring_vector l x
         ==> ((lambda i. ring_sub l
                 (ring_matrix_vector_mul l
                    (ring_matrix_map piTx (rhoTx sg)) x$i)
                 (ring_mul l alpha (x$i))):L^2) IN
             ring_vector_line l (lambda i. P0$i$1))`);;

let mlc7_ins_top = `{(qi:num->num) j | j | j < ni}`;;
let mlc7_lin_top = `{(tl:num->num) j | j | j < nl}`;;

(* the rung at p: the pairing at the top of the line chain, the ordinary    *)
(* level with its point, the link, the traces, the frame at the place M p   *)
let mlc7_ord_clauses =
  let ordty = mlc7_ty mlc7_ins_top mlc7_lin_top `2` in
  [`ml_hecke_pairing (k:K ring) ((l:L ring),(pl:L->K))
       ((ThL:num->Z ring) 0,(hTL:num->L->Z) 0,(pTL:num->Z->K) 0)
       ((MoL:num->X group) 0,(eTL:num->Z->X->X) 0)
       ((BL:num->X->X->L) 0) ((piTL:num->Z->L) 0)`;
   vsubst [ordty,mk_var("ty",mlc7_tyty)]
    `ml_hecke_datum (qb:A ring) ((k:K ring),(r:(A->A)->K^2^2)) p
        (ty:(num->bool)#(num->bool)#(num->bool)#(num->K)#num)
        ((l:L ring),(pl:L->K))
        ((Tho:U ring),(hTo:L->U),(pTo:U->K)) (rTo:(A->A)->U^2^2) Fro
        ((Moo:W group),(eTo:U->W->W)) /\
     ml_hecke_point k (l,pl) (Tho,hTo,pTo) (Moo,eTo) (Bo:W->W->L) piTo`;
   `ml_rung_link (l:L ring)
       ((ThL:num->Z ring) 0,(hTL:num->L->Z) 0,(piTL:num->Z->L) 0)
       ((MoL:num->X group) 0,(eTL:num->Z->X->X) 0) ((BL:num->X->X->L) 0)
       ((Tho:U ring),(hTo:L->U),(piTo:U->L))
       ((Moo:W group),(eTo:U->W->W)) (Bo:W->W->L) im jm dl
       (ring_sub l (ring_pow l (alpha:L) 2) (ring_1 l))`;
   `!gg. gg IN group_carrier
                (galois_group (subfield_generated (qb:A ring) {},qb) I)
         ==> ring_matrix_trace (l:L ring)
               (ring_matrix_map (piTo:U->L) ((rTo:(A->A)->U^2^2) gg)) =
             ring_matrix_trace l
               (ring_matrix_map ((piTL:num->Z->L) 0)
                  ((rL:num->(A->A)->Z^2^2) 0 gg))`;
   mlc7_local_p `(M:num->A->bool) p` `piTo:U->L` `rTo:(A->A)->U^2^2`];;

(* The clauses of the two chains at the condition cp at p (0 or 1): the      *)
(* levels and the rungs of the chain of inserted primes, the clause on the   *)
(* determinant of r at the primes with a line, the junction, the levels and  *)
(* the rungs of the chain of primes with a line.                             *)

let mlc7_tops_clauses (cp:term) : term list =
  map (vsubst [cp,`cp:num`])
   [mlc7_chainI_datum; mlc7_chainI_rung; mlc7_primesL_det; mlc7_junction;
    mlc7_chainL_datum; mlc7_chainL_rung];;

(* Clauses at the types of given variables: every variable of the clauses    *)
(* that has the name of a variable of the list gets its type.                *)

let mlc7_at_types (vs:term list) (cls:term list) : term list =
  let fv = frees(list_mk_conj cls) in
  let named v = filter (fun x -> fst(dest_var x) = fst(dest_var v)) fv in
  let tyin = itlist (fun v acc ->
    match named v with
      [] -> acc
    | x :: _ -> type_match (type_of x) (type_of v) acc) vs [] in
  map (inst tyin) cls;;

(* The hypothesis on the image of the residual representation: p^2 does not  *)
(* divide its order.                                                         *)

let mlc7_h_tm =
 `~(p EXP 2 divides
    CARD(IMAGE (matrix_action (k:K ring) (r:(A->A)->K^2^2))
           (group_carrier
              (galois_group (subfield_generated (qb:A ring) {},qb) I))))`;;

(* A conjunction with one more conjunct at its end (on the right spine). *)

let rec mlc7_snoc_conj (t:term) (h:term) : term =
  if is_conj t then
    let a,b = dest_conj t in mk_conj(a,mlc7_snoc_conj b h)
  else mk_conj(t,h);;

the_interface := ml_rt_chain3_fold_saved_interface;;
type_invention_error := ml_rt_chain3_fold_saved_tie;;
